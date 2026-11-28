"""Measure model coverage and certify a general online algorithm on He v2 traces.

Usage: python trace_audit.py [PATH_TO_VALIDATION/traces PATH_TO_MANIFEST.json]
By default, use the pinned data shipped with the drafts.
"""

import argparse
import hashlib
import json
from collections import Counter, defaultdict
from fractions import Fraction
from math import ceil, comb
from pathlib import Path


def fits_line(family):
    """Test existence of a monotone replacement ordering of the distinct k-sets."""
    if len(family) <= 2:
        return True
    start = family[0]
    if len(family) > len(start) + 1:
        return False
    end = max(family, key=lambda r: len(start - r))
    ordered = sorted(family, key=lambda r: len(end - r))
    length = sum(len(left - right) for left, right in zip(ordered, ordered[1:]))
    return length == len(end - ordered[-1])


def measure(ranks, k):
    counts = Counter(frozenset(row) for row in ranks if len(set(row)) == k)
    types = list(counts)
    parent = list(range(len(types)))

    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    owner = {}
    for i, row in enumerate(types):
        for x in row:
            neighbor = owner.setdefault(x, i)
            parent[root(i)] = root(neighbor)
    components = defaultdict(list)
    for i, row in enumerate(types):
        components[root(i)].append(row)
    compatible = [part for part in components.values() if fits_line(part)]
    return (
        len(ranks), sum(counts.values()), len(types), len(components),
        max(map(len, components.values()), default=0),
        sum(counts[r] for part in compatible for r in part),
        sum(counts[r] for part in compatible if len(part) >= 3 for r in part),
    )


def suffix_rules(request, weights):
    ordered = sorted(request, key=lambda x: (-weights[x], x))
    head, suffix = ordered[0], ordered[1:]
    return head, (tuple(suffix), tuple(sorted(suffix)))


def suffix_prefixes(suffix):
    return [suffix[:i] for i in range(1, len(suffix) + 1)]


def common_weight(a, b, weights):
    total = 0
    for x, y in zip(a, b):
        if x != y:
            break
        total += weights[x]
    return total


def pair_choice_layouts(batches, weights):
    """Freeze each head's rule on its first batch using the first two occurrences."""
    chosen = {}
    for batch in batches:
        rows = [suffix_rules(r, weights) if r else None for r in batch]
        fresh = defaultdict(list)
        for row in rows:
            if row is not None and row[0] not in chosen and len(fresh[row[0]]) < 2:
                fresh[row[0]].append(row[1])
        for head, sample in fresh.items():
            chosen[head] = 0
            if len(sample) == 2:
                benefits = [common_weight(a, b, weights) for a, b in zip(*sample)]
                chosen[head] = int(benefits[1] > benefits[0])
        for row in rows:
            yield () if row is None else (row[0], *row[1][chosen[row[0]]])


def exact_pair_costs(requests, weights, windows):
    groups = defaultdict(list)
    for request in requests:
        if request:
            head, candidates = suffix_rules(request, weights)
            groups[head].append(candidates)
    n = len(requests)
    totals = [Fraction(sum(weights[h] for h in groups)) for _ in windows]
    chances = {}
    for candidates in groups.values():
        f = len(candidates)
        costs = []
        for rule in (0, 1):
            nodes = {p for choices in candidates for p in suffix_prefixes(choices[rule])}
            costs.append(sum(weights[p[-1]] for p in nodes))
        favorable = 0
        for j, second in enumerate(candidates):
            for i in range(j):
                first = candidates[i]
                favorable += (common_weight(first[1], second[1], weights) >
                              common_weight(first[0], second[0], weights))
        conditional = Fraction(favorable, comb(f, 2)) if f >= 2 else Fraction(0)
        for index, w in enumerate(windows):
            if (f, w) not in chances:
                single = sum(min(w, n - start) * comb(max(0, n - start - w), f - 1)
                             for start in range(0, n, w))
                chances[f, w] = 1 - Fraction(single, comb(n, f))
            totals[index] += costs[0] + chances[f, w] * conditional * (costs[1] - costs[0])
    return totals


def spanning_tree_lower_bound(requests, weights):
    """Kruskal on positive intersections. The remaining edges have weight zero."""
    users = defaultdict(list)
    overlap = defaultdict(int)
    for j, request in enumerate(requests):
        for x in request:
            for i in users[x]:
                overlap[i, j] += weights[x]
            users[x].append(j)
    parent = list(range(len(requests)))

    def root(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    saved = 0
    for (i, j), weight in sorted(overlap.items(), key=lambda pair: -pair[1]):
        a, b = root(i), root(j)
        if a != b:
            parent[a] = b
            saved += weight
    return sum(weights[x] for request in requests for x in request) - saved


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    data = Path(__file__).resolve().parent / "data" / "he-v2"
    parser.add_argument("trace_directory", type=Path, nargs="?", default=data / "traces")
    parser.add_argument("manifest", type=Path, nargs="?", default=data / "beir_rebuild_results.json")
    args = parser.parse_args()
    cases = json.loads(args.manifest.read_text(encoding="utf-8"))["cases"]
    print("corpus k raw exact_k types components largest_types fitting_requests fitting_3plus"
          " paired_alg_ratio_upper(W=1,32,512,n)")
    for case in cases:
        corpus, k = case["dataset"], case["k"]
        path = args.trace_directory / f"{corpus}-k{k}-trace.json"
        trace = json.loads(path.read_text(encoding="utf-8"))
        ranks = trace["ranks"]
        payload = json.dumps(ranks, separators=(",", ":")).encode()
        if hashlib.sha256(payload).hexdigest() != case["trace_sha256"]:
            raise ValueError(f"Rank checksum mismatch: {path}")
        weights = {int(label): value for label, value in trace["weights"].items()}
        requests = list(map(frozenset, ranks))
        lower = spanning_tree_lower_bound(requests, weights)
        if lower != case["exact_mst_lower_bound"]:
            raise ValueError(f"Maximum-spanning-tree certificate mismatch: {path}")
        bounds = exact_pair_costs(requests, weights, [1, 32, 512, len(ranks)])
        ratios = [f"{ceil(1000 * cost / lower) / 1000:.3f}" for cost in bounds]
        print(corpus, k, *measure(ranks, k), *ratios)


if __name__ == "__main__":
    main()
