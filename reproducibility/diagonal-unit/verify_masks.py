"""Enumerate shared masks, their real paths and their simultaneous success law."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import comb, prod

from verify_structure import nodes, tour_blocks


def rowmask(path):
    return sum(1 << j for j in path)


@cache
def masks(labels, rate):
    bits = [1 << j for j in range(labels.bit_length()) if labels >> j & 1]
    law = []
    for i in range(len(bits) + 1):
        p = rate**i * (1 - rate)**(len(bits) - i)
        law.extend((sum(xs), p) for xs in combinations(bits, i))
    assert sum(p for _, p in law) == 1
    return tuple(law)


def projections(chunk, mask, length):
    out = []
    for anchor in chunk:
        path = tuple(j for j in anchor if not mask >> j & 1)
        if len(path) >= length:
            out.append((rowmask(anchor), path[:length]))
    return tuple(out)


@cache
def binomial_tail(trials, rate, limit):
    return sum(comb(trials, j) * rate**j * (1 - rate)**(trials-j)
               for j in range(max(0, limit + 1), trials + 1))


def check_forced(chunk, gaps, k, t, rate):
    labels = 0
    forced = 0
    for p in chunk:
        labels |= rowmask(p)
        forced |= gaps[rowmask(p)]
    hit = required = joint = F()
    for mask, probability in masks(labels, rate):
        projected = projections(chunk, mask, k-t)
        success = (len(projected) == len(chunk)
                   and all(not rowmask(p) & gaps[anchor] for anchor, p in projected))
        hit += probability * success
        if forced & ~mask == 0:
            required += probability
            joint += probability * success
    assert required == rate**forced.bit_count()
    failure_union = F()
    for path in chunk:
        mandatory = (rowmask(path) & forced).bit_count()
        failure_union += binomial_tail(k-mandatory, rate, t-mandatory)
    assert hit >= joint >= required * max(0, 1 - failure_union)
    assert required >= rate**sum(gaps[rowmask(p)].bit_count() for p in chunk)
    return hit, joint


def projection_checks():
    rates = (F(1, 4), F(1, 2))
    patterns = (0b00111, 0b01011, 0b01101, 0b01110, 0b10011, 0b10101)
    k = 3
    tested = forced_tests = 0
    nontrivial = 0
    for anchors in combinations(patterns, 3):
        for b in (1, 2, 3):
            mst, chunks = tour_blocks(anchors, b)
            cap = k*((len(anchors)+b-1)//b) + 2*(min(b, len(anchors))-1).bit_length()*mst
            assert sum(nodes(c) for c in chunks) <= cap
            for chunk in chunks:
                labels = 0
                for p in chunk:
                    labels |= rowmask(p)
                for mask, _ in masks(labels, rates[0]):
                    for t in (0, 1, 2, 3):
                        projected = projections(chunk, mask, k-t)
                        assert nodes([p for _, p in projected]) <= nodes(chunk)
                        tested += 1
            for t, rate in product((1, 2), rates):
                # Cases with intersecting gaps, disjoint gaps and no gaps.
                for selectors in ((0, 1, 2), (1, 1, 1), (0, 0, 0), (0, 2, 1)):
                    gaps = {a: (0 if x == 0 else 1 << [j for j in range(5) if a >> j & 1][x-1])
                            for a, x in zip(anchors, selectors)}
                    pieces = [check_forced(c, gaps, k, t, rate) for c in chunks]
                    hit = prod(p[0] for p in pieces)
                    joint = prod(p[1] for p in pieces)
                    assert 1 >= hit >= joint >= 0
                    nontrivial += 0 < joint < hit
                    forced_tests += 1
    return tested, forced_tests, nontrivial


def menu_law(anchors, k, b, t, rate, penalty):
    models = defaultdict(F)
    z = sum(F(1, 2**(penalty*j)) for j in range(len(anchors)+1))
    for j in range(len(anchors)+1):
        prior = F(1, 2**(penalty*j)*comb(len(anchors), j)) / z
        for chosen in combinations(anchors, j):
            law = {frozenset(): prior}
            chunks = tour_blocks(chosen, b)[1] if chosen else ()
            for chunk in chunks:
                labels = 0
                for p in chunk:
                    labels |= rowmask(p)
                local = defaultdict(F)
                for mask, weight in masks(labels, rate):
                    local[frozenset(p for _, p in projections(chunk, mask, k-t))] += weight
                following = defaultdict(F)
                for first, mass in law.items():
                    for extra, weight in local.items():
                        following[first | extra] += mass * weight
                law = following
            for menu, weight in law.items():
                models[j, menu] += weight
    assert sum(models.values()) == 1
    return dict(models)


def check_posterior():
    k = 3
    anchors = (0b00111, 0b01101, 0b11001, 0b10110)
    tests = (0b00111, 0b00111, 0b10101, 0b01110, 0b11100)
    results = []
    for b, t in product((2, 3), (1, 2)):
        law = menu_law(anchors, k, b, t, F(1, 3), 2)
        initial = law.copy()
        eta = F(1, 9)
        def covers(menu, x):
            return any(not rowmask(p) & ~x for p in menu)
        for i, x in enumerate(tests):
            z = sum(law.values())
            p_miss = sum(w for (_, m), w in law.items() if not covers(m, x)) / z
            nxt = {key: w * (1 if covers(key[1], x) else eta) for key, w in law.items()}
            assert sum(nxt.values()) / z == 1 - (1-eta) * p_miss
            assert all(w == initial[key] * eta**sum(not covers(key[1], y) for y in tests[:i+1])
                       for key, w in nxt.items())
            law = nxt
        results.append((b, t, len(law)))
    return results


def profile_checks():
    audit = 0
    for counts in product(range(1, 5), repeat=3):
        rows = tuple(j for j, f in enumerate(counts) for _ in range(f))
        n = len(rows)
        for v in range(n+1):
            actual = sum(3-len(set(rows[j] for j in choice)) for choice in combinations(range(n), v))
            predicted = sum(comb(n-f, v) for f in counts)
            assert actual == predicted
            audit += 1
    return audit


def identified_losses(rows, ids, cutoff, x):
    key = ids[x]
    same = [r for r in rows[:cutoff] if ids[r] == key]
    if not same:
        return 0, 1
    common = same[0]
    for previous in same[1:]:
        common &= previous
    return (common & ~x).bit_count(), 0


def check_identified_snapshots():
    rows = (7, 7, 13, 19, 22, 25)
    ids = {7: 0, 13: 0, 19: 1, 22: 1, 25: 1}
    groups = sorted(set(ids.values()))
    budget = 0
    for key in groups:
        same = [r for r in rows if ids[r] == key]
        common = same[0]
        for r in same[1:]:
            common &= r
        budget += 3 - common.bit_count()
    expected = [0, 0]
    transferred = [0, 0]
    orders = sorted(set(permutations(rows)))
    for order in orders:
        next_losses = [identified_losses(order, ids, i, x) for i, x in enumerate(order)]
        assert tuple(map(sum, zip(*next_losses))) == (budget, len(groups))
        for first, length, cuts in ((2, 2, range(1, 2)), (4, 2, range(2, 4))):
            for i in cuts:
                for j in range(first, first+length):
                    loss = identified_losses(order, ids, i, order[j])
                    for h in range(2):
                        expected[h] += F(loss[h], len(cuts))
                for h in range(2):
                    transferred[h] += F(length, len(cuts)) * next_losses[i][h]
    assert expected == transferred
    return len(orders), budget, tuple(v / len(orders) for v in expected)


def check_conditioned_hashes():
    prime, degree, forced = 7, 4, (0, 1)
    joint = Counter()
    for coeff in product(range(prime), repeat=degree):
        def evaluate(x):
            value = 0
            for c in coeff:
                value = (value*x+c) % prime
            return value
        if all(evaluate(x) < 2 for x in forced):
            joint[evaluate(2), evaluate(3)] += 1
    assert len(joint) == prime**2 and set(joint.values()) == {4}
    return sum(joint.values())


def main():
    print("Projection, joint-mask, strict joint-probability checks:", projection_checks())
    print("Exact posterior states (block size, residual, count):", check_posterior())
    print("Unseen-type identities across multiplicity profiles:", profile_checks())
    print("Identified hierarchy (orders, total fresh, snapshot means):", check_identified_snapshots())
    print("Field outcomes after forcing two labels:", check_conditioned_hashes())


if __name__ == "__main__":
    main()
