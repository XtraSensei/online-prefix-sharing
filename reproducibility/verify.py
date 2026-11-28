"""Exact small-instance checks for both drafts. Run with Python 3.10 or newer."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product

from swap_layout import _Component, layout_stream
from trace_audit import exact_pair_costs, fits_line, pair_choice_layouts, spanning_tree_lower_bound


def prefixes(path):
    return frozenset(path[:i] for i in range(1, len(path) + 1))


def layout_cost(layouts, weights):
    nodes = set().union(*(prefixes(path) for path in layouts))
    return sum(weights[p[-1]] for p in nodes)


def offline_dp(requests, weights):
    """Compute the optimum by bipartitions of the distinct request types."""
    requests = tuple(dict.fromkeys(requests))
    n = len(requests)
    full = (1 << n) - 1
    intersections = {}
    savings = {0: 0}
    for mask in range(1, full + 1):
        bit = mask & -mask
        request = requests[bit.bit_length() - 1]
        rest = mask ^ bit
        if not rest:
            intersections[mask], savings[mask] = request, 0
            continue
        common = request & intersections[rest]
        intersections[mask] = common
        best = 0
        subset = rest
        while subset:
            best = max(best, savings[subset] + savings[mask ^ subset])
            subset = (subset - 1) & rest
        savings[mask] = best + sum(weights[x] for x in common)
    return sum(weights[x] for request in requests for x in request) - savings[full]


def brute_optimum(requests, weights):
    orders = [list(permutations(request)) for request in requests]
    return min(layout_cost(layouts, weights) for layouts in product(*orders))


def versions(k, ranks, offset=0):
    return [frozenset(range(offset + rank, offset + k + rank)) for rank in ranks]


def offline_formula(k, count):
    depth = (count - 1).bit_length()
    external = count * depth - ((1 << depth) - count)
    return k + external - (count - 1)


def check_weighted_bound():
    types = [frozenset(s) for size in (1, 2, 3) for s in combinations(range(3), size)]
    checked = 0
    for size in range(1, 5):
        for family in combinations(types, size):
            k = max(map(len, family))
            for values in ((1, 1, 1), (1, 2, 4), (3, 1, 2)):
                weights = dict(enumerate(values))
                opt = offline_dp(family, weights)
                assert opt == brute_optimum(family, weights)
                layouts = [tuple(sorted(r, key=lambda x: (-weights[x], x))) for r in family]
                assert layout_cost(layouts, weights) <= k * opt
                checked += 1
    return checked


def check_offline_and_first_window():
    checked = 0
    for k in range(1, 8):
        weights = dict.fromkeys(range(2 * k), 1)
        for m in range(k + 1):
            for selected in combinations(range(1, k + 1), m):
                ranks = (0, *selected)
                requests = versions(k, ranks)
                opt = offline_dp(requests, weights)
                lower = offline_formula(k, len(requests))
                assert opt >= lower
                if ranks == tuple(range(m + 1)):
                    assert opt == lower
                sample = _Component(requests)
                descriptions = [*sample.layouts.values(), *sample.gaps.values()]
                assert layout_cost(descriptions, weights) <= 10 * opt
                layouts = list(layout_stream(requests, len(requests)))
                assert all(frozenset(p) == r and len(p) == k for p, r in zip(layouts, requests))
                assert layout_cost(layouts, weights) <= 10 * opt
                checked += 1
    return checked


def check_line_recognition():
    types = list(map(frozenset, combinations(range(5), 2)))
    checked = 0
    for size in range(1, 5):
        for family in combinations(types, size):
            # Check membership directly: along a valid ordering each label can
            # enter once or leave once, with at most one membership transition.
            universe = set().union(*family)
            possible = any(
                all(sum((x in a) != (x in b) for a, b in zip(order, order[1:])) <= 1
                    for x in universe)
                for order in permutations(family)
            )
            assert fits_line(family) == possible
            checked += 1
    return checked


def check_streams():
    # Includes two formerly disconnected endpoints, sparse jumps, duplicates and two groups.
    first = versions(3, range(4))
    other = versions(3, (0, 2), 10)
    families = [first, [first[0], first[3], first[0], first[1]], first + other]
    checked = 0
    for family in families:
        unique = len(set(family))
        weights = dict.fromkeys(set().union(*family), 1)
        for order in set(permutations(family)):
            for window in range(1, len(order) + 1):
                consumed = []

                def arrival_stream():
                    for item in order:
                        consumed.append(item)
                        yield item

                result = []
                for index, path in enumerate(layout_stream(arrival_stream(), window)):
                    assert len(consumed) == max(window, index + 1)
                    assert len(path) == len(order[index]) and frozenset(path) == order[index]
                    result.append(path)
                assert len(result) == len(order)
                assert len(dict(zip(order, result))) == unique
                assert all(dict(zip(order, result))[r] == p for r, p in zip(order, result))
                assert layout_cost(result, weights) <= 3 * unique
                checked += 1
    return checked


def check_revelation():
    for h in range(2, 10):
        counts = [2 ** (h - 1 - j) for j in range(h)]
        for j, count in enumerate(counts[:-1]):
            t = Fraction(1, 2 * count)
            probability = (1 - (1 - t) ** count) * (1 - t) ** sum(counts[j + 1:])
            assert probability > Fraction(1, 6)
    for q in range(1, 8):
        # Static order gives an easily replayable path at each stage. Actual paths
        # may vary by policy; the proof conditions on the previously chosen path.
        totals = []
        for deletion in permutations(range(q)):
            remaining = set(range(q))
            marked = set()
            for removed in deletion[:-1]:
                path = tuple(sorted(remaining))
                start = path.index(removed)
                newly_marked = {path[:j + 1] for j in range(start, len(path))}
                assert marked.isdisjoint(newly_marked)
                marked.update(newly_marked)
                remaining.remove(removed)
            marked.add(tuple(remaining))
            totals.append(len(marked))
        assert Fraction(sum(totals), len(totals)) == Fraction(q * (q + 3), 4)


def check_certificate():
    windows = [1, 2, 3, 4, 5, 7]
    weights = {0: 7, 1: 1, 2: 4, 3: 3, 4: 1}
    for optional in ((), (4,)):
        requests = list(map(frozenset, [(0, 1, 2), (0, 1, 3), (0, 2), optional, (0, 1, 3)]))
        assert spanning_tree_lower_bound(requests, weights) <= brute_optimum(requests, weights)
        expected = exact_pair_costs(requests, weights, windows)
        assert expected[0] != expected[-1]
        for w, value in zip(windows, expected):
            costs = []
            for order in permutations(requests):
                batches = [order[start:start + w] for start in range(0, len(order), w)]
                paths = list(pair_choice_layouts(batches, weights))
                assert all(frozenset(p) == r for p, r in zip(paths, order))
                costs.append(layout_cost(paths, weights))
            assert Fraction(sum(costs), len(costs)) == value


def exact_information_game(window):
    """Bayes optimum for one unit group, k=r=3, one copy of each version.

    Deletions and arrivals are independently uniform. The algorithm knows the
    prior, sees a version number and its set, and may serve any buffered version.
    All orders of the chunks and all feasible service decisions are considered.
    """
    k = 3
    worlds = []
    for deleted in permutations(range(k), 2):
        original = set(range(k))
        items = [(0, tuple(sorted(original)))]
        for rank, x in enumerate(deleted, start=1):
            original.remove(x)
            original.add(k + rank - 1)
            items.append((rank, tuple(sorted(original))))
        worlds.extend(permutations(items))
    assert len(set(worlds)) == len(worlds) == 36

    @cache
    def actions(item):
        return tuple(prefixes(order) for order in permutations(item[1]))

    @cache
    def solve(pos, possible, pending, installed):
        if pos < k and len(pending) < window:
            branches = defaultdict(list)
            for index in possible:
                branches[worlds[index][pos]].append(index)
            total = Fraction()
            for item, indices in branches.items():
                next_pending = tuple(sorted((*pending, item)))
                total += len(indices) * solve(pos + 1, tuple(indices), next_pending, installed)
            return total / len(possible)
        if not pending:
            return Fraction()
        best = None
        for index, item in enumerate(pending):
            rest = pending[:index] + pending[index + 1:]
            for path in actions(item):
                value = len(path - installed) + solve(pos, possible, rest, installed | path)
                if best is None or value < best:
                    best = value
        return best

    answer = solve(0, tuple(range(len(worlds))), (), frozenset())
    solve.cache_clear()
    return answer


def main():
    weighted = check_weighted_bound()
    subsets = check_offline_and_first_window()
    recognized = check_line_recognition()
    streamed = check_streams()
    check_revelation()
    check_certificate()
    optimum = [exact_information_game(w) for w in (1, 2, 3)]
    assert optimum == [Fraction(58, 9), Fraction(37, 6), Fraction(6)]
    assert optimum[2] == offline_formula(3, 3)
    print(f"Weighted trie enumeration and DP: {weighted} families/weights")
    print(f"Unit stride/jump subsets and first-window layouts: {subsets}")
    print(f"Line recognition vs all version orderings: {recognized} families")
    print(f"Arrival permutations and window sizes replayed: {streamed}")
    print("Revelation probabilities and descending-chain charges: exact checks passed")
    print("Arbitrary-overlap expectation: two families, all 120 labeled permutations, 6 windows")
    print("Optimal expected costs, hidden 3-version game (W=1,2,3):",
          ", ".join(map(str, optimum)), "(offline: 6)")


if __name__ == "__main__":
    main()
