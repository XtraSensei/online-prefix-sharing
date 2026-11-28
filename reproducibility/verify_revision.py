"""Exact finite checks for the proof examples and the trace coverage criterion."""

import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, prod
from pathlib import Path

# Use the same component test as the nine-trace audit in the parent directory.
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from trace_audit import fits_line, measure


@lru_cache(None)
def hierarchies(leaves):
    """All rooted, unordered binary hierarchies on a small bit set."""
    if leaves.bit_count() == 1:
        return ((leaves,),)
    trees = []
    first = leaves & -leaves
    left = (leaves - 1) & leaves
    while left:
        if left & first:
            for a in hierarchies(left):
                for b in hierarchies(leaves ^ left):
                    trees.append((leaves, a, b))
        left = (left - 1) & leaves
    return tuple(trees)


def ordered_paths(classes, intersections):
    paths = {}
    for group in sorted(classes, key=int.bit_count, reverse=True):
        parents = [node for node in paths if node & group == group]
        parent = min(parents, key=int.bit_count) if parents else None
        common = intersections[group]
        added = sorted(common - (intersections[parent] if parent else set()))
        paths[group] = (paths[parent] if parent else ()) + tuple(added)
    return paths


def trie_size(paths):
    return len({path[:end] for path in paths for end in range(1, len(path) + 1)})


def check_identified_cuts():
    restrictions = projections = 0
    for rows in combinations(map(frozenset, combinations(range(5), 2)), 4):
        common = {mask: frozenset.intersection(
            *(rows[i] for i in range(4) if mask & (1 << i))
        ) for mask in range(1, 16)}

        def tree_cost_and_visible(tree, parent_residual, visible):
            leaves, *children = tree
            residual = 2 - len(common[leaves])
            if residual < parent_residual:
                visible.add(leaves)
            return residual * max(0, len(children) - 1) + sum(
                tree_cost_and_visible(child, residual, visible) for child in children
            )

        for tree in hierarchies(15):
            visible = set()
            budget = 2 + tree_cost_and_visible(tree, 2, visible)
            for seen in range(1, 16):
                groups = {seen} | {node & seen for node in visible if node & seen}
                groups.update(1 << i for i in range(4) if seen & (1 << i))
                paths = ordered_paths(groups, common)
                assert all(set(path) == common[node] for node, path in paths.items())
                size = trie_size(paths.values())
                assert size <= budget
                restrictions += 1
                # Project each observed path with the same mask. Test all masks
                # on the full set and its two- and three-leaf subfamilies.
                if seen in (3, 7, 15):
                    for deletion in range(1 << 5):
                        masked = [tuple(x for x in path if not (deletion >> x) & 1)
                                  for path in paths.values()]
                        assert trie_size(masked) <= size
                        projections += 1
    return restrictions, projections


def check_checkpoints():
    stages = 0
    for start, growth, remaining in product(range(5, 34), range(1, 6), range(1, 130)):
        end = min(start + remaining, (1 << growth) * start)
        past_end = 0
        current = start
        while current < end:
            left = current // 2
            tests = min(2 * current, end) - current
            assert past_end <= left and left >= start // 4
            assert tests <= 2 * (current - left)
            past_end = current
            current *= 2
        stages += 1
    return stages


def check_rare_appearance():
    checked = 0
    for target, rivals, other in product(range(1, 4), range(4), range(1, 4)):
        total = target + rivals + other
        probs = [Fraction(weight, total) for weight in (target, rivals, other)]
        for length in range(1, 6):
            actual = sum(prod(probs[x] for x in sequence)
                         for sequence in product(range(3), repeat=length)
                         if next((x for x in sequence if x != 2), None) == 0)
            hit = Fraction(target, target + rivals) * (1 - probs[2] ** length)
            assert actual == hit
            checked += 1
    return checked


def check_working_set_endpoint():
    checked = 0
    for size in range(2, 25):
        for marked, history in product(range(1, size + 1), range(size)):
            unique = Fraction(comb(marked, 1) * comb(size - marked, history),
                              comb(size, history + 1))
            first_at_last = Fraction(marked, size) * Fraction(
                comb(size - marked, history), comb(size - 1, history)
            )
            assert first_at_last == unique / (history + 1) <= Fraction(1, history + 1)
            checked += 1
    return checked


def check_clock_example():
    requests = [frozenset((0, 1, private)) for private in range(2, 7)]
    costs = Counter()
    for order in permutations(range(7)):
        paths = [tuple(label for label in order if label in row) for row in requests]
        costs[trie_size(paths)] += 1
    trials = sum(costs.values())
    mean = Fraction(sum(cost * count for cost, count in costs.items()), trials)
    assert trials == 5040 and min(costs) == 7 and costs[15] == 720
    assert mean == Fraction(35, 3)
    return trials, costs[15], mean


def check_trace_chains():
    def is_geodesic(order):
        length = sum(len(x - y) for x, y in zip(order, order[1:]))
        return length == len(order[0] - order[-1])

    cases = 0
    for k in (2, 3):
        types = tuple(map(frozenset, combinations(range(5), k)))
        for size in range(1, 5):
            for family in combinations(types, size):
                exists = any(is_geodesic(order) for order in permutations(family))
                for start in family:
                    rows = [start] + [other for other in family if other != start]
                    assert fits_line(rows) == exists
                cases += 1
    # One path component has three types and four copies including the duplicate.
    rows = [(0, 1), (0, 2), (2, 3), (0, 1), (4, 5), (9,)]
    assert measure(rows, 2) == (6, 5, 4, 2, 3, 5, 4)
    # A fourth type spoils the whole component even though it contains a path.
    assert measure(rows + [(0, 6)], 2)[-1] == 0
    return cases


if __name__ == "__main__":
    restricted, masked = check_identified_cuts()
    print(f"Observed subhierarchies {restricted}, common-mask projections {masked}")
    print(f"Nested checkpoint schedules {check_checkpoints()}")
    print(f"Finite-horizon first-revelation probabilities {check_rare_appearance()}")
    print(f"Working-set endpoint identities {check_working_set_endpoint()}")
    orders, costly, mean = check_clock_example()
    print(f"Exponential-clock example {orders} orders, {costly} of cost 15, mean {mean}")
    print(f"Trace-chain families compared with exhaustive search {check_trace_chains()}")
