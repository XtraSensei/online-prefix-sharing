"""Exact finite checks of the independent projected-graph charging argument."""

from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
from random import Random


def reachable(graph, x, radius):
    result = {x}
    queue = deque([(x, 0)])
    while queue:
        v, depth = queue.popleft()
        if depth == radius:
            continue
        for w in graph.get(v, ()):
            if w not in result:
                result.add(w)
                queue.append((w, depth + 1))
    return result


def replay(projection, witnesses, cap, radius):
    graph = {v: set() for v in projection}
    additions = []
    for witness in witnesses:
        light = sorted(x for x in witness & projection if len(graph[x]) < cap)
        edge = None
        for index, x in enumerate(light):
            near = reachable(graph, x, radius)
            edge = next(((x, y) for y in light[index + 1:] if y not in near), None)
            if edge is not None:
                break
        if edge is not None:
            x, y = edge
            graph[x].add(y)
            graph[y].add(x)
        additions.append(edge)
    return graph, additions


def powerset(universe):
    for size in range(len(universe) + 1):
        for subset in combinations(universe, size):
            yield frozenset(subset)


def excluded_pairs(graph, projection, cap, radius):
    saturated = {v for v in projection if len(graph[v]) == cap}
    close = {(x, y) for x, y in combinations(sorted(projection), 2)
             if y in reachable(graph, x, radius)}
    blocked = close | {(x, y) for x, y in combinations(sorted(projection), 2)
                       if x in saturated or y in saturated}
    return saturated, close, blocked


def check_history(universe, witnesses, cap, radius, p, next_witness):
    single = Counter()
    directed = Counter()
    proximity = Counter()
    blocked = Counter()
    pair_mass = Counter()
    total_edges = first_moment = second_moment = chance = Fraction(0)
    for projection in powerset(universe):
        weight = p ** len(projection) * (1-p) ** (len(universe)-len(projection))
        graph, edges = replay(projection, witnesses, cap, radius)
        saturated, close, bad = excluded_pairs(graph, projection, cap, radius)
        for x in saturated:
            single[x] += weight
            for y in projection - {x}:
                directed[x, y] += weight
        for pair in combinations(sorted(projection), 2):
            pair_mass[pair] += weight
        for pair in close:
            proximity[pair] += weight
        for pair in bad:
            blocked[pair] += weight
        eligible = sum(pair not in bad for pair in combinations(sorted(next_witness & projection), 2))
        first_moment += weight * eligible
        second_moment += weight * eligible ** 2
        chance += weight * bool(eligible)
        total_edges += weight * sum(edge is not None for edge in edges)
        after, steps = replay(projection, [*witnesses, next_witness], cap, radius)
        assert bool(eligible) == (steps[-1] is not None)
        assert all(len(ns) <= cap for ns in after.values())
        # Independent all-pairs breadth-first cycle check with an edge removed.
        for x, y in (edge for edge in steps if edge is not None):
            after[x].remove(y)
            after[y].remove(x)
            assert y not in reachable(after, x, radius)
            after[x].add(y)
            after[y].add(x)
    assert chance * second_moment >= first_moment ** 2
    assert sum(single.values()) <= 2 * total_edges / cap
    for x in universe:
        a = single[x] / p
        shifts = [(directed[x, y] / p**2 - a) for y in universe if y != x]
        assert sum(z*z for z in shifts) <= (1-p)*a*(1-a)/p
        assert sum(proximity[tuple(sorted((x, y)))] / p**2
                   for y in universe if y != x) <= Fraction((cap+1)**(radius+1), 1)/p
    assert all(v == p**2 for v in pair_mass.values())
    # Check forced inclusion by directly enumerating a smaller independent cube.
    for forced in combinations(universe, 2):
        target = frozenset(forced)
        remaining = sorted(set(universe) - target)
        probability = Fraction(0)
        for subset in powerset(remaining):
            graph, _ = replay(subset | target, witnesses, cap, radius)
            _, _, bad = excluded_pairs(graph, subset | target, cap, radius)
            if forced in bad:
                probability += p**len(subset) * (1-p)**(len(remaining)-len(subset))
        assert probability == blocked[forced]/p**2
    return len(pair_mass)


def main():
    rng = Random(13692)
    universe = tuple(range(7))
    count = comparisons = 0
    for p in (Fraction(1, 2), Fraction(1, 4)):
        for cap in (1, 2, 3):
            for radius in (1, 2, 3):
                witnesses = [frozenset(rng.sample(universe, rng.randint(2, 5)))
                             for _ in range(10)]
                for t in (0, 4, 9):
                    comparisons += check_history(universe, witnesses[:t], cap, radius, p, witnesses[t])
                    count += 1
    print(f"{count} histories, {count * 2**len(universe)} exhaustive projections, "
          f"{comparisons} forced-pair identities verified.")


if __name__ == "__main__":
    main()
