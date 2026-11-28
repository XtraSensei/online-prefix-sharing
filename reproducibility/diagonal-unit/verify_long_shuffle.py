"""Finite exact checks for connected masks, deterministic rounding, and staged streams."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial
from random import Random

from finite_model import optimal_layouts, trie_size
from verify_iid import KnownLawGame


def connected_partition(parents, capacity):
    children = [[] for _ in parents]
    for vertex in range(1, len(parents)):
        children[parents[vertex]].append(vertex)
    remaining = [[] for _ in parents]
    complete = []
    for vertex in reversed(range(len(parents))):
        bucket = []
        for child in children[vertex]:
            bucket.extend(remaining[child])
            if len(bucket) >= capacity // 2:
                complete.append(bucket)
                bucket = []
        remaining[vertex] = bucket + [vertex]
    return [remaining[0]] + complete


def check_tree(parents, capacity):
    groups = connected_partition(parents, capacity)
    assert all(len(g) <= capacity for g in groups)
    assert all(len(g) >= capacity // 2 for g in groups[1:])
    group_of = {v: i for i, group in enumerate(groups) for v in group}
    assert len(group_of) == sum(map(len, groups)) == len(parents)
    seen = {group_of[0]}
    previous_child = {}
    for v in range(1, len(parents)):
        parent = parents[v]
        group = group_of[v]
        assert (group not in seen or group == group_of[parent]
                or (parent in previous_child and group == group_of[previous_child[parent]]))
        seen.add(group)
        previous_child[parent] = v
    for group in groups:
        todo = set(group)
        reached = {parents[group[0]], group[0]}
        while todo:
            old = len(todo)
            for x in tuple(todo):
                if x in reached or parents[x] in reached:
                    reached.update((x, parents[x]))
                    todo.remove(x)
            assert len(todo) < old


def check_geometry(rows, size, residual, mask):
    cumulative = [0]
    for before, after in zip(rows, rows[1:]):
        cumulative.append(cumulative[-1] + len(before - after))
    parts = defaultdict(list)
    for x, coord in zip(rows, cumulative):
        parts[coord // size].append((x, coord))
    leaves, branch_residual = [], 0

    def descend(items, lo, hi, parent_path):
        nonlocal branch_residual
        common = set.intersection(*(row for row, _ in items))
        path = parent_path + tuple(sorted(common - set(parent_path)))
        if hi - lo <= Fraction(residual, 4):
            assert len(common) >= size - Fraction(residual, 4)
            candidate = tuple(x for x in path if x not in mask)[:size - residual]
            leaves.append((path, candidate, [r for r, _ in items]))
            return
        mid = (lo + hi) / 2
        left = [v for v in items if v[1] < mid]
        right = [v for v in items if v[1] >= mid]
        if left and right:
            branch_residual += size - len(common)
        if left:
            descend(left, lo, mid, path)
        if right:
            descend(right, mid, hi, path)

    for index, items in parts.items():
        descend(items, Fraction(index * size), Fraction((index + 1) * size), ())
    nodes = {path[:i] for path, _, _ in leaves for i in range(1, len(path) + 1)}
    projected = {cand[:i] for _, cand, _ in leaves for i in range(1, len(cand) + 1)}
    assert len(nodes) <= size * len(parts) + branch_residual
    assert len(projected) <= len(nodes)
    layers = 0
    while 4 * size > residual * 2 ** layers:
        layers += 1
    assert branch_residual <= cumulative[-1] * layers
    for _, candidate, items in leaves:
        if any(len(row & mask) <= Fraction(3 * residual, 4) for row in items):
            assert len(candidate) == size - residual
        assert all(set(candidate) <= row - mask for row in items)


def rounding_case(rng):
    size = 4
    universe = range(7)
    rows = list(combinations(universe, size))
    centers = []
    registered, covered = set(), set()
    mass = Counter()
    potential = {}
    level = (2 * len(rows)).bit_length()
    threshold = Fraction(1, 2)
    events = 0
    for _ in range(6):
        anchor = rng.choice(rows)
        centers.append(anchor)
        keys = list(combinations(anchor, size - 1))
        for y in rows:
            if len(set(anchor) - set(y)) <= 1 and y not in registered:
                assert mass[y] == 0
                registered.add(y)
                potential[y] = Fraction(1)
        weights = [rng.randrange(1, 8) for key in keys]
        total = sum(weights)
        volume = rng.choice((Fraction(1, 8), Fraction(1, 4), Fraction(1, 2)))
        draws = -(-(volume * level) // threshold)
        p = {y: Fraction(sum(w for key, w in zip(keys, weights) if set(key) <= set(y)), total)
             for y in registered}
        for y in registered:
            mass[y] += volume * p[y]
        before = sum(potential.values())
        for y in potential:
            potential[y] *= (1 + p[y]) ** draws
        # Conditional expectations implement the finite minimization without a search tree.
        for remaining in reversed(range(draws)):
            chosen = min(keys, key=lambda key: sum(v * (1 - p[y]) ** remaining
                                                    for y, v in potential.items()
                                                    if not set(key) <= set(y)))
            newly = [y for y in potential if set(chosen) <= set(y)]
            for y in newly:
                covered.add(y)
                del potential[y]
        assert sum(potential.values()) <= before
        assert all(mass[y] < threshold for y in registered - covered)
        events += 1
    return events


def staged_checks():
    probability_checks = pair_checks = clocks = 0
    for pool in range(3, 19):
        for prefix in range((pool + 2) // 3, pool + 1):
            for permanent in range(0, min(pool - 1, 5) + 1):
                for holes in range(1, min(5, pool - permanent) + 1):
                    avoid = Fraction(comb(pool - prefix, permanent), comb(pool, permanent))
                    remaining = max(0, pool - prefix - permanent)
                    avoid *= Fraction(comb(remaining, holes), comb(pool - permanent, holes))
                    assert avoid <= Fraction(2, 3) ** (permanent + holes)
                    probability_checks += 1
    ids = tuple((group, stage) for group in range(2) for stage in range(2))
    copies = tuple(v for v in ids for _ in range(2 - v[1]))
    laws = defaultdict(Counter)
    qualified = Counter()
    for order in set(permutations(copies)):
        first = tuple(dict.fromkeys(order))
        stages = tuple(v[1] for v in first)
        laws[stages][first] += 1
        for v in ids:
            if not any(x[0] == v[0] and x[1] > v[1] for x in first[:first.index(v)]):
                qualified[v] += 1
        clocks += 1
    for g, j in ids:
        assert Fraction(qualified[(g, j)], clocks) == (Fraction(2, 3) if j == 0 else 1)
    for stages, histories in laws.items():
        for i, j in combinations(range(len(stages)), 2):
            observed = sum(n for first, n in histories.items() if first[i][0] == first[j][0])
            expected = Fraction(1, 2) if stages[i] != stages[j] else 0
            assert Fraction(observed, sum(histories.values())) == expected
            pair_checks += 1
    return probability_checks, pair_checks, clocks


def inverse_cost_checks():
    split_tests = time_tests = 0
    for size, universe in ((2, 3), (2, 4), (3, 4)):
        game = KnownLawGame(size, universe, 1, 1)
        count = len(game.rows)
        for raw in ([1] * count, list(range(1, count + 1)), [30] + [1] * (count - 1)):
            law = [Fraction(w, sum(raw)) for w in raw]
            masks = {0: Fraction(1)}
            means = [Fraction(0)]
            for length in range(1, 18):
                next_masks = defaultdict(Fraction)
                for mask, weight in masks.items():
                    for i, p in enumerate(law):
                        next_masks[mask | 1 << i] += weight * p
                masks = next_masks
                distribution = Counter()
                for mask, p in masks.items():
                    distribution[game.offline(mask)] += p
                mu = sum(t * p for t, p in distribution.items())
                means.append(mu)
                for threshold in range(size, max(distribution) + 1):
                    small = sum(p for t, p in distribution.items() if t <= threshold)
                    assert mu * small <= threshold + size
                    for blocks in range(1, length + 1):
                        floor = length // blocks
                        assert mu <= blocks * (means[floor] + size)
                        split_tests += 1
                if length >= 2:
                    assert mu <= 2 * means[length - 1]
                inv = sum(p / t for t, p in distribution.items())
                assert 1 <= inv * mu <= 2
                time_tests += 1
    return split_tests, time_tests


def interval_menu_checks(rng):
    cut_checks = partial_checks = 0
    for _ in range(300):
        k = rng.randint(3, 9)
        pool = list(range(k + rng.randint(2, 6)))
        rows = {tuple(sorted(rng.sample(pool, k))) for _ in range(rng.randint(2, 9))}
        layouts = optimal_layouts(rows)
        ordered = sorted(layouts.values())
        full = trie_size(ordered)
        # Copies deliberately repeat a leaf in the depth-first order.
        paths = [p for p in ordered for _ in range(rng.randint(1, 3))]
        for d in (1, 2, 4, 7):
            groups = []
            for path in paths:
                if not groups or len(groups[-1]) == d or path[:k-k//2] != groups[-1][0][:k-k//2]:
                    groups.append([])
                groups[-1].append(path)
            restricted = sum(trie_size(group) for group in groups)
            assert restricted <= full + k * (len(groups) - 1)
            shallow = len({p[:k-k//2] for p in ordered})
            assert shallow * (k // 2) <= full
            assert len(groups) <= shallow + len(paths) // d
            # Register these same members in arbitrary temporal order.
            items = [(j, p) for j, group in enumerate(groups) for p in group]
            rng.shuffle(items)
            live = defaultdict(list)
            for j, p in items:
                if j in live:
                    assert len(set(p) - set(live[j][0])) <= k // 2
                live[j].append(p)
                assert sum(trie_size(now) for now in live.values()) <= restricted
                partial_checks += 1
            cut_checks += 1
    return cut_checks, partial_checks


def pilot_checks():
    phases = independence = 0
    for n, d, rate in product(range(2, 34), range(1, 10), (2, 3, 7, 13)):
        for side in (0, 1):
            test = [j for j in range(n) if j % 2 == side]
            train = [j for j in range(n) if j % 2 != side]
            clocks = [d + sum(i < j for i in train) for j in test]
            left, right = 0, d
            while right <= max(clocks):
                held = sum(right <= c < right * rate for c in clocks)
                assert held <= rate * (right - left)
                for pos, clock in zip(test, clocks):
                    if right <= clock < right * rate:
                        for checkpoint in range(left, right):
                            assert checkpoint < clock
                            assert all(i < pos for i in train[:max(0, checkpoint - d)])
                left, right = right, right * rate
                phases += 1
    # Test-side leave-one-out denominators have independent Bernoulli histories.
    for n in range(3, 9):
        for side in (0, 1):
            test = [i for i in range(n) if i % 2 == side]
            for target in test:
                both = miss = reciprocal = Fraction(0)
                for bits in product((0, 1), repeat=n + 1):
                    prob = Fraction(2 ** sum(bits), 3 ** len(bits))
                    earlier = [bits[-1]] + [bits[i] for i in range(target) if i % 2 != side]
                    bad = bits[target] not in earlier
                    other_types = {bits[j] for j in test if j != target}
                    inverse = Fraction(1, 2 + len(other_types))
                    both += prob * bad * inverse
                    miss += prob * bad
                    reciprocal += prob * inverse
                assert both == miss * reciprocal
                independence += 1
    return phases, independence


def confidence_checks():
    mgfs = tilted_orders = staged_orders = 0
    for total in range(1, 19):
        for bad in range(total + 1):
            for draw in range(total + 1):
                law = {j: Fraction(comb(bad, j) * comb(total - bad, draw - j), comb(total, draw))
                       for j in range(max(0, draw - total + bad), min(bad, draw) + 1)}
                probability = Fraction(bad, total)
                assert sum(w * 2 ** j for j, w in law.items()) <= (1 + probability) ** draw
                assert sum(w / 2 ** j for j, w in law.items()) <= (1 - probability / 2) ** draw
                mgfs += 1
    for sample in ((0, 0, 1, 1, 2), (0, 1, 1, 2, 2, 3), (0, 0, 1, 1, 1, 2, 3)):
        orders = set(permutations(sample))
        average = Fraction(0)
        for order in orders:
            seen = []
            remaining = Counter(sample)
            value = Fraction(1)
            for y in order:
                def hard(z):
                    return z not in seen or (bool(seen) and z == seen[-1])
                probability = Fraction(sum(c for z, c in remaining.items() if hard(z)),
                                       sum(remaining.values()))
                value *= (Fraction(1, 2) if hard(y) else 1) / (1 - probability / 2)
                remaining[y] -= 1
                seen.append(y)
            average += value
            tilted_orders += 1
        assert average == len(orders)
    for n in range(3, 8):
        for r in range(2, n):
            good = sum(tuple(y for y in p if y < r) == tuple(range(r))
                       for p in permutations(range(n)))
            assert good * factorial(r) == factorial(n)
            staged_orders += factorial(n)
    return mgfs, tilted_orders, staged_orders


def main():
    trees = geometry = rounding = 0
    rng = Random(624819)
    for size in range(1, 9):
        for parents in product(*(range(v) for v in range(1, size))):
            for cap in (4, 5, 6, 8):
                check_tree((-1,) + parents, cap)
                trees += 1
    for _ in range(500):
        size = rng.randint(4, 18)
        universe = list(range(size + rng.randint(1, size)))
        rows = [set(rng.sample(universe, size)) for _ in range(rng.randint(2, 24))]
        for t in set((1, size // 2, size - 1)):
            check_geometry(rows, size, t, set(rng.sample(universe, size // 3)))
            geometry += 1
    for _ in range(100):
        rounding += rounding_case(rng)
    survival, pairs, orders = staged_checks()
    splits, times = inverse_cost_checks()
    cut_checks, partial_checks = interval_menu_checks(rng)
    phases, independence = pilot_checks()
    mgfs, tilted_orders, staged_orders = confidence_checks()
    print(f'{trees} chronological tree partitions, {geometry} truncated projected layouts, '
          f'{rounding} deterministic coverage rounds, {survival} exact prefix survival laws, '
          f'{pairs} conditional group-pair laws on {orders} multiset orders, '
          f'{splits} subadditive split inequalities, {times} inverse optimal-cost expectations, '
          f'{cut_checks} interval cuts, {partial_checks} causal partial menus, '
          f'{phases} interleaved training epochs, {independence} exact leave-one-out products, '
          f'{mgfs} hypergeometric moment bounds, {tilted_orders} martingale paths and '
          f'{staged_orders} ordered-subsequence tail witnesses')


if __name__ == '__main__':
    main()
