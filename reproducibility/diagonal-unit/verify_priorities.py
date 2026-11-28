"""Exact finite checks for global sorting, weighted clocks and multiple priorities."""

from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import comb
from random import Random


def prefix_nodes(paths):
    return {path[:h] for path in paths for h in range(1, len(path) + 1)}


def exact_free(rows):
    """Optimize all binary hierarchies, independently of the star formula."""
    k = len(rows[0])
    common = {}
    for mask in range(1, 1 << len(rows)):
        part = mask & -mask
        row = rows[part.bit_length() - 1]
        common[mask] = row if part == mask else common[mask ^ part] & row

    @cache
    def residual_sum(mask):
        if mask & (mask - 1) == 0:
            return 0
        first = mask & -mask
        part = (mask - 1) & mask
        best = None
        while part:
            if part & first:
                cost = residual_sum(part) + residual_sum(mask ^ part)
                best = cost if best is None else min(cost, best)
            part = (part - 1) & mask
        return k - len(common[mask]) + best

    return k + residual_sum((1 << len(rows)) - 1)


def stars():
    trials = 0
    for r in range(2, 10):
        left, right = set(range(r)), set(range(r, 2 * r))
        rows = [left | {y} for y in sorted(right)] + [right | {x} for x in sorted(left)]
        if r <= 6:
            assert exact_free(rows) == 4 * r
        best = 2 * r * (r + 1)
        for left_positions in combinations(range(2 * r), r):
            positions = set(left_positions)
            word = [j in positions for j in range(2 * r)]
            a, b = iter(sorted(left)), iter(sorted(right))
            order = tuple(next(a) if color else next(b) for color in word)
            paths = [tuple(x for x in order if x in row) for row in rows]
            cost = len(prefix_nodes(paths))
            tail = next((h for h, c in enumerate(reversed(word)) if c != word[-1]), len(word))
            assert cost == r*r + 4*r - tail - 1 - int(word[0] != word[1])
            best = min(best, cost)
            trials += 1
        assert best == r*r + 3*r - 1
    return trials


def weighted():
    """Enumerate Plackett--Luce orders and compare every insertion to its charge."""
    trials = 0
    original_paths = [((0, 1, 2), (0, 3, 1), (3, 1)), ((2, 0, 3), (2, 1), (1, 0, 2, 3))]
    for paths in original_paths:
        original = sorted(prefix_nodes(paths), key=lambda p: (len(p), p))
        ground = tuple(sorted(set().union(*paths)))
        for ws in product((1, 2, 5), repeat=len(ground)):
            weights = dict(zip(ground, ws))
            rates = {a: weights[a] ** 2 for a in ground}
            expected = mass = improved_expected = Fraction(0)
            internal = {p for p in original if any(len(q)>len(p) and q[:len(p)]==p for q in paths)}
            inside = {p[-1] for p in internal}
            for order in permutations(ground):
                prior, total = Fraction(1), sum(rates.values())
                ranks = {a: j for j, a in enumerate(order)}
                known = set()
                for a in order:
                    prior *= Fraction(rates[a], total)
                    total -= rates[a]
                for old in original:
                    path = tuple(sorted(old, key=ranks.get))
                    new = prefix_nodes([path]) - known
                    b = old[-1]
                    charged = weights[b] + sum(weights[a] for a in old[:-1] if ranks[a] > ranks[b])
                    assert sum(weights[p[-1]] for p in new) <= charged
                    known.update(new)
                actual = prefix_nodes([tuple(sorted(p, key=ranks.get)) for p in paths])
                assert actual <= known
                expected += prior * sum(weights[p[-1]] for p in actual)
                promoted = prefix_nodes([tuple(sorted(p,key=lambda a:(a not in inside,ranks[a]))) for p in paths])
                improved_expected += prior*sum(weights[p[-1]] for p in promoted)
                mass += prior
                trials += 1
            upper = sum(Fraction((len(p) + 1) * weights[p[-1]], 2) for p in original)
            assert mass == 1 and expected <= upper
            billed=first_bills=Fraction(0)
            for path in original:
                b=path[-1]
                billed+=weights[b]
                if b in inside:
                    billed+=sum(Fraction(weights[a]*rates[b],rates[a]+rates[b]) for a in path[:-1])
                    first_bills+=Fraction(weights[b]*rates[b],sum(rates[a] for a in path))
            assert improved_expected<=billed-max(0,first_bills-sum(weights[a] for a in inside))
    return trials


def shared_cores():
    """All priorities on three linear cores, with exact private-node and mean checks."""
    ground = tuple(range(7))
    cores = [{0, 1, 2}, {2, 3, 4}, {1, 4, 5}]
    rows = [(c, y, c | {y}) for c in cores for y in ground if y not in c]
    trials = counted = counted_three = 0
    collision_bound=sum((len(c)**2 if c&d else 0) for c,d in combinations(cores,2))
    for order in permutations(ground):
        charged = []
        charged_three = []
        paths = []
        for _, y, row in rows:
            p = tuple(x for x in order if x in row)
            paths.append(p)
            charged.extend(p[:h] for h in range(max(4, p.index(y) + 1), len(p) + 1))
            charged_three.extend(p[:h] for h in range(max(3, p.index(y) + 1), len(p) + 1))
        assert len(set(charged)) == len(charged) and set(charged) <= prefix_nodes(paths)
        assert len(charged_three)-len(set(charged_three))<=collision_bound
        counted += len(charged)
        counted_three += len(charged_three)
        trials += 1
    assert Fraction(counted, trials * len(rows)) == Fraction(5, 2) - Fraction(6, 4)
    assert Fraction(counted_three, trials * len(rows)) == Fraction(5, 2) - Fraction(3, 4)
    return trials


def menus():
    trials = 0
    for k in range(2, 13):
        ground = tuple(range(k))
        orders = [ground, ground[::-1], ground[1::2]+ground[::2], ground[k//2:]+ground[:k//2]]
        for d in range(1, k):
            packs = list(map(set, combinations(ground, d)))
            for h in range(k + 1):
                single = sum(f.isdisjoint(ground[:h]) for f in packs)
                assert single == comb(k - h, d)
                for size in range(1, len(orders) + 1):
                    wins = sum(any(f.isdisjoint(p[:h]) for p in orders[:size]) for f in packs)
                    assert wins <= min(len(packs), size * single)
                    trials += 1
    return trials


def split_edges(edges, size):
    """Bottom-up connected partition, with a prefix as the ID of each edge."""
    children = {}
    for edge in edges:
        children.setdefault(edge[:-1], []).append(edge)
    root = min(edges, key=lambda e: (len(e), e))[:-1]
    parts = []

    def collect(vertex):
        current = set()
        for edge in sorted(children.get(vertex, ())):
            current.update(collect(edge) | {edge})
            if len(current) >= size:
                parts.append(frozenset(current))
                current = set()
        return current

    remaining = collect(root)
    if remaining:
        parts.append(frozenset(remaining))
    assert set().union(*parts) == edges and sum(map(len, parts)) == len(edges)
    assert len(parts) <= 1 + len(edges)//size
    for part in parts:
        top = min(part, key=lambda e: (len(e), e))[:-1]
        assert len(part) <= 2*size
        assert all(edge[:-1] == top or edge[:-1] in part for edge in part)
    return parts


def hierarchical():
    partition_checks = outputs = 0
    paths = tuple(permutations(range(4), 3))
    masks = (set(), {0}, {0, 1}, {1, 3}, {1, 2, 3}, set(range(4)))
    # Small lists below test the actual globally shared orders and their accounting.
    for rows in combinations(paths, 3):
        if len({frozenset(p) for p in rows}) != 3:
            continue
        edges = prefix_nodes(rows)
        groups = [edges]
        levels = []
        for size in (2, 1):
            groups = [part for group in groups for part in split_edges(group, size)]
            levels.append(groups)
            partition_checks += len(groups)
        for m0, m1 in product(masks[:-1], masks[1:]):
            choices = ((m0, m1), (m1, m0))
            assigned = {p: [] for p in rows}
            bill = 0
            for groups, menu in zip(levels, choices):
                for group in groups:
                    leaves = [p for p in rows if p in group]
                    if not leaves:
                        continue
                    forbidden = {edge[-1] for edge in group}
                    selected = next((m for m in menu if not m & forbidden), set())
                    subsequences = []
                    for p in leaves:
                        taken = set().union(*assigned[p])
                        subsequences.append(tuple(sorted((set(p) & selected) - taken)))
                        assigned[p].append(selected)
                    assert len(set(subsequences)) == 1
                    bill += len(subsequences[0])
            real = []
            for row, decisions in assigned.items():
                order = []
                for chosen in (*decisions, set(range(4))):
                    order.extend(sorted(chosen - set(order)))
                real.append(tuple(v for v in order if v in row))
                bill += len(set(row) - set().union(*decisions))
            assert len(prefix_nodes(real)) <= bill
            outputs += 1
    return partition_checks, outputs


def depth_bands():
    rng = Random(928417)
    pairs = trees = 0
    for k in range(2, 61):
        for numerator, denominator in ((2, 1), (3, 2), (10, 9)):
            boundaries = [0]
            remaining = k
            while remaining:
                remaining = remaining * denominator // numerator
                boundaries.append(k - remaining)

            def canonical(row):
                return tuple(x for a, b in zip(boundaries, boundaries[1:]) for x in sorted(row[a:b]))

            if (numerator, denominator) == (2, 1):
                bits = sum((j + 1) * (b - a) for j, (a, b) in enumerate(zip(boundaries, boundaries[1:])))
                assert bits <= 2*k
            for h in range(k):
                boundary = max(b for b in boundaries if b <= h)
                assert denominator * (k - boundary) <= numerator * (k - h)
                pairs += 1
            for _ in range(8):
                pool = list(range(2*k))
                rows = [tuple(rng.sample(pool, k))]
                for _ in range(18):
                    parent = rng.choice(rows)
                    h = rng.randrange(k)
                    suffix = rng.sample(sorted(set(pool) - set(parent[:h])), k - h)
                    rows.append(parent[:h] + tuple(suffix))
                assert denominator * len(prefix_nodes([canonical(r) for r in rows])) <= numerator * len(prefix_nodes(rows))
                trees += 1
    return pairs, trees


def pivot_signatures():
    """Optimize public internal nodes explicitly after charging all private filler labels."""
    patterns = signatures = 0
    for n in (2, 3):
        pivot = n
        public = set(range(n + 1))
        targets = [{i} for i in range(n)] + [{i, pivot} for i in range(n)]
        tests = [{i, j, pivot} for i, j in combinations(range(n), 2)]
        multiplicity = 2*n + 1
        best = None
        for roots_size in range(1, n + 2):
            for roots in combinations(sorted(public), roots_size):
                options = [(i, j) for i in roots for j in sorted(public - {i})]
                for mask in range(1 << len(options)):
                    pairs = [(i, j) for bit, (i, j) in enumerate(options) if mask & (1 << bit)]
                    if not all(any({a, b} <= row for a, b in pairs) for row in tests):
                        continue
                    total = len(roots) + len(pairs)
                    for core in targets:
                        depth = 0
                        if set(roots) & core:
                            depth = 1
                        if any({a, b} <= core for a, b in pairs):
                            depth = 2
                        total += multiplicity * (len(core) - depth)
                    if total <= 2*n:
                        assert set(roots) == set(range(n)) and set(pairs) == {(i, pivot) for i in range(n)}
                    best = total if best is None else min(best, total)
                    patterns += 1
        assert best == 2*n
    for l in range(1, 9):
        n = 2**l - 1
        for i, j in combinations(range(1, n + 1), 2):
            bit = (i ^ j) & -(i ^ j)
            assert bool(i & bit) != bool(j & bit)
            signatures += 1
        assert all(i & -i for i in range(1, n + 1))
    return patterns, signatures


def second_order():
    """Check the tangent coefficients, curvature and sparse cross-group counts exactly."""
    curvature = occupancy = 0
    for k in range(8, 129):
        z = Fraction(1, 2) - Fraction(2, k * k)
        assert (2 * z - 1) / 4 == -Fraction(1, k * k)
        for step in range(22):
            y = Fraction(3, 4) + Fraction(step, 36)
            numerator = z * (z - 1) * (1 + y)**2 - 2 * z * y * (1 + y) + 2 * y**2
            assert numerator < 0
            curvature += 1
    for n in range(7, 19):
        for k in range(2, min(n, 7)):
            bad = sum(comb(k, j) * comb(n - k, k - j)
                      for j in range(2, k + 1) if k - j <= n - k)
            assert Fraction(bad, comb(n, k)) <= Fraction(comb(k, 2)**2, comb(n, 2))
            own = sum(Fraction(h, k) for h in range(2, k + 1))
            assert own == Fraction(k + 1, 2) - Fraction(1, k)
            occupancy += 1
    return curvature, occupancy


if __name__ == '__main__':
    print('Two-star priority orbits:', stars(), flush=True)
    print('Weighted exponential-clock orders:', weighted(), flush=True)
    print('Linear-core private-node audits:', shared_cores(), flush=True)
    print('Exact foreign-position menu inequalities:', menus(), flush=True)
    print('Hierarchical edge pieces and simultaneous global-order assignments:', hierarchical(), flush=True)
    print('Depth-rounding inequalities and literal band-sorted tries:', depth_bands(), flush=True)
    print('Feasible public-prefix trees and pivot signature pairs:', pivot_signatures(), flush=True)
    print('Weighted curvature and sparse collision comparisons:', second_order(), flush=True)
