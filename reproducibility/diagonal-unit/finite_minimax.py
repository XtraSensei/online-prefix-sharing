"""Exact finite minimax verification for three unit-weight requests.

The game only records the seven nonempty Venn-region sizes.  For W=1,
the middle service sees the positions of the old labels in the first
path.  For W=2, the first service sees the intersection of two requests.
All certificate checks use Fraction.  The optional discovery command
uses SciPy to look for primal and dual certificates.
"""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from math import comb


def templates(k):
    """Triple intersection and the three pair intersections (sorted)."""
    for z in range(k + 1):
        for a, b, c in combinations_with_replacement(range(z, k + 1), 3):
            if b + c - z <= k:
                yield z, a, b, c


def offline(k, shape):
    z, _, _, largest = shape
    return 3 * k - z - largest


@lru_cache(None)
def patterns(k, a):
    return tuple(sum(1 << i for i in positions) for positions in combinations(range(k), a))


def leading_bits(mask, k):
    return next((i for i in range(k) if not mask & (1 << i)), k)


@lru_cache(None)
def contain(population, hits, required):
    if required > hits:
        return F(0)
    return F(comb(hits, required), comb(population, required))


@lru_cache(None)
def middle_actions(k, old_mask):
    """Keep an initial shared run, then use old labels in reverse order."""
    a = old_mask.bit_count()
    old = [p for p in range(k) if old_mask & (1 << p)]
    actions = set()
    for subset in patterns(k, a):
        first_run = min(leading_bits(subset, k), leading_bits(old_mask, k))
        for keep in range(first_run + 1):
            order = iter(old[:keep] + old[keep:][::-1])
            actions.add(tuple(next(order) if subset & (1 << p) else -1 for p in range(k)))
    return tuple(sorted(actions))


@lru_cache(None)
def tails(k, old_mask, action):
    """Region requirements of the first path, second path, and their union."""
    second_old = 0
    out = []
    for h, label in enumerate(action, 1):
        if label >= 0:
            second_old |= 1 << label
        first_old = ((1 << h) - 1) & old_mask
        i, j = first_old.bit_count(), second_old.bit_count()
        out.append((i, h - i, j, h - j, (first_old | second_old).bit_count()))
    return tuple(out)


def middle_cost(k, old_mask, action, a, b, c, z):
    shared = next((i for i, label in enumerate(action) if label != i), k)
    savings = F(shared)
    for i, first_only, j, second_only, both in tails(k, old_mask, action):
        px = contain(k - a, b - z, first_only)
        py = contain(k - a, c - z, second_only)
        savings += contain(a, z, i) * px + contain(a, z, j) * py - contain(a, z, both) * px * py
    return 3 * k - savings


def window_two_cost(k, pattern, a, b, c, z):
    h_b = leading_bits(pattern, k)
    base = max(h_b, c)
    savings = F(base)
    for h in range(1, k + 1):
        old = (pattern & ((1 << h) - 1)).bit_count()
        p = contain(a, z, old) * contain(k - a, b - z, h - old)
        savings += (int(h <= h_b) + int(h > base)) * p
    return 3 * k - savings


def baseline(k, window, state):
    if window == 2:
        return (1 << state) - 1
    run = leading_bits(state, k)
    other_old = [i for i in reversed(range(run, k)) if state & (1 << i)]
    return tuple(list(range(run)) + other_old + [-1] * (k - state.bit_count()))


def game(k, window, *, reduce=True):
    """Return normalized costs weighted by each information state's probability."""
    shapes = tuple(templates(k))
    actions = {}
    if window == 1:
        for state in range(1 << k):
            if reduce:
                actions[state] = middle_actions(k, state)
            else:
                old = [i for i in range(k) if state & (1 << i)]
                actions[state] = tuple(sorted(set(permutations(old + [-1] * (k - len(old))))))
    elif window == 2:
        actions = {a: patterns(k, a) for a in range(k + 1)}
    else:
        raise ValueError('only windows 1 and 2 need decisions')
    row = {}
    for shape in shapes:
        z, *pairs = shape
        orders = Counter(permutations(pairs))
        for state, moves in actions.items():
            a = state.bit_count() if window == 1 else state
            orders_a = [(b, c, mult) for (ab, b, c), mult in orders.items() if ab == a]
            if not orders_a:
                continue
            denominator = 6 * offline(k, shape) * (comb(k, a) if window == 1 else 1)
            for move in moves:
                total = F(0)
                for b, c, mult in orders_a:
                    if window == 1:
                        total += mult * middle_cost(k, state, move, a, b, c, z)
                    else:
                        total += mult * window_two_cost(k, move, a, b, c, z)
                row[shape, state, move] = total / denominator
    return shapes, actions, row


def solve(game_data, k, window, *, denominator, baseline_rule=None):
    import numpy as np
    from scipy.optimize import linprog

    shapes, actions, row = game_data
    if baseline_rule is None:
        baseline_rule = lambda state: baseline(k, window, state)
    variables = [(s, a) for s, moves in actions.items() for a in moves]
    costs = np.array([[float(row.get((shape, s, a), 0)) for s, a in variables] for shape in shapes])
    constraints = np.array([[int(s == t) for s, _ in variables] + [0] for t in actions])
    model = linprog([0] * len(variables) + [1], A_eq=constraints, b_eq=np.ones(len(actions)),
                    A_ub=np.column_stack((costs, -np.ones(len(shapes)))), b_ub=np.zeros(len(shapes)),
                    method='highs')
    if not model.success:
        raise RuntimeError(model.message)
    value = F(float(model.fun)).limit_denominator(denominator)
    tie = linprog([int(a != baseline_rule(s)) for s, a in variables],
                  A_eq=constraints[:, :-1], b_eq=np.ones(len(actions)),
                  A_ub=costs, b_ub=np.full(len(shapes), float(value)), method='highs')
    if not tie.success:
        raise RuntimeError(tie.message)
    primal = {(s, a): F(float(x)).limit_denominator(denominator)
              for (s, a), x in zip(variables, tie.x) if x > 1e-10}
    dual = {shape: F(float(-y)).limit_denominator(denominator)
            for shape, y in zip(shapes, model.ineqlin.marginals) if y < -1e-10}
    if certificate(game_data, primal, dual)[1] != value:
        # Recover the mixtures on the discovered face by rational elimination.
        # Floating-point primal probabilities are never used as a certificate.
        source = {s: [a for a in moves if (s, a) in primal] for s, moves in actions.items()}
        free = [(s, a) for s, moves in source.items() for a in moves[1:]]
        residual = costs @ tie.x - float(value)
        equation_order = sorted(range(len(shapes)), key=lambda i: (shapes[i] not in dual, abs(residual[i])))
        pivots = {}
        for i in equation_order:
            if abs(residual[i]) > 1e-6:
                continue
            shape = shapes[i]
            base = {s: row.get((shape, s, moves[0]), F(0)) for s, moves in source.items()}
            eq = [row.get((shape, s, a), F(0)) - base[s] for s, a in free] + [value - sum(base.values())]
            for j in sorted(pivots):
                fac = eq[j]
                eq = [x - fac * y for x, y in zip(eq, pivots[j])]
            lead = next((j for j, x in enumerate(eq[:-1]) if x), None)
            if lead is None:
                continue
            fac = eq[lead]
            eq = [x / fac for x in eq]
            for j, old in list(pivots.items()):
                fac = old[lead]
                pivots[j] = [x - fac * y for x, y in zip(old, eq)]
            pivots[lead] = eq
            if len(pivots) == len(free):
                break
        if len(pivots) == len(free):
            primal = {key: pivots[j][-1] for j, key in enumerate(free)}
            for s, moves in source.items():
                primal[s, moves[0]] = 1 - sum(primal[s, a] for a in moves[1:])
    return primal, dual


def certificate(game_data, primal, dual):
    shapes, actions, row = game_data
    assert all(p >= 0 for p in primal.values()) and all(p >= 0 for p in dual.values())
    assert all(s in actions and a in actions[s] for s, a in primal)
    assert set(dual).issubset(shapes) and sum(dual.values()) == 1
    for s, moves in actions.items():
        assert sum(primal.get((s, a), 0) for a in moves) == 1
    upper = max(sum(p * row.get((shape, s, a), 0) for (s, a), p in primal.items()) for shape in shapes)
    lower = sum(min(sum(y * row.get((shape, s, a), 0) for shape, y in dual.items()) for a in moves)
                for s, moves in actions.items())
    return lower, upper


def stored(k, window):
    """Known rational certificates, independent of any optimization package."""
    single = {2: (1, 1, 1, 2), 3: (2, 2, 2, 3), 4: (2, 2, 2, 3), 5: (3, 3, 3, 4)}
    v1 = {2: F(7, 6), 3: F(5, 4), 4: F(47, 36), 5: F(41, 30), 6: F(21199, 14874)}
    v2 = {2: F(19, 18), 3: F(13, 12), 4: F(8, 7), 5: F(19, 16), 6: F(11, 9),
          7: F(5, 4), 8: F(14, 11), 9: F(31, 24)}
    g = game(k, window)
    p = {(s, baseline(k, window, s)): F(1) for s in g[1]}
    if window == 2:
        shape = single[k] if k <= 3 else (k - 2, k - 1, k - 1, k - 1)
        return g, p, {shape: F(1)}, v2[k]
    if k < 6:
        return g, p, {single[k]: F(1)}, v1[k]
    if k != 6:
        raise ValueError('no stored W=1 certificate for this k')
    for s, a, weight in [
        (27, (0, 1, 4, -1, -1, 3), F(1849, 2479)),
        (46, (5, 3, 2, -1, -1, 1), F(1)),
        (59, (0, 1, 5, -1, 4, 3), F(1)),
        (61, (0, 5, 4, -1, 3, 2), F(510, 2479)),
        (62, (5, 4, -1, 3, 2, 1), F(1)),
    ]:
        p[s, baseline(k, window, s)] -= weight
        p[s, a] = weight
    d = {(3, 4, 4, 5): F(1800, 2479), (4, 4, 4, 5): F(675, 2479), (5, 5, 5, 5): F(4, 2479)}
    return g, p, d, v1[k]


def literal_checks():
    """Use per-label permutations and actual trie prefixes at k=2,3."""
    checked = 0
    for k in (2, 3):
        for z, x, y, zz in templates(k):
            for a, b, c in set(permutations((x, y, zz))):
                for mask in patterns(k, a):
                    old = [i for i in range(k) if mask & (1 << i)]
                    first_only = [i for i in range(k) if i not in old]
                    new = list(range(k, 2 * k - a))
                    second_set = set(old + new)
                    worlds = [set(sa + sb + sc) | set(range(2*k, 2*k + k-b-c+z))
                              for sa in combinations(old, z) for sb in combinations(first_only, b-z)
                              for sc in combinations(new, c-z)]
                    for action in set(permutations(old + [-1] * len(new))):
                        fresh = iter(new)
                        middle = tuple(next(fresh) if label == -1 else label for label in action)
                        first = tuple(range(k))
                        paths = {p[:h] for p in (first, middle) for h in range(1, k+1)}
                        avg = sum(min(len(paths | {p[:h] for h in range(1, k+1)}) for p in permutations(w))
                                  for w in worlds)
                        assert F(avg, len(worlds)) == middle_cost(k, mask, action, a, b, c, z)
                        checked += 1
                    # Once the third request is shown both remaining paths are freely chosen.
                    first_trie = {tuple(range(h)) for h in range(1, k+1)}
                    avg = sum(min(len(first_trie | {p[:h] for p in (pb, pc) for h in range(1, k+1)})
                                  for pb in permutations(second_set) for pc in permutations(w)) for w in worlds)
                    assert F(avg, len(worlds)) == window_two_cost(k, mask, a, b, c, z)
                    checked += 1
    return checked


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--k', type=int, default=3)
    parser.add_argument('--window', type=int, default=1, choices=(1, 2))
    parser.add_argument('--all-actions', action='store_true')
    parser.add_argument('--show', action='store_true')
    parser.add_argument('--discover', action='store_true', help='solve a new game using SciPy')
    parser.add_argument('--extended', action='store_true', help='check every stored certificate')
    args = parser.parse_args()
    if not args.discover:
        print('Literal trie cost comparisons:', literal_checks())
        cases = ([(k, 1) for k in range(2, 7)] + [(k, 2) for k in range(2, 10)]
                 if args.extended else [(args.k, args.window)])
        for k, w in cases:
            g, p, d, target = stored(k, w)
            assert certificate(g, p, d) == (target, target)
            print('Stored exact (k, W, Venn shapes, value):', (k, w, len(g[0]), str(target)))
            if (k, w) == (6, 1):
                best = max(sum(min(g[2].get((t, s, a), 0) for a in moves) for s, moves in g[1].items())
                           for t in g[0])
                assert best == F(229, 162) < target
        return
    g = game(args.k, args.window, reduce=not args.all_actions)
    primal, dual = solve(g, args.k, args.window, denominator=10**8)
    lower, upper = certificate(g, primal, dual)
    print('k, W, templates, actions:', args.k, args.window, len(g[0]), sum(map(len, g[1].values())))
    print('exact lower and upper:', lower, upper)
    print('hard shapes (triple and sorted pair intersections):', dual)
    if args.show:
        for state in g[1]:
            if primal.get((state, baseline(args.k, args.window, state)), 0) != 1:
                print('change at', state, [(a, p) for (s, a), p in primal.items() if s == state])
    assert lower == upper


if __name__ == '__main__':
    main()
