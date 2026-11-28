"""Exact finite benchmarks for a known, uniform, independent request law."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache, lru_cache
from itertools import combinations, permutations, product
from math import comb


def balanced_bill(n, k, holes):
    """Expected structural bill of the deterministic balanced binary layout."""
    unit = k + holes
    levels = Counter({n: 1})
    total = F(k)
    while levels:
        following = Counter()
        for size, count in levels.items():
            if size < 2:
                continue
            total += count * (unit * (1 - F(k, unit)**size) - holes)
            following[size//2] += count
            following[size-size//2] += count
        levels = following
    return total


def width_one_bill(n, k, holes):
    """Sum the depth-wise lower bound before each of n independent rows."""
    choices = comb(k + holes, holes)
    total = F()
    for depth in range(1, k+1):
        p = F(comb(k+holes-depth, holes), choices)
        positive = min(n, (p.denominator+p.numerator-1)//p.numerator)
        total += positive - p * (positive*(positive-1)//2)
    return total


def lower_certificate(n, k, holes):
    return width_one_bill(n, k, holes) / balanced_bill(n, k, holes)


def display_lower(x, decimals=4):
    v = x.numerator * 10**decimals // x.denominator
    return f"{v//10**decimals}.{v%10**decimals:0{decimals}d}"


def cap_product(trees, u):
    """Check the truncated leaf-entropy inequality with integers."""
    for x in range(1, trees+1):
        for y in range(1, trees+1):
            n = x+y
            assert min(n, u)**n <= (1 << min(n, u)) * min(x, u)**x * min(y, u)**y


class KnownLawGame:
    """Optimal finite stochastic control; masks record exactly the paid trie.

    The state includes the actual buffer before a service. Every realization
    of the next independent draw is averaged after deciding. The two different
    competitive objectives are optimized separately.
    """

    def __init__(self, k, universe, n, w):
        self.k, self.universe, self.n, self.w = k, universe, n, w
        self.rows = tuple(combinations(range(universe), k))
        self.count = len(self.rows)
        self.row_index = {r: i for i, r in enumerate(self.rows)}
        paths = [p for h in range(1, k+1) for p in permutations(range(universe), h)]
        index = {p: i for i, p in enumerate(paths)}
        self.layouts = []
        self.leafbits = []
        for r in self.rows:
            orders = tuple(permutations(r))
            self.layouts.append(tuple(sum(1 << index[p[:j]] for j in range(1, k+1))
                                      for p in orders))
            self.leafbits.append(sum(1 << index[p] for p in orders))
        self.symmetries = []
        for perm in permutations(range(universe)):
            bits = tuple(1 << index[tuple(perm[j] for j in p)] for p in paths)
            types = tuple(self.row_index[tuple(sorted(perm[j] for j in r))] for r in self.rows)
            self.symmetries.append((bits, types))

    @cache
    def offline(self, seen):
        if not seen:
            return 0
        selected = [i for i in range(self.count) if seen >> i & 1]
        base = self.k * len(selected)

        @cache
        def savings(mask):
            if mask & (mask-1) == 0:
                return 0
            common = set(range(self.universe))
            for j in selected:
                if mask >> j & 1:
                    common.intersection_update(self.rows[j])
            first = mask & -mask
            best = 0
            left = (mask-1) & mask
            while left:
                if left & first:
                    best = max(best, savings(left) + savings(mask ^ left))
                left = (left-1) & mask
            return len(common)+best
        return base-savings(seen)

    @lru_cache(maxsize=150000)
    def canon(self, paid, buffer):
        occupied = []
        x = paid
        while x:
            bit = x & -x
            occupied.append(bit.bit_length()-1)
            x -= bit
        return min((sum(bits[j] for j in occupied), tuple(sorted(types[i] for i in buffer)))
                   for bits, types in self.symmetries)

    def solve(self, enforce_limit=260000):
        count = self.count

        @cache
        def game(paid, buffer, unread):
            if game.cache_info().currsize > enforce_limit:
                raise ValueError("State limit reached in the exact small-instance game.")
            if not buffer:
                assert not unread
                seen = sum(1 << j for j, mask in enumerate(self.leafbits) if mask & paid)
                total = paid.bit_count()
                return F(total), F(total, self.offline(seen))
            best_cost = best_ratio = None
            alternatives = set()
            for row in set(buffer):
                rest = list(buffer)
                rest.remove(row)
                for path in self.layouts[row]:
                    alternatives.add(self.canon(paid | path, tuple(rest)))
            for final, rest in alternatives:
                if unread:
                    options = Counter(self.canon(final, tuple(sorted(rest+(r,))))
                                      for r in range(count))
                    cost = ratio = F()
                    for (tree, buf), mul in options.items():
                        a, b = game(tree, buf, unread-1)
                        cost += mul*a
                        ratio += mul*b
                    cost /= count
                    ratio /= count
                else:
                    cost, ratio = game(final, rest, 0)
                best_cost = cost if best_cost is None else min(best_cost, cost)
                best_ratio = ratio if best_ratio is None else min(best_ratio, ratio)
            return best_cost, best_ratio

        warm = min(self.w, self.n)
        initial = Counter(self.canon(0, tuple(sorted(q))) for q in product(range(count), repeat=warm))
        cost = ratio = F()
        for (tree, buf), multiplicity in initial.items():
            a, b = game(tree, buf, self.n-warm)
            cost += multiplicity*a
            ratio += multiplicity*b
        answer = cost/count**warm, ratio/count**warm, game.cache_info().currsize
        game.cache_clear()
        self.canon.cache_clear()
        return answer

    def offline_mean(self):
        law = {0: 1}
        for _ in range(self.n):
            steps = defaultdict(int)
            for seen, weight in law.items():
                for j in range(self.count):
                    steps[seen | (1 << j)] += weight
            law = steps
        return F(sum(weight*self.offline(seen) for seen, weight in law.items()), self.count**self.n)


def main():
    parser = ArgumentParser()
    parser.add_argument("--extended", action="store_true")
    extended = parser.parse_args().extended
    for u in range(1, 55):
        cap_product(85, u)
    print("Truncated-entropy splits:", 54*85**2, flush=True)
    for k in (8, 16, 64, 256, 1024):
        candidates = [(lower_certificate(k, k, d), d)
                      for d in range(1, 2*k.bit_length()+1)]
        cr, d = max(candidates)
        print("Known uniform iid certificate, n=k, W=1 (k,d,ratio):",
              k, d, display_lower(cr), flush=True)
    tests = [(2, 3, 3, w) for w in (1, 2, 3)] + [(3, 4, 3, w) for w in (1, 2, 3)]
    if extended:
        tests.extend([(2, 3, 5, 2), (3, 4, 4, 1), (3, 4, 4, 2), (3, 4, 4, 4)])
    for k, universe, n, w in tests:
        model = KnownLawGame(k, universe, n, w)
        opt = model.offline_mean()
        cost, eratio, states = model.solve()
        if w == 1:
            assert cost >= width_one_bill(n, k, universe-k)
            assert cost / opt >= lower_certificate(n, k, universe-k)
        if w >= n:
            assert cost == opt and eratio == 1
        assert opt <= balanced_bill(n, k, universe-k)
        print("Bellman exact (k,alphabet,n,W):", (k,universe,n,w), "E[OPT]:", str(opt),
              "E[ALG]:", str(cost), "E[ALG]/E[OPT]:", str(cost/opt),
              "min E[ALG/OPT]:", str(eratio), "states:", states, flush=True)


if __name__ == "__main__":
    main()
