"""Exact small-instance implementation for the dyadic unit-weight paper.

The Bayesian weights and all draws are discrete. Enumeration limits protect the
machine during finite checks; they are not assumptions of the theorems.
"""

from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, lcm
from random import Random


MAX_PREFIXES = 12
MAX_BATCH_TYPES = 13


def trie_size(paths):
    return len({path[:j] for path in paths for j in range(1, len(path) + 1)})


def optimal_layouts(rows):
    """Offline oracle via the binary common-intersection hierarchy recurrence."""
    types = tuple(sorted(set(rows)))
    if not types:
        return {}
    if len(types) > MAX_BATCH_TYPES:
        raise ValueError("The finite oracle is limited to 13 distinct requests.")
    sets = tuple(map(frozenset, types))

    @cache
    def common(mask):
        bit = mask & -mask
        row = sets[bit.bit_length() - 1]
        return row if mask == bit else row & common(mask ^ bit)

    @cache
    def best(mask):
        if mask.bit_count() == 1:
            return 0, 0
        total_shared = len(common(mask))
        first_bit = mask & -mask
        optimum = -1
        split = 0
        child = (mask - 1) & mask
        while child:
            if child & first_bit:
                saving = total_shared + best(child)[0] + best(mask ^ child)[0]
                if saving > optimum:
                    optimum, split = saving, child
            child = (child - 1) & mask
        return optimum, split

    layouts = {}

    def expand(mask, path):
        current = path + tuple(sorted(common(mask) - set(path)))
        if mask.bit_count() == 1:
            layouts[types[mask.bit_length() - 1]] = current
            return
        split = best(mask)[1]
        expand(split, current)
        expand(mask ^ split, current)

    root = (1 << len(types)) - 1
    expand(root, ())
    assert trie_size(layouts.values()) == sum(map(len, types)) - best(root)[0]
    return layouts


def grid(k, s):
    if not (s >= 1 and s.bit_count() == 1 and 2 * s <= k):
        raise ValueError("The dyadic model needs a power of two s at most k/2.")
    capacity = 1 << (k - 1).bit_length()
    return tuple(1 << j for j in range(s.bit_length() - 1, capacity.bit_length() - 1))


def dictionary(anchors, k, s, t):
    """Generate the dyadic construction with exact prefix length k-t."""
    capacity = 1 << (k - 1).bit_length()
    if t not in grid(k, s):
        raise ValueError("Residual length t is not in the dyadic grid.")
    width = t // s
    cells = capacity // width
    if comb(cells, s) > 100_000:
        raise ValueError("Too many cell subsets for an exhaustive finite check.")
    prefixes = set()
    for row in sorted(set(anchors)):
        for removed in combinations(range(cells), s):
            marked = set(removed)
            kept = [label for pos, label in enumerate(row) if pos // width not in marked]
            prefixes.add(tuple(kept[:k - t]))
            if len(prefixes) > MAX_PREFIXES:
                raise ValueError("The exact posterior is limited to 12 dictionary entries.")
    return tuple(sorted(prefixes))


def draw_index(weights, rng):
    ticket = rng.randrange(sum(weights))
    for i, weight in enumerate(weights):
        if ticket < weight:
            return i
        ticket -= weight
    raise ArithmeticError("Weights did not define a finite distribution.")


class ModelSpace:
    def __init__(self, prefixes, penalty, copies):
        self.prefixes = tuple(prefixes)
        self.label_sets = tuple(map(frozenset, prefixes))
        self.copies = copies
        self.size = len(prefixes)
        if not (1 <= copies and 1 <= penalty and self.size <= MAX_PREFIXES):
            raise ValueError("Invalid finite-model size, copy count or penalty.")
        binomials = [comb(self.size, j) for j in range(self.size + 1)]
        multiple = lcm(*binomials)
        by_size = [(multiple // count) << (penalty * (self.size - j))
                   for j, count in enumerate(binomials)]
        self.prior = tuple(by_size[mask.bit_count()] for mask in range(1 << self.size))

    def matching(self, row):
        labels = frozenset(row)
        return sum(1 << i for i, prefix in enumerate(self.label_sets) if prefix <= labels)

    def update(self, weights, row):
        matches = self.matching(row)
        # Common rescaling makes the soft likelihood eta=1/(L+1) integral.
        return tuple(w * (self.copies + 1) if mask & matches else w
                     for mask, w in enumerate(weights))

    def posterior(self, calibration):
        weights = self.prior
        for row in calibration:
            weights = self.update(weights, row)
        return weights

    def miss(self, weights, row):
        matches = self.matching(row)
        return Fraction(sum(w for mask, w in enumerate(weights) if not mask & matches),
                        sum(weights))

    def evidence(self, weights, steps):
        return Fraction(sum(weights), sum(self.prior) * (self.copies + 1) ** steps)

    def sample_union(self, weights, rng):
        selected = 0
        for _ in range(self.copies):
            selected |= draw_index(weights, rng)
        return selected

    def union_distribution(self, weights):
        """Integer subset zeta transform, power, then Möbius inversion."""
        mass = list(weights)
        for j in range(self.size):
            bit = 1 << j
            for mask in range(len(mass)):
                if mask & bit:
                    mass[mask] += mass[mask ^ bit]
        mass = [value ** self.copies for value in mass]
        for j in range(self.size):
            bit = 1 << j
            for mask in range(len(mass)):
                if mask & bit:
                    mass[mask] -= mass[mask ^ bit]
        assert min(mass) >= 0 and sum(mass) == sum(weights) ** self.copies
        return tuple(mass)

    def decode(self, mask):
        return tuple(p for i, p in enumerate(self.prefixes) if mask >> i & 1)


def select_layout(row, prefixes):
    labels = set(row)
    # Candidates of equal length have the same cost allowance in the proof.
    prefix = min((p for p in prefixes if set(p) <= labels),
                 key=lambda path: (-len(path), path), default=())
    return prefix + tuple(sorted(labels - set(prefix)))


def time_segments(p, end):
    if not (2 <= p < end):
        raise ValueError("A learning stage requires 2 <= p < end.")
    previous, start = p // 2, p
    while start < end:
        stop = min(2 * start, end)
        yield range(previous, start), range(start, stop)
        previous, start = start, stop


@dataclass(frozen=True)
class Parameters:
    warm_batches: int
    scales: tuple
    copies: int
    segments_per_stage: int

    @classmethod
    def dyadic(cls, k):
        j = max(1, k.bit_length() - 1)
        g = max(1, j // 8)
        scales = tuple(1 << d for d in range((j + 2) // 3, 2 * j // 3 + 1))
        return cls(max(2, (k + j*j - 1) // (j*j)), scales or (1,), 1 << g, g)


def streaming_layouts(arrivals, n, k, window, params=None, rng=None):
    """Run the learning branch, consuming arrivals only after a slot is free.

    Rows use increasing, distinct labels. An optional small set of parameters
    exercises the same finite bound on tiny examples. The oracle and posterior
    caps above avoid accidental large enumerations.
    """
    if not (1 <= window <= n and k >= 1):
        raise ValueError("Invalid n, k or window.")
    stream = iter(arrivals)
    history = []
    memo = {}

    def read_one():
        row = tuple(next(stream))
        if len(row) != k or tuple(sorted(set(row))) != row:
            raise ValueError("A request must be a sorted tuple of k distinct labels.")
        history.append(row)
        return row

    if k == 1:
        for _ in range(n):
            yield read_one()
        return
    params = params or Parameters.dyadic(k)
    rng = rng or Random()
    for _ in range(params.warm_batches):
        batch = [read_one() for _ in range(min(window, n - len(history)))]
        if not batch:
            return
        layouts = optimal_layouts(batch)
        for row in batch:
            yield memo.setdefault(row, layouts[row])
    while len(history) < n:
        start = len(history)
        end = min(n, start << params.segments_per_stage)
        anchor_count = start // 2
        s = rng.choice(params.scales)
        spaces = [ModelSpace(dictionary(history[:anchor_count], k, s, t), s, params.copies)
                  for t in grid(k, s)]
        for cutoffs, testing in time_segments(start, end):
            cutoff = rng.choice(cutoffs)
            selected = []
            for space in spaces:
                weights = space.posterior(history[anchor_count:cutoff])
                selected.extend(space.decode(space.sample_union(weights, rng)))
            for _ in testing:
                row = read_one()
                if row not in memo:
                    memo[row] = select_layout(row, selected)
                yield memo[row]
