"""Independent exact finite checks for the multiplicative-weights construction.

The LP oracle enumerates vertices in at most four active coordinates. Extra
unused coordinates deliberately lower the initial probability of useful items.
No floating-point inequality is used in the pathwise checks.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import prod


def linear_solution(equations):
    size = len(equations)
    table = [list(map(F, row)) for row in equations]
    for j in range(size):
        pivot = next((i for i in range(j, size) if table[i][j]), None)
        if pivot is None:
            return None
        table[j], table[pivot] = table[pivot], table[j]
        table[j] = [a / table[j][j] for a in table[j]]
        for i in range(size):
            if i != j and table[i][j]:
                factor = table[i][j]
                table[i] = [a - factor * b for a, b in zip(table[i], table[j])]
    return tuple(row[-1] for row in table)


@cache
def vertices(active):
    all_masks = range(1, 1 << active)
    equalities = [(tuple(int(mask >> j & 1) for j in range(active)) + (1,))
                  for mask in all_masks]
    equalities.extend(tuple(int(i == j) for i in range(active)) + (0,)
                      for j in range(active))
    points = set()
    for choice in combinations(equalities, active):
        point = linear_solution(choice)
        if point is not None and all(0 <= x <= 1 for x in point):
            points.add(point)
    result = []
    for point in points:
        covered = sum(1 << mask for mask in all_masks
                      if sum(point[j] for j in range(active) if mask >> j & 1) >= 1)
        result.append((sum(point), covered, point))
    return tuple(sorted(result))


@cache
def fractional_cover(active, observed):
    return next(item for item in vertices(active) if observed & ~item[1] == 0)


def budgets(dimension):
    powers = tuple(1 << j for j in range(dimension.bit_length()))
    return powers if powers[-1] == dimension else powers + (dimension,)


def round_budget(value, banks):
    return next(b for b in banks if b >= max(1, value))


def update_limit(dimension, b, growth):
    if growth < 2 or growth & (growth-1):
        raise ValueError("The counter rule uses a power-of-two update factor.")
    log_ratio = 0
    while (b << log_ratio) < dimension:
        log_ratio += 1
    exponent = growth.bit_length()-1
    return (2*b*log_ratio+exponent-1)//exponent


def calibrate(rows, active, dimension, tau, growth):
    banks = budgets(dimension)
    weights = {b: [1] * active for b in banks}
    counters = dict.fromkeys(banks, 0)
    limits = {b: update_limit(dimension, b, growth) for b in banks}
    observed = 0
    records = []
    unused = dimension - active
    for mask in rows:
        optimum, _, _ = fractional_cover(active, observed)
        cap = next(b for b in banks if counters[b] <= limits[b])
        assert cap <= round_budget(optimum, banks)
        flags = []
        for b, vec in weights.items():
            mass = sum(vec[j] for j in range(active) if mask >> j & 1)
            total = unused + sum(vec)
            if mask and b * mass * tau.denominator < tau.numerator * total:
                flags.append(b)
                counters[b] += 1
                for j in range(active):
                    if mask >> j & 1:
                        vec[j] *= growth
                assert unused + sum(vec) == total + (growth - 1) * mass
        if mask:
            observed |= 1 << mask
        after = fractional_cover(active, observed)[0]
        assert all(counters[b] <= limits[b] for b in banks if after <= b)
        hard = not mask or all(b in flags for b in banks if b <= cap)
        records.append((mask, cap, tuple(flags), hard, after))
    return banks, records


@cache
def charge_ok(dimension, q, bank, count, exceptions, tau, growth):
    """Exponentiated potential inequality; all arguments have finite support."""
    step = (1 + (growth - 1) * tau / bank) ** q / growth
    return F(dimension, q) ** q * growth ** exceptions * step ** count >= 1


def check_path(rows, active, dimension, tau, growth):
    banks, records = calibrate(rows, active, dimension, tau, growth)
    for b in banks:
        before = [r for r in records if r[-1] <= b]
        flagged = sum(b in r[2] for r in before)
        assert charge_ok(dimension, b, b, flagged, 0, tau, growth)
        hard_at_cap = sum(mask and cap == b and hard for mask, cap, _, hard, _ in records)
        assert hard_at_cap <= update_limit(dimension, b, growth) + 1

    checked = 0
    for comparator in range(1, 1 << active):
        q = comparator.bit_count()
        main = round_budget(q, banks)
        missed = sum(not (r & comparator) for r in rows)
        main_updates = sum(main in rec[2] for rec in records)
        assert charge_ok(dimension, q, main, main_updates, missed, tau, growth)
        accounted = 0
        for mask, cap, flags, hard, after in records:
            assert cap <= 2 * (q + missed)
            if not hard:
                continue
            if not mask:
                assert not mask & comparator
            elif cap < main:
                assert cap in flags
            else:
                assert main in flags
            accounted += 1
        assert accounted == sum(rec[3] for rec in records)
        checked += 1
    return checked


def check_fractional_oracle():
    for active in range(1, 5):
        rows = list(range(1, 1 << active))
        for mask in rows:
            assert fractional_cover(active, 1 << mask)[0] == 1
        disjoint = sum(1 << (1 << j) for j in range(active))
        assert fractional_cover(active, disjoint)[0] == active
        if active >= 2:
            complements = sum(1 << (rows[-1] ^ (1 << j)) for j in range(active))
            assert fractional_cover(active, complements)[0] == F(active, active - 1)
        assert fractional_cover(active, 0)[0] == 0
    # Explicit primal and dual feasible solutions of equal cost above.
    return tuple(len(vertices(k)) for k in range(1, 5))


def check_field():
    prime = 29
    weights = (1, 7, 2, 5)
    tests = [1, 2, 3, 5, 8, 12]
    cutoffs = [sum(weights[:j]) for j in range(1, len(weights) + 1)]
    table = [next(j for j, c in enumerate(cutoffs) if v * sum(weights) < c * prime)
             for v in range(prime)]
    for subset in range(1 << len(weights)):
        true = F(sum(w for j, w in enumerate(weights) if subset >> j & 1), sum(weights))
        rounded = F(sum((subset >> j) & 1 for j in table), prime)
        assert abs(rounded - true) <= F(subset.bit_count(), prime)
    count = 0
    for left, right in combinations(tests, 2):
        pairs = {((u * left + v) % prime, (u * right + v) % prime)
                 for u, v in product(range(prime), repeat=2)}
        assert len(pairs) == prime**2
        count += len(pairs)
    for subset in range(1, 1 << len(weights)):
        hits = [sum((subset >> table[(u * j + v) % prime]) & 1 for j in tests)
                for u, v in product(range(prime), repeat=2)]
        mean = F(sum(hits), len(hits))
        variance = F(sum(h*h for h in hits), len(hits)) - mean**2
        assert variance <= mean
        assert F(hits.count(0), len(hits)) * mean <= 1
    return count


def main():
    parser = ArgumentParser()
    parser.add_argument("--depth", type=int, default=3, choices=(2, 3, 4, 5))
    depth = parser.parse_args().depth
    print("LP vertices by dimension:", check_fractional_oracle(), flush=True)
    total = paths = 0
    tau, growth = F(1, 8), 4
    for active, dimension, length in ((3, 3, depth), (3, 13, depth + 1), (4, 16, depth)):
        for rows in product(range(1 << active), repeat=length):
            total += check_path(rows, active, dimension, tau, growth)
            paths += 1
        print("Checked cumulative incidence histories:", paths, flush=True)
    gradual = (1, 2, 4, 0, 8, 3, 5, 9, 6, 10, 12, 14, 11, 7, 13, 15)
    for length in (1, 2, 4):
        for offset in range(len(gradual)):
            order = (gradual[offset:] + gradual[:offset]) * length
            total += check_path(order, 4, 32, tau, growth)
            paths += 1
    _, switched = calibrate((1, 2, 4, 8)*10, 4, 32, tau, growth)
    assert max(rec[1] for rec in switched) > 1
    print("Final histories, comparator/path pairs:", paths, total)
    print("Pairwise-uniform finite-field outputs:", check_field())


if __name__ == "__main__":
    main()
