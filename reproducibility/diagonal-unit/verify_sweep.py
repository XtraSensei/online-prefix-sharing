"""Finite checks for sorting runs, prefix-closed layer quotas and stationary page LRU."""

import argparse
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product
from math import comb, exp, expm1, factorial
from random import Random


def replacement_runs(stream, window):
    """Perform literal clockwise selection and account for pending angular distances."""
    size = len(stream)
    circle = size + 1
    pending = list(stream[:window])
    cursor = 0
    output = []
    for item in stream[window:]:
        old = sum((x - cursor) % circle for x in pending)
        chosen = min(pending, key=lambda x: (x - cursor) % circle)
        distance = (chosen - cursor) % circle
        output.append(chosen)
        pending.remove(chosen)
        pending.append(item)
        after = sum((x - chosen) % circle for x in pending)
        assert after - old == -window * distance + (item - chosen) % circle
        cursor = chosen
    output.extend(sorted(pending, key=lambda x: (x - cursor) % circle))
    assert sorted(output) == list(range(1, size + 1))
    return 1 + sum(a > b for a, b in zip(output, output[1:]))


def run_test(maximum):
    count = 0
    for size in range(1, maximum + 1):
        for window in range(1, size + 1):
            total = sum(replacement_runs(order, window)
                        for order in permutations(range(1, size + 1)))
            assert 2 * window * total <= (size + 6 * window) * factorial(size)
            count += factorial(size)
    return count


def lru_access(order, key, capacity):
    hit = key in order
    if hit:
        order.remove(key)
    order.insert(0, key)
    del order[capacity:]
    return int(not hit)


def check_size_biased(counts):
    """Sum the exact size-biased order law without using exponential clocks."""
    size = len(counts)
    weights = [Fraction(x, sum(counts)) for x in counts]
    inclusion = [[Fraction(0) for _ in counts] for _ in counts]
    for order in permutations(range(size)):
        mass = Fraction(1)
        remaining = 1
        for item in order:
            mass *= weights[item] / remaining
            remaining -= weights[item]
        for position, item in enumerate(order):
            for limit in range(position, size):
                inclusion[limit][item] += mass
    for b, chances in enumerate(inclusion, 1):
        assert sum(chances) == b
        assert all((weights[i] - weights[j]) * (chances[i] - chances[j]) >= 0
                   for i in range(size) for j in range(i))
        assert sum(p * chance for p, chance in zip(weights, chances)) >= Fraction(b, size)
    return size


def depth_quotas(widths, capacity, tail):
    length = len(widths) + tail
    base, remainder = divmod(capacity, length)
    eligible = sum(width > base for width in widths)
    large = remainder * eligible // length
    quotas = []
    for width in widths:
        extra = width > base and large > 0
        quotas.append(min(width, base) + int(extra))
        large -= int(extra)
    assert sum(quotas) + tail <= capacity
    return quotas + [1] * tail


def check_envelope(widths, capacity):
    size = len(widths)
    nu = Fraction(capacity, size)
    quotas = depth_quotas(widths, capacity, 0)
    score = sum(1 - Fraction(b, v) for b, v in zip(quotas, widths))
    fractional = sum(max(0, 1 - nu / v) for v in widths)
    index = int(2 * nu)
    peak = max((j - nu) / j**2 for j in [index, index + 1])
    assert score <= 1 + fractional and fractional <= sum(widths) * peak
    assert peak == max(max(0, (j - nu) / j**2) for j in range(1, index + 7))


def check_tree_history(menu, tail, capacity, stream):
    length = len(menu[0])
    prefix_length = length - tail
    widths = [len({row[:h] for row in menu}) for h in range(1, prefix_length + 1)]
    quotas = depth_quotas(widths, capacity, tail)
    recent = [[] for _ in range(length)]
    physical = set()
    cost = 0
    for row in stream:
        virtual_misses = sum(lru_access(recent[h - 1], row[:h], quotas[h - 1])
                             for h in range(1, length + 1))
        target = set().union(*recent)
        assert all(len(x) == 1 or x[:-1] in target for x in target)
        before = set(physical)
        for x in sorted(physical - target, key=len, reverse=True):
            assert not any(y[:-1] == x for y in physical)
            physical.remove(x)
        for h in range(1, length + 1):
            x = row[:h]
            if x not in physical:
                assert len(physical) < capacity
                assert h == 1 or x[:-1] in physical
                physical.add(x)
        assert physical == target and len(physical - before) == virtual_misses
        cost += virtual_misses
    return cost


def prefix_cost(stream):
    """LRU with exactly one full path, charged directly by adjacent common prefix."""
    cost = 0
    previous = ()
    for row in stream:
        common = next((i for i, (a, b) in enumerate(zip(previous, row)) if a != b),
                      min(len(previous), len(row)))
        cost += len(row) - common
        previous = row
    return cost


def tree_test(samples):
    rng = Random(2711)
    histories = interruptions = 0
    for _ in range(samples):
        length = rng.randrange(2, 8)
        menu = sorted({tuple(rng.randrange(2 + h % 2) for h in range(length))
                       for _ in range(rng.randrange(2, 14))})
        tail = rng.randrange(length)
        capacity = rng.randrange(length, 5 * length + 1)
        stream = rng.choices(menu, k=rng.randrange(2, 28))
        check_tree_history(menu, tail, capacity, stream)
        cost_one = check_tree_history(menu, tail, length, stream)
        assert cost_one == prefix_cost(stream)
        histories += 2
        ordered = sorted(stream)
        nodes = {row[:h] for row in ordered for h in range(1, length + 1)}
        assert prefix_cost(ordered) == len(nodes)
        cut = rng.randrange(len(ordered))
        batch = sorted(rng.choices(menu, k=rng.randrange(1, 12)))
        joined = ordered[:cut] + batch + ordered[cut:]
        assert prefix_cost(joined) <= len(nodes) + prefix_cost(batch) + length
        interruptions += 1
    return histories, interruptions


def renewal_test():
    """Obtain equilibrium by exact discrete renewal balance, then count empty arcs."""
    checks = 0
    for grid in range(2, 8):
        mass = [Fraction(2 * (grid - r), grid * (grid + 1)) for r in range(grid)]
        for r in range(grid):
            inflow = mass[0] / grid + (mass[r + 1] if r + 1 < grid else 0)
            assert inflow == mass[r]
        for slots in range(1, 5):
            cumulative = [Fraction(0) for _ in range(grid)]
            for state in product(range(grid), repeat=slots):
                probability = 1
                for r in state:
                    probability *= mass[r]
                cumulative[min(state)] += probability
            for length in range(1, grid + 1):
                hit_one = Fraction(length * (2 * grid - length + 1), grid * (grid + 1))
                assert sum(cumulative[:length]) == 1 - (1 - hit_one)**slots
                checks += 1
    return checks


def urn_test():
    cases = 0
    for counts in combinations_with_replacement(range(1, 6), 3):
        size = sum(counts)
        p = [Fraction(f, size) for f in counts]
        for seen in range(size):
            expected = Fraction(0)
            for history in product(*(range(f + 1) for f in counts)):
                if sum(history) != seen:
                    continue
                probability = Fraction(1, comb(size, seen))
                for f, h in zip(counts, history):
                    probability *= comb(f, h)
                next_law = [Fraction(f - h, size - seen) for f, h in zip(counts, history)]
                expected += probability * sum((q - u)**2 / u for q, u in zip(next_law, p))
            assert expected == Fraction(2 * seen, (size - seen) * (size - 1))
            cases += 1
        for width in range(1, size + 1):
            actual = sum(1 - Fraction(comb(size - f, width), comb(size, width)) for f in counts)
            common = min(Fraction(1), Fraction(size, 3 * (size - width + 1)))
            assert actual <= 3 * (1 - (1 - common)**width)
            cases += 1
    return cases


def frontier_test():
    points = 0
    for a in (0.01, 0.02, 0.05, 0.1, 0.25, 0.5, 1, 2, 4, 8, 15, 32, 100):
        lo, hi = 0.0, min(1 / a, 10.0)
        for _ in range(60):
            middle = (lo + hi) / 2
            if exp(middle) + middle < 1 + 1 / a:
                lo = middle
            else:
                hi = middle
        optimal_batch = (1 - a * lo) * -expm1(-lo)
        best_rolling = 0.0
        disjoint = max(j / (2 * (j + 1) * (1 + a * j)) for j in range(1, 100))
        for point in range(-1000, 1001):
            u = exp(point / 100) * max(a, 1)
            d = u / (a + u)
            rolling = d**2 * -expm1(-2 / u) / 2
            batch = d * -expm1(-1 / (a + u))
            assert rolling < batch and batch <= optimal_batch + 1e-15
            best_rolling = max(best_rolling, rolling)
            points += 1
        assert disjoint <= best_rolling < optimal_batch
    return points


def main(extended):
    histories = run_test(8 if extended else 6)
    ranks = sum(check_size_biased(counts) for m in range(1, 6)
                for counts in combinations_with_replacement(range(1, 5), m))
    envelopes = 0
    for length in range(1, (6 if extended else 4) + 1):
        for widths in combinations_with_replacement(range(1, 8), length):
            for capacity in range(length, 3 * length + 1):
                check_envelope(widths, capacity)
                envelopes += 1
    physical, interrupted = tree_test(4000 if extended else 600)
    print(f'{histories} ordered-window trajectories, {ranks} exact page laws, '
          f'{envelopes} layer allocations, {physical} physical cache histories, '
          f'{interrupted} interrupted DFS runs')
    print(f'{renewal_test()} equilibrium arc checks, {urn_test()} finite urn checks, '
          f'{frontier_test()} rolling versus batch comparisons')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--extended', action='store_true')
    main(parser.parse_args().extended)
