"""Exact tests for the buffer and capacity tradeoff on disjoint request types."""

import argparse
import itertools
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from math import comb


def phi(z):
    j = int(z)
    return (j + 1 - z) / j + (z - j) / (j + 1)


def uniform_cost(m, p, w):
    cold = 1 - F(p, m)
    return cold * phi(1 + 2 * F(w - 1, m) / cold) if cold > 0 else F(0)


def exact_paging(m, p, w, n):
    """Average over the next unknown color after optimizing the current service."""
    @cache
    def value(left, pending, resident):
        if not any(pending):
            return F(0)
        options = []
        for color, count in enumerate(pending):
            if not count:
                continue
            rest = list(pending)
            rest[color] -= 1
            accessed = resident | (1 << color)
            miss = int(accessed != resident)
            caches = [accessed]
            if accessed.bit_count() > p:
                # Even bypassing the just-computed page is allowed here.
                caches = [accessed ^ (1 << i) for i in range(m) if accessed >> i & 1]
            for new_cache in caches:
                if not left:
                    options.append(miss + value(0, tuple(rest), new_cache))
                    continue
                total = F(0)
                for new_color in range(m):
                    rest[new_color] += 1
                    total += value(left - 1, tuple(rest), new_cache)
                    rest[new_color] -= 1
                options.append(miss + total / m)
        return min(options)

    initial = min(w, n)
    weights = Counter(tuple(row.count(i) for i in range(m))
                      for row in itertools.product(range(m), repeat=initial))
    optimal = sum(weight * value(n - initial, counts, 0) for counts, weight in weights.items())
    answer = optimal / m**initial
    states = value.cache_info().currsize
    value.cache_clear()
    return answer, states


def stationary_check(rate, ttl, j, delta):
    """Verify every balance equation of the discrete geometric waiting-time analogue."""
    z = j + delta
    batch_mean = 1 / phi(z)
    law = {j: (1 - delta) * batch_mean / j, j + 1: delta * batch_mean / (j + 1)}
    assert sum(law.values()) == 1
    assert sum(b * (b - 1) * prob for b, prob in law.items()) == batch_mean * (z - 1)
    quiet = 1 - rate
    d = quiet**(-ttl) - 1
    hot = d / (d + batch_mean)
    norm = sum(quiet**s for s in range(ttl))
    before = {('hot', age): hot * quiet**age / norm for age in range(ttl)}
    before.update({(b, q): (1 - hot) * prob / batch_mean
                   for b, prob in law.items() for q in range(b)})
    after = defaultdict(F)
    starts = F(0)
    backlog = F(0)
    for (state, age), prob in before.items():
        if state == 'hot':
            after['hot', 0] += prob * rate
            if age + 1 < ttl:
                after['hot', age + 1] += prob * quiet
            else:
                for batch, chance in law.items():
                    after[batch, 0] += prob * quiet * chance
            continue
        batch = state
        backlog += age * prob
        after[batch, age] += prob * quiet
        if age + 1 == batch:
            after['hot', 0] += prob * rate
            starts += prob * rate
        else:
            after[batch, age + 1] += prob * rate
    assert all(before[state] == after[state] for state in before.keys() | after.keys())
    assert sum(after.values()) == 1
    assert backlog == (1 - hot) * (z - 1) / 2
    assert starts == rate * (1 - hot) * phi(z)
    return len(before)


def depth_account(stream, m, k, w, capacity):
    """Literal prefix-node LRU using two layouts, with raw-arrival debts at every depth."""
    cache_times = {}
    debt = [[0] * k for _ in range(m)]
    pending = []
    next_pos = clock = total_cost = collisions = issued = 0
    groups = Counter()
    layouts = [tuple(color * k + j for j in range(k)) for color in range(m)]
    while next_pos < len(stream) or pending:
        while next_pos < len(stream) and len(pending) < w:
            color = stream[next_pos]
            pending.append((color, next_pos))
            levels = {len(prefix) for prefix in cache_times if prefix[0] // k == color}
            for h in range(k):
                if h + 1 not in levels:
                    collisions += debt[color][h]
                    debt[color][h] += 1
                    issued += 1
            next_pos += 1
        chosen = max(range(len(pending)), key=lambda j: (
            sum(other == pending[j][0] for other, _ in pending), -pending[j][1]))
        color, index = pending.pop(chosen)
        path = layouts[color] if index % 2 == 0 else layouts[color][::-1]
        for h in range(1, k + 1):
            prefix = path[:h]
            clock += 1
            if prefix not in cache_times:
                if len(cache_times) == capacity:
                    parents = {v[:-1] for v in cache_times}
                    leaves = [v for v in cache_times if v not in parents and v != prefix[:-1]]
                    del cache_times[min(leaves, key=cache_times.get)]
                total_cost += 1
                cleared = debt[color][h - 1]
                if cleared:
                    groups[cleared] += 1
                    debt[color][h - 1] = 0
            cache_times[prefix] = clock
    assert issued == sum(b * count for b, count in groups.items())
    assert collisions == sum(comb(b, 2) * count for b, count in groups.items())
    assert total_cost >= sum(groups.values()) and all(not any(row) for row in debt)
    return issued, collisions, total_cost


def main(extended):
    profiles = rates = balances = games = states = traces = 0
    for denominator in range(1, 25):
        for numerator in range(1, denominator * 3 + 1):
            a = F(numerator, denominator)
            values = {j: F(j, 2 * (j + 1)) / (1 + a * j) for j in range(1, 30)}
            peak = max(values.values())
            for j, value in values.items():
                if value == peak:
                    u = a + F(2, j)
                    assert u * phi(1 + 2 / u) / (a + u)**2 == peak
                    assert a >= F(1, j * (j + 1)) and (j == 1 or a <= F(1, j * (j - 1)))
            if a >= F(1, 2):
                assert peak == 1 / (4 * (1 + a))
            for r in range(1, 40):
                u = F(r, 9)
                assert u * phi(1 + 2 / u) / (a + u)**2 <= peak
                profiles += 1
    for rate in (F(1, 11), F(1, 5), F(2, 5), F(5, 7), F(9, 10)):
        for ttl, j, delta in itertools.product(range(1, 7), range(1, 6), (F(0), F(1, 3), F(1, 2), F(3, 4))):
            balances += stationary_check(rate, ttl, j, delta)
            rates += 1
    for m in range(2, 5):
        for p, w, n in itertools.product(range(1, m), range(1, 4), range(2, 11 if extended else 7)):
            opt, count = exact_paging(m, p, w, n)
            assert opt >= n * uniform_cost(m, p, w)
            games += 1
            states += count
    for m, k, w in itertools.product((2, 3), (2, 3), (1, 2, 3)):
        n = 6 if extended else 4
        for capacity in {k, k + 1, 2 * k - 1}:
            totals = [0, 0, 0]
            for stream in itertools.product(range(m), repeat=n):
                for j, amount in enumerate(depth_account(stream, m, k, w, capacity)):
                    totals[j] += amount
                traces += 1
            issued, collisions, cost = (F(v, m**n) for v in totals)
            theta = 1 - F(capacity, k * m)
            assert issued >= n * k * theta and collisions <= F(n * k * (w - 1), m)
            assert cost >= n * k * theta * phi(1 + F(2 * (w - 1), m) / theta)
    print(f'{profiles} envelopes, {rates} stationary laws and {balances} state equations; '
          f'{games} exact finite games with {states} states; {traces} literal physical prefix traces')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--extended', action='store_true')
    main(parser.parse_args().extended)
