"""Exact checks for the arbitrary-order algorithm and distinct-type stopping times."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from random import Random


def patterns(anchor, scale, residual):
    size = len(anchor)
    grid = 1 << (size - 1).bit_length()
    budget = 2 * scale
    block = residual // budget
    output = []
    for chosen in combinations(range(grid // block), budget):
        allowed = tuple(label for j, label in enumerate(anchor) if j // block not in chosen)
        output.append(allowed[:size - residual])
    return output


def bundled_layouts(keys):
    if not keys:
        return []
    shared = set.intersection(*(set(key) for key in keys))
    front = tuple(sorted(shared))
    return [front + tuple(sorted(set(key) - shared)) for key in keys]


def phased_history(ordered, cores, scale, residual, rng, multiplier):
    size = len(ordered[0])
    centers = []
    entries = []
    certificate = {}
    m = len(patterns(ordered[0], scale, residual))
    budget = 1
    weights = []
    updates = total_updates = 0
    paths = set()
    least_verified = 0
    slots = []
    installation_bound = 0
    layouts = []
    for row in ordered:
        row_set = set(row)
        if all(len(row_set.difference(other)) > scale for other in centers):
            centers.append(row_set)
            entries.extend(patterns(row, scale, residual))
        while len(centers) > budget or updates > 4 * budget * (1 + (m - 1).bit_length()):
            budget *= 2
            weights = []
            updates = 0
        if not weights:
            weights = [1] * (budget * m)
            slots = rng.choices(range(len(weights)), weights=weights, k=multiplier * budget)
            layouts = [None] * len(slots)
            installation_bound += size * len(slots)
        group = next(i for i, core in enumerate(cores) if core <= row_set)
        if group not in certificate:
            representative = next(i for i, center in enumerate(centers)
                                  if len(row_set - center) <= scale)
            certificate[group] = next(i for i in range(representative * m, (representative + 1) * m)
                                      if set(entries[i]) <= cores[group])
        feasible = {i for i, key in enumerate(entries) if row_set.issuperset(key)}
        assert certificate[group] in feasible and len(centers) <= len(cores)
        for j, index in enumerate(slots):
            if layouts[j] is None and index < len(entries):
                layouts[j] = entries[index]
        selected = next((layouts[j] for j, index in enumerate(slots) if index in feasible), ())
        path = selected + tuple(sorted(row_set.difference(selected)))
        for h in range(1, size + 1):
            paths.add(path[:h])
        if selected:
            least_verified += residual
        else:
            least_verified += size
        covered = sum(weights[i] for i in feasible)
        total = sum(weights)
        if multiplier * budget * covered >= total:
            continue
        updates += 1
        total_updates += 1
        # The positive part of the new law minus the old one is on feasible slots.
        # Conditional on a replacement it is proportional to their old weights.
        changed = []
        for j, old in enumerate(slots):
            if old not in feasible and rng.randrange(total + (multiplier - 1) * covered) >= total:
                slots[j] = rng.choices(sorted(feasible), weights=[weights[i] for i in sorted(feasible)])[0]
                changed.append(j)
        keys = [entries[slots[j]] for j in changed]
        for j, layout in zip(changed, bundled_layouts(keys)):
            layouts[j] = layout
        if changed:
            installation_bound += size + residual * len(changed) ** 2
        for i in feasible:
            weights[i] *= multiplier
        assert budget <= 2 * len(cores)
    assert len(paths) <= installation_bound + least_verified
    return total_updates


def coupling_test(multiplier):
    cases = 0
    for weights in product(range(1, 4), repeat=4):
        total = sum(weights)
        for mask in range(1, 15):
            feasible = [i for i in range(4) if mask >> i & 1]
            covered = sum(weights[i] for i in feasible)
            new_total = total + (multiplier - 1) * covered
            old = [Fraction(v, total) for v in weights]
            new = [Fraction(w * (multiplier if i in feasible else 1), new_total)
                   for i, w in enumerate(weights)]
            result = [Fraction(0)] * 4
            redraw = Fraction(0)
            for i in range(4):
                keep = Fraction(total, new_total) if i not in feasible else 1
                result[i] += old[i] * keep
                for j in feasible:
                    result[j] += old[i] * (1 - keep) * Fraction(weights[j], covered)
                redraw += old[i] * (1 - keep)
            assert result == new
            assert redraw == sum(abs(a - b) for a, b in zip(old, new)) / 2
            assert redraw <= (multiplier - 1) * Fraction(covered, total)
            cases += 1
    return cases


def stopping_test():
    checks = 0
    for data in ('0012', '000112', '0011223', '0111233', '00112234'):
        for target in range(2, len(set(data)) + 1):
            distributions = defaultdict(Counter)
            for order in set(permutations(data)):
                seen = set()
                for i, row in enumerate(order):
                    seen.add(row)
                    if len(seen) == target:
                        key = tuple(sorted(order[:i])), row, order[i + 1:]
                        distributions[key][order[:i]] += 1
                        break
            for (prefix, last, _), outcomes in distributions.items():
                assert last not in prefix
                assert set(outcomes) == set(permutations(prefix))
                assert len(set(outcomes.values())) == 1
                checks += 1
    return checks


def bundle_test():
    checks = 0
    for size in range(3, 8):
        for residual in range(1, min(3, size - 1) + 1):
            keys = list(combinations(range(size), size - residual))
            for count in range(1, 4):
                for group in combinations_with_replacement(keys, count):
                    paths = {layout[:depth] for layout in bundled_layouts(group)
                             for depth in range(1, size - residual + 1)}
                    assert len(paths) <= size + residual * count ** 2
                    assert all(set(layout) == set(key)
                               for layout, key in zip(bundled_layouts(group), group))
                    checks += 1
    return checks


def main():
    rng = Random(2712)
    histories = updates = 0
    for size, scale, residual in ((4, 1, 2), (5, 1, 4), (6, 2, 4), (8, 2, 4)):
        for trial in range(130):
            universe = list(range(size + 8))
            cores = [set(rng.sample(universe, size - scale)) for _ in range(4)]
            rows = set()
            for core in cores:
                for _ in range(5):
                    extension = rng.sample(sorted(set(universe) - core), scale)
                    rows.add(tuple(sorted(core.union(extension))))
            seq = sorted(rows)
            rng.shuffle(seq)
            updates += phased_history(seq, cores, scale, residual, rng, (2, 4, 8, 16)[trial % 4])
            histories += 1
    print(f'{histories} growing-net histories, {updates} literal weight updates, '
          f'{sum(coupling_test(h) for h in (2, 4, 8, 16))} exact coupling laws, '
          f'{bundle_test()} exact common-intersection layouts, '
          f'{stopping_test()} conditional stopping-time classes')


if __name__ == '__main__':
    main()
