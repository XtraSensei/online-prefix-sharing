"""Cross-check hierarchy entropy, offline tour layouts and numerical witnesses."""

from argparse import ArgumentParser
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial, prod


@cache
def trees(mask):
    if mask.bit_count() == 1:
        return (mask.bit_length() - 1,)
    first = mask & -mask
    out = []
    part = (mask - 1) & mask
    while part:
        if part & first:
            out.extend((a, b) for a in trees(part) for b in trees(mask ^ part))
        part = (part - 1) & mask
    return tuple(out)


def levels(tree, rows, k):
    """Bottom up: sets of common labels and the residual of every edge."""
    def visit(node):
        if isinstance(node, int):
            return rows[node], [], 0
        ca, ea, ra = visit(node[0])
        cb, eb, rb = visit(node[1])
        common = ca & cb
        r = k - common.bit_count()
        return common, ea + eb + [(r, ra), (r, rb)], r
    _, edges, root = visit(tree)
    edges.append((k, root))
    return edges


def emit_layouts(tree, rows):
    common = {}

    def collect(node):
        if isinstance(node, int):
            result = rows[node]
        else:
            result = collect(node[0]) & collect(node[1])
        common[node] = result
        return result

    def expand(node, mask, path):
        delta = common[node] & ~mask
        path = path + tuple(j for j in range(delta.bit_length()) if delta >> j & 1)
        if isinstance(node, int):
            return [path]
        return expand(node[0], common[node], path) + expand(node[1], common[node], path)

    collect(tree)
    return expand(tree, 0, ())


def nodes(paths):
    return len({r[:j] for r in paths for j in range(1, len(r) + 1)})


def tour_blocks(rows, block):
    size = len(rows)
    adj = [[] for _ in rows]
    visited = {0}
    mst = 0
    while len(visited) < size:
        d, a, b = min(((rows[i] & ~rows[j]).bit_count(), i, j)
                      for i in visited for j in range(size) if j not in visited)
        adj[a].append(b)
        adj[b].append(a)
        visited.add(b)
        mst += d
    sequence = []

    def walk(i, parent):
        sequence.append(i)
        for j in adj[i]:
            if j != parent:
                walk(j, i)
    walk(0, -1)

    def split(part):
        if len(part) == 1:
            return part[0]
        middle = len(part) // 2
        return split(part[:middle]), split(part[middle:])

    chunks = []
    for start in range(0, size, block):
        part = sequence[start:start + block]
        chunks.append(tuple(emit_layouts(split(part), rows)))
    assert sorted(sum(1 << v for v in p) for chunk in chunks for p in chunk) == sorted(rows)
    return mst, chunks


def tour_schedule(rows, k):
    mst, chunks = tour_blocks(rows, k)
    paths = [p for chunk in chunks for p in chunk]
    return mst, nodes(paths)


def check_trees(large):
    families = hierarchies = layouts = brute = 0
    tests = [(4, 2, range(1, 6)), (5, 3, range(1, 6)), (5, 4, range(1, 6))]
    if large:
        tests.append((6, 3, (5,)))
    for ground, k, sizes in tests:
        population = [sum(1 << j for j in row) for row in combinations(range(ground), k)]
        for size in sizes:
            for rows in combinations(population, size):
                best = None
                for tree in trees((1 << size) - 1):
                    edges = levels(tree, rows, k)
                    # Every internal vertex is a child exactly once (virtual root included).
                    total = k + sum(child for _, child in edges)
                    by_cut = [sum(child <= s < parent for parent, child in edges)
                              for s in range(k)]
                    assert sum(by_cut) == total and by_cut == sorted(by_cut, reverse=True)
                    # The natural logarithms disappear after exponentiation.
                    numerator = prod(parent**child for parent, child in edges if child)
                    denominator = prod(child**child for _, child in edges if child)
                    assert numerator <= (1 << total) * denominator
                    if best is None or total < best:
                        best, best_tree = total, tree
                    hierarchies += 1
                assert nodes(emit_layouts(best_tree, rows)) == best
                mst, actual = tour_schedule(rows, k)
                height = (min(size, k) - 1).bit_length()
                assert k + mst <= best <= actual <= k + (1 + 2 * height) * mst
                layouts += 1
                if k <= 3 and size <= (4 if k == 2 else 3):
                    choices = [list(permutations(j for j in range(ground) if r >> j & 1))
                               for r in rows]
                    assert min(map(nodes, product(*choices))) == best
                    brute += 1
                families += 1
    return families, hierarchies, layouts, brute


def check_tagged():
    # The same visible prefix can have several tags. Distinct anchor indices
    # still give disjoint length-j tuples for the comparator's j! orders.
    checks = 0
    for anchors in range(1, 6):
        for s in range(1, 5):
            for j in range(1, anchors + 1):
                target = [(a, (2 * a + 1) % (s + 1), (1 + a) % 3) for a in range(j)]
                def mass(tag):
                    anchor, d, _ = tag
                    return F(1, anchors * (s + 1) * (3 + anchor + d))
                unordered = sum(prod(mass(tag) for tag in order) for order in permutations(target))
                assert unordered == factorial(j) * prod(mass(tag) for tag in target)
                checks += 1
    return checks


def external_path(leaves):
    if not leaves:
        return 0
    height = (leaves - 1).bit_length()
    return leaves * (height + 1) - (1 << height)


def certified_witness(k, n, w, r, d, t, width):
    assert 1 <= d <= t < k and 2 <= r <= n
    assert r * d <= k + d and w <= width <= n
    full, tail = divmod(n, r)
    def offline(j):
        return k + d * (external_path(j) - (j - 1)) if j else 0
    optimum = full * offline(r) + offline(tail)
    hit = min(F(1), (r - 1) * F(comb(t, d), comb(k - (r - 2) * d, d)))
    total = F()
    for length, number in ((width, n // width), (n % width, 1)):
        if not length:
            continue
        expected_groups = length - F(comb(length, 2) * (r - 1), n - 1)
        usable = max(0, expected_groups - (w - 1) - length * hit)
        total += number * (t + 1) * usable
    return total / optimum


def log2_bounds(steps=32):
    # ln(2) = 2 * atanh(1/3), with a positive geometrically bounded tail.
    # Use a small denominator so this factor stays cheap at every k.
    series = sum(2 * F(1, (2*j + 1) * 3**(2*j + 1)) for j in range(steps))
    error = 2 * F(1, (2*steps + 1) * 3**(2*steps + 1)) * F(9, 8)
    return series, series + error


def floor_decimal(value, digits=5):
    scaled = value.numerator * 10**digits // value.denominator
    return f"{scaled // 10**digits}.{scaled % 10**digits:0{digits}d}"


def finite_examples():
    # Choices are integer heuristics. The probability and the printed lower
    # bound use exact combinations and a downward bound on the natural log.
    from math import isqrt
    lo, _ = log2_bounds()
    results = []
    for j in (16, 32, 64, 128, 256):
        k, w = 1 << j, 8
        n = k * w
        r = max(2, k // (j * isqrt(j)))
        d = max(2, int((r.bit_length() - 1) * lo))
        width = w * max(2, isqrt(j))
        # Try a finite rational grid for the residual fraction. Maximizing
        # multiple valid lower certificates is valid for the minimax problem.
        choices = [((num * k) // 100, num) for num in range(14, 44)]
        candidates = [(certified_witness(k, n, w, r, d, t, width), tag)
                      for t, tag in choices if d <= t]
        cr, tag = max(candidates)
        normalized = cr * (j * lo)**2 / k
        results.append((j, d, width, tag, floor_decimal(normalized)))
    return results


def main():
    parser = ArgumentParser()
    parser.add_argument("--extended", action="store_true")
    args = parser.parse_args()
    print("Families, hierarchies, tour layouts, brute-force optima:",
          check_trees(args.extended), flush=True)
    print("Tagged comparator multiplicities:", check_tagged(), flush=True)
    for row in finite_examples():
        print("Witness (log2 k, d, width, residual percent, normalized lower):", row, flush=True)


if __name__ == "__main__":
    main()
