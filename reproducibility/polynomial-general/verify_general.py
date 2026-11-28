"""Finite checks for macro-cell promotion, lookback, and the short-radius obstruction."""

from itertools import combinations, permutations
from math import ceil, comb, log2
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "girth-prediction"))
from distance_witness import WitnessGraph


def is_new_light(prefix, item, limit):
    cell = item // 2
    same = {x for x in prefix if x // 2 == cell}
    return len(same) < limit and item not in same


def miss(prefix, item):
    return sum(prefix) % 3 != item % 3


def check_exchangeability():
    cases = 0
    for stream in ((0, 1, 2, 3, 4, 5), (0, 0, 1, 2, 2, 3), (0, 1, 1, 1, 2, 3)):
        orders = sorted(set(permutations(stream)))
        for limit in (1, 2, 3):
            for window in (1, 2, 3):
                for start in (window, 2*window, 4*window):
                    if start >= len(stream):
                        continue
                    stops = range(start//2, start)
                    tests = range(start, min(2*start, len(stream)))
                    test_sum = online_sum = paid_sum = 0
                    for seq in orders:
                        for cut in stops:
                            history = seq[:cut]
                            online_sum += is_new_light(history, seq[cut], limit) and miss(history, seq[cut])
                            for pos in tests:
                                item = seq[pos]
                                virtual = is_new_light(history, item, limit) and miss(history, item)
                                test_sum += virtual
                                window_end = min(len(seq), (pos//window+1)*window)
                                final_cell_types = {v for v in seq[:window_end] if v//2 == item//2}
                                paid = item not in seq[:pos] and len(final_cell_types) < limit and miss(history, item)
                                assert not paid or virtual
                                paid_sum += paid
                    assert test_sum == len(tests)*online_sum
                    assert paid_sum <= 2*len(stops)*online_sum
                    cases += 1
    return cases


def hierarchy(items):
    if len(items) == 1:
        return items[0], [(items[0], ())]
    middle = len(items)//2
    a, left = hierarchy(items[:middle])
    b, right = hierarchy(items[middle:])
    common = a & b
    paths = [(row, tuple(sorted(a-common))+tail) for row, tail in left]
    paths.extend((row, tuple(sorted(b-common))+tail) for row, tail in right)
    return common, paths


def check_window_layouts():
    base = frozenset(range(6))
    rows = [base-{i} | {6+i} for i in range(6)]
    checked = 0
    for order in permutations(rows):
        for width in (1, 2, 3, 6):
            total = 0
            for start in range(0, len(order), width):
                group = order[start:start+width]
                common, paths = hierarchy(group)
                prefixes = set()
                for row, tail in paths:
                    layout = tuple(sorted(common))+tail
                    assert set(layout) == row and len(layout) == len(row)
                    prefixes.update(layout[:i] for i in range(1, len(layout)+1))
                variation = sum(len(a ^ b) for a,b in zip(group, group[1:]))
                assert len(prefixes) <= len(base)+(len(group)-1).bit_length()*variation
                total += len(prefixes)
            assert total <= len(base)*ceil(len(order)/width) + 4*len(order)*(width-1).bit_length()
            checked += 1
    return checked


def blow_up_edge_check():
    # A concrete C_13 has girth > 4r+3 at r=2. Check different reveal orders.
    size, radius, h, group_size = 13, 2, 8, 13
    universe = frozenset(range(size*group_size))
    packets = [frozenset(range(i*group_size, (i+1)*group_size)) for i in range(size)]
    edges = [(i, (i+1)%size) for i in range(size)]
    checks = 0
    for shift in range(size):
        for step in (1, 2, 3, 5, 7):
            predictor = WitnessGraph(universe, radius, h, 4)
            for index in range(size):
                a, b = edges[(shift+index*step)%size]
                row = universe - packets[a] - packets[b]
                assert all(len(template-row) >= group_size for template in predictor.templates())
                assert predictor.observe(row)
                checks += 1
    return checks


def affine_priority_checks():
    # The priority arguments use ordered uniform keys and pairwise independence only.
    # A prime field gives a second finite implementation independent of the paper's binary field.
    checked = 0
    for prime in (11, 19, 31):
        for outer in (3, 5, 7):
            for inner in range(1, outer+1):
                first_inner = 0
                unique_small_inner = 0
                short = max(1, prime//(2*outer))
                for a in range(prime):
                    for b in range(prime):
                        keys = [(a*x+b) % prime for x in range(outer)]
                        rank = min(range(outer), key=lambda x: (keys[x], x))
                        first_inner += rank < inner
                        small = [x for x, key in enumerate(keys) if key < short]
                        unique_small_inner += len(small) == 1 and small[0] < inner
                # The one-small-key lower bound, including its finite-grid correction.
                assert unique_small_inner >= inner*short*(prime-(outer-1)*short)
                assert first_inner >= unique_small_inner
                checked += 1
    return checked


def check_capped_tree_price():
    checked = 0
    for limit in range(2, 50):
        best = [0, 0]
        for leaves in range(2, 130):
            bill = min(leaves, limit)-1
            best.append(bill + min(best[a]+best[leaves-a] for a in range(1, leaves)))
            assert 3*best[leaves] >= leaves*log2(min(leaves, limit))
            checked += 1
    return checked


def check_packet_menus():
    # Allow historical private labels in the template as in the counting argument.
    checked = 0
    groups, width, tolerance, depth_loss, chosen = 5, 3, 1, 4, 2
    k = groups*width
    packets = [{v for v in range(g*width, (g+1)*width)} for g in range(groups)]
    tests = [set(range(k)).difference(*sub) for sub in combinations(packets, chosen)]
    for private in range(tolerance+1):
        for excluded in combinations(range(k), depth_loss+private):
            retained = set(range(k)).difference(excluded)
            accepted = sum(len(retained-row)+private <= tolerance for row in tests)
            eligible = sum(len(packet.intersection(excluded)) >= width-tolerance for packet in packets)
            assert accepted <= comb(eligible, chosen)
            assert eligible*(width-tolerance) <= depth_loss+tolerance
            checked += 1
    return checked


if __name__ == "__main__":
    print("Exact promotion/lookback cases:", check_exchangeability())
    print("Verified balanced window layouts:", check_window_layouts())
    print("Short-radius witness insertions:", blow_up_edge_check())
    print("Exact pairwise-priority bounds:", affine_priority_checks())
    print("Optimal capped binary-tree prices:", check_capped_tree_price())
    print("Historical-intersection menu counts:", check_packet_menus())
