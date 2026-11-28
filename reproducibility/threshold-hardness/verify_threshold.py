"""Finite checks of the six short constraints and their threshold dynamics."""

from collections import Counter
from itertools import combinations
from math import comb, log2
from random import Random


def bitset(values):
    return sum(1 << v for v in values)


def area_checks():
    checked = 0
    for r in (4, 6, 8):
        for ell in range(2, min(4, r) + 1):
            pool = list(range(r-ell))
            parts = [bitset(pool[i::4]) for i in range(4)]
            gates = [a | b for a, b in combinations(parts, 2)]
            totals = Counter()
            for slots in combinations(range(2*r), r):
                deletion = bitset(slots)
                complete = sum((deletion & p) == p for p in parts)
                satisfied = sum((deletion & g) == g for g in gates)
                assert satisfied == comb(complete, 2)
                totals[complete] += 1
                checked += 1
            assert totals[4] == comb(r+ell, ell)
            assert sum(totals.values()) == comb(2*r, r)
    return checked


def compare_updates():
    # Direct integer weights and a separate compressed state indexed by coverage patterns.
    rng = Random(260913692)
    r, ell, h = 7, 3, 4
    pool = list(range(r-ell))
    parts = [bitset(pool[i::4]) for i in range(4)]
    gates = [a | b for a, b in combinations(parts, 2)]
    vertices = list(range(r-ell, r-ell+4))
    graph_edges = [(vertices[0], vertices[1]), (vertices[0], vertices[2]),
                   (vertices[1], vertices[2]), (vertices[2], vertices[3])]
    conditions = gates + [parts[0] | bitset(e) for e in graph_edges]
    candidates = [bitset(c) for c in combinations(range(2*r), r)]
    patterns = [tuple(i for i,f in enumerate(conditions) if d & f == f) for d in candidates]
    counts = Counter(patterns)
    decisions = skipped = 0
    for _ in range(20):
        real = [1] * len(candidates)
        compressed = dict(counts)
        stream = list(range(len(conditions))) * 3
        rng.shuffle(stream)
        for i in stream:
            cover = sum(w for w, p in zip(real, patterns) if i in p)
            total = sum(real)
            assert total == sum(compressed.values())
            assert cover == sum(weight for p, weight in compressed.items() if i in p)
            if h*cover < total:
                real = [w*h if i in p else w for w,p in zip(real, patterns)]
                compressed = {p: w*h if i in p else w for p,w in compressed.items()}
            else:
                skipped += 1
            decisions += 1
    return decisions, skipped


def exponent_checks():
    # Check the complete-class yes/no separation using exact integer logarithm bounds.
    cases = 0
    for v in range(4, 81):
        q = 1 << (v+1).bit_length()
        r, length = q**20, q**8
        log_h = (3*(r.bit_length()-2))//16
        for ell in range(3, v+1):
            c = comb(ell, 2)
            # Bounds are measured relative to log_h M; neglecting the floor costs < 1.
            delta = length // (32*(c+1)) + 1
            yes_margin = length//4 - c*delta - 4
            no_margin = length//4 - (c-1)*delta - ell*((2*r).bit_length()+log_h-1)//log_h
            assert min(yes_margin, no_margin) >= length//8
            assert 2*length*comb(v, 2)*max(1,log_h) < r//8
            cases += 1
    for intact, exponent_cap in ((2, 1.4), (3, .92)):
        free = 1-intact/4
        entropy_bits = (1+free)*log2(1+free)-free*log2(free)
        assert entropy_bits < exponent_cap
        assert exponent_cap + 2*comb(intact, 2)/6 < 1.95
    return cases


def exact_gate_run(graph_edges, *, distinct):
    """Aggregate actual bucket candidates by which disjoint regions they fully contain."""
    r, ell, length = 8192, 3, 160
    h = 1 << ((3*(r.bit_length()-2))//16)
    public_pool = r-ell-int(distinct)
    parts = [public_pool//4 + int(i < public_pool%4) for i in range(4)]
    gate_size = r//8
    sizes = [gate_size, parts[0]-gate_size, *parts[1:], 1, 1, 1, 1]
    if distinct:
        sizes.append(1)
    compulsory = (1 << (len(sizes)-1)) if distinct else 0
    areas = [3, 1 << 2, 1 << 3, 1 << 4]
    conditions = [a | b | compulsory for a,b in combinations(areas, 2)]
    conditions.extend(1 | (1 << (5+a)) | (1 << (5+b)) | compulsory for a,b in graph_edges)
    lengths = [0]*(1 << len(sizes))
    for mask in range(1, len(lengths)):
        bit = mask & -mask
        lengths[mask] = lengths[mask-bit]+sizes[bit.bit_length()-1]
    completions = {count: comb(2*r-count, r-count) if count <= r else 0 for count in set(lengths)}
    counts = [completions[count] for count in lengths]
    for rank in range(len(sizes)):
        flag = 1 << rank
        for mask in range(len(counts)):
            if not mask & flag:
                counts[mask] -= counts[mask | flag]
    assert min(counts) >= 0 and sum(counts) == comb(2*r, r)
    by_answers = Counter()
    for mask, count in enumerate(counts):
        if count:
            signature = tuple(i for i,f in enumerate(conditions) if mask & f == f)
            by_answers[signature] += count
    signatures = list(by_answers)
    weights = [by_answers[sig] for sig in signatures]
    total = sum(weights)
    covered = [[i for i,sig in enumerate(signatures) if j in sig] for j in range(len(conditions))]
    nu = (total.bit_length()-1)//(h.bit_length()-1) - (2*comb(ell, 2)-1)*length//4
    # This feasible reveal order satisfies the rank and six-gate balance hypotheses.
    # All neutral rows after the initial representative have zero weight update.
    prefix = [6+i for _ in range(length//2) for i in range(len(graph_edges))]
    prefix.extend(i%6 for i in range(nu))
    final = []
    for pos, kind in enumerate(prefix):
        mass = sum(weights[i] for i in covered[kind])
        low = h*mass < total
        if pos >= len(prefix)-2:
            final.append((low, 4*h*mass >= total, 40*h*mass < total))
        if low:
            total += (h-1)*mass
            for i in covered[kind]:
                weights[i] *= h
    return final


if __name__ == "__main__":
    print("Delete-set and six-gate incidences:", area_checks())
    print("Independent update decisions and skips:", compare_updates())
    print("Finite parameter gaps:", exponent_checks())
    triangle = [(0, 1), (1, 2), (0, 2), (2, 3)]
    square = [(0, 1), (1, 2), (2, 3), (0, 3)]
    for distinct in (False, True):
        yes = exact_gate_run(triangle, distinct=distinct)
        no = exact_gate_run(square, distinct=distinct)
        assert any(not low for low, _, _ in yes) and yes[-1][1]
        assert all(low and tiny for low, _, tiny in no)
        print(f"Exact clique and non-clique stopping decisions (distinct={distinct}):",
              [entry[0] for entry in yes], [entry[0] for entry in no])
