#!/usr/bin/env python3
"""Independent integer checks for LGTLean.DualWeights.Cubical.

Run python3 scripts/numerics/check_cubical_weights.py with Python 3.10 or later.
No Lean output, third-party packages, color enumeration, or sampling is used.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, log2, prod


def masks(s):
    """All submasks, including zero."""
    full = s
    while True:
        yield s
        if not s:
            return
        s = (s - 1) & full


def components(edges):
    """Partition the vertices incident to a list of edges."""
    parents = {v: v for edge in edges for v in edge}

    def root(v):
        while parents[v] != v:
            v = parents[v]
        return v

    for u, v in edges:
        parents[root(u)] = root(v)
    return {v: root(v) for v in parents}


def matchings(x):
    """At one site use signed axes +1,+2,+3,-1,-2,-3 as half-links.
    Corners are unordered perpendicular pairs. Sector bits use cube offsets.
    """
    fixed, double = [], {}
    for a in (1, 2, 3, -1, -2, -3):
        u, v = (i for i in (1, 2, 3) if i != abs(a))
        axes = [u, v, -u, -v]
        sectors = []
        for b, c in zip(axes, axes[1:] + axes[:1]):
            offset = sum(1 << (-i - 1) for i in (a, b, c) if i < 0)
            sectors.append((x >> offset) & 1)
        corners = [frozenset((a, b)) for i, b in enumerate(axes)
                   if sectors[i] != sectors[i - 1]]
        if len(corners) == 2:
            fixed.append(tuple(corners))
        elif corners:
            i, j, k, l = corners
            pairings = (((i, j), (k, l)), ((i, l), (j, k)))
            double[a] = pairings if sectors[0] else pairings[::-1]
    return fixed, double


@cache
def star(x):
    """Return incidence, ordered double arms and local polynomials in N.

    For subset b of marked arms, the tensor uses N B - A there and A elsewhere.
    Switch A to B on t inside b, count loops, then add the signed monomial.
    """
    fixed, double = matchings(x)
    degree = len(fixed) + 2 * len(double)
    powers = {}
    for t in masks((1 << len(double)) - 1):
        edges = fixed + [edge for i, pair in enumerate(double.values())
                         for edge in pair[(t >> i) & 1]]
        labels = components(edges)
        assert len(labels) == degree
        powers[t] = t.bit_count() + len(set(labels.values()))
    polys = {}
    for b in powers:
        p = Counter()
        for t in masks(b):
            p[powers[t]] += (-1) ** (b.bit_count() - t.bit_count())
        polys[b] = {k: z for k, z in p.items() if z}
    return degree, tuple(double), powers[0], polys


def shifted(p):
    """Coefficients after N = 2 + y, in increasing powers of y."""
    return [sum(z * comb(k, i) * 2 ** (k - i) for k, z in p.items() if k >= i)
            for i in range(max(p, default=0) + 1)]


def times_d(p, n):
    """Multiply by (N² - 1)^n."""
    q = Counter()
    for k, z in p.items():
        for i in range(n + 1):
            q[k + 2 * i] += z * comb(n, i) * (-1) ** (n - i)
    return q


def check_stars():
    channels = 0
    for x in range(256):
        a, arms, loops, polys = star(x)
        assert a <= 12 and 2 * loops + x.bit_count() >= a
        assert 3 * (loops + star(255 - x)[2]) >= a
        bound = times_d({(2 * a) // 3: 2 ** max(0, a // 3 - 2)}, len(arms))
        for b, p in polys.items():
            channels += 1
            assert min(shifted(p)) >= 0
            square = Counter()
            for (i, z), (j, w) in product(p.items(), repeat=2):
                square[i + j] += z * w
            bound.subtract(times_d(square, len(arms) - b.bit_count()))
        assert min(shifted(bound)) >= 0
        assert 3 * max(0, a // 3 - 2) <= len(arms)
    print(f"Verified 256 stars, {channels} channel entries and all norm bounds.")


def contract(tensors):
    """Eliminate all common edges of two neighboring tensors per step.

    Each key is the set of marked links. Nonzero entries are positive integers.
    """
    result = 1
    while tensors:
        for i, (legs, values) in enumerate(tensors):
            if not legs:
                result *= values[frozenset()]
                del tensors[i]
                break
        else:
            _, _, i, j = min(
                (len(a ^ b), len(v) * len(w), i, j)
                for (i, (a, v)), (j, (b, w)) in combinations(enumerate(tensors), 2)
                if a & b)
            b, w = tensors.pop(j)
            a, v = tensors.pop(i)
            groups = defaultdict(list)
            for s, z in v.items():
                groups[s & b].append((s - b, z))
            values = defaultdict(int)
            for t, y in w.items():
                for r, z in groups[t & a]:
                    values[r | (t - a)] += z * y
            tensors.append((a ^ b, values))
    return result


def weight(n, length, chosen):
    """Exact unnormalized Haar weight of the boundary on the periodic lattice."""
    d = n * n - 1
    tensors = []
    counts = Counter()
    corners = 0
    for v in product(range(length), repeat=3):
        def back(mask):
            return tuple((c - ((mask >> i) & 1)) % length for i, c in enumerate(v))

        x = sum(1 << i for i in range(8) if back(i) in chosen)
        a, arms, _, polys = star(x)
        corners += a
        links = [(v if k > 0 else back(1 << (-k - 1)), abs(k)) for k in arms]
        counts.update(links)
        values = {}
        for b, p in polys.items():
            if p:
                marked = frozenset(e for i, e in enumerate(links) if (b >> i) & 1)
                unmarked = sum(k > 0 and not ((b >> i) & 1) for i, k in enumerate(arms))
                values[marked] = d ** unmarked * sum(z * n ** i for i, z in p.items())
        tensors.append((frozenset(links), values))
    assert all(c == 2 for c in counts.values()) and corners % 4 == 0
    area = corners // 4
    w = Fraction(contract(tensors), n ** (2 * area) * d ** len(counts))
    assert 1 <= n ** (4 * area) * w ** 3
    assert 1 <= n ** (4 * len(chosen)) * w
    assert n ** (2 * area) * w ** 3 <= 2 ** len(counts) <= 2 ** area
    return w


def single_contact(chosen):
    """Find the two loop counts at each end of a unique four-face link.

    Labels use A around the occupied sectors, B around the empty ones.
    Ordinary links just join the two corners that they see. Work on period 3.
    """
    ends = defaultdict(list)
    ordinary = corners = loops = 0
    for v in product(range(3), repeat=3):
        def back(mask):
            return tuple((c - ((mask >> i) & 1)) % 3 for i, c in enumerate(v))

        x = sum(1 << i for i in range(8) if back(i) in chosen)
        fixed, double = matchings(x)
        ordinary += len(fixed)
        corners += len(fixed) + 2 * len(double)
        if len(double) > 1:
            return None
        if double:
            (arm, pairs), = double.items()
            position = v if arm > 0 else back(1 << (-arm - 1))
            ends[position, abs(arm)].append(tuple(
                len(set(components(fixed + list(pair)).values())) for pair in pairs))
        else:
            loops += len(set(components(fixed).values()))
    if len(ends) != 1:
        return None
    assert ordinary % 2 == 0 and corners % 4 == 0
    (edge, (a, b)), = ends.items()
    return edge, corners // 4, ordinary // 2, loops, a, b


def check_pinch():
    """Search the 256 subsets of a 2x2x2 box and evaluate the two blocks.

    A mismatch of preferred pairings makes the antisymmetric term negative.
    This uses the symmetric/antisymmetric projections directly, independent
    of both the gluing certificate and the positive basis in weight().
    """
    sites = list(product(range(2), repeat=3))
    mismatches = []
    for mask in range(256):
        cubes = {v for i, v in enumerate(sites) if (mask >> i) & 1}
        data = single_contact(cubes)
        if data:
            edge, area, ordinary, loops, a, b = data
            if (a[0] - a[1]) * (b[0] - b[1]) < 0:
                mismatches.append((area, cubes))
    pinch = {(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 1), (1, 1, 0)}
    assert (22, pinch) in mismatches
    edge, area, ordinary, loops, a, b = single_contact(pinch)
    assert (edge, area, ordinary) == (((1, 1, 1), 1), 22, 42)
    print(f"One-contact mismatches in 256 box shapes: {len(mismatches)}.")
    print(f"Five cubes: {area} faces, {ordinary} ordinary links, endpoint loops {a}, {b}.")
    for n in (2, 3, 5, 7, 19, 101):
        def block(sign):
            dim = n * (n + sign) // 2
            value = prod(n ** x + sign * n ** y for x, y in (a, b))
            return Fraction(value * n ** loops, 4 * dim * n ** ordinary)

        minus, plus = block(-1), block(1)
        assert minus == Fraction(-comb(n, 2), n ** 21)
        assert plus == Fraction(comb(n + 1, 2), n ** 21)
        assert minus + plus == weight(n, 3, pinch) == Fraction(1, n ** 20)
        assert abs(minus) + abs(plus) == n * (minus + plus)
    print("Both blocks and the cancellation factor verified at N = 2, 3, 5, 7, 19, 101.")


def examples():
    touching = [(0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1)]
    shell = {v for v in product(range(3), repeat=3) if sum(abs(i - 1) for i in v) == 1}
    hexagons = {v for v in product(range(4), repeat=3) if sum(i % 2 for i in v) <= 1}
    for n in (2, 3, 5):
        for k in range(1, 5):
            assert weight(n, 3, set(touching[:k])) == Fraction(1, n ** (4 * k))
        correction = weight(n, 4, shell) * n ** 24 - 1
        assert correction == Fraction(1, (n * n - 1) ** 4)
        assert weight(n, 4, hexagons) == Fraction(1, n ** 128)
        print(f"SU({n}) touching cubes and hexagons verified, shell correction {correction}.")
    checker = {v for v in product(range(4), repeat=3) if sum(v) % 2 == 0}
    w = weight(2, 5, checker)
    assert w * 2 ** 128 == Fraction(1222251752, 3 ** 19)
    print(f"Box checkerboard (32 cubes) W = {w}, log2 W = {log2(w):.12f}.")


if __name__ == "__main__":
    check_stars()
    check_pinch()
    examples()
