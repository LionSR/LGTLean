"""Exact-arithmetic checks for the SU(N) magnetic string bounds.

Run from the repository root with python3 scripts/numerics/check_magnetic_strings.py.
The packing tests enumerate all ladder supports. The channel tests use
Young diagrams and exact fractions independently of the Lean formulas.
The cell tests bracket the bottom eigenvalue of two small compressions only.
"""

from fractions import Fraction
from itertools import product
from math import comb


def check_packing(cols=4, transverse=False):
    """Check every occupied subset of a ladder, including disconnected sets.

    A support is a bit mask on edges. The neighbors include the face itself.
    Removing a face can destroy one packed face. Away from the exceptional
    links, filling the face increases the packing by at least one.
    """
    cuts = [3 << (2 * i) for i in range(cols)]
    faces = [cut | (3 << (2 * cols + i)) for i, cut in enumerate(cuts)]
    flat = ((1 << (cols + 1)) - 1) << (2 * cols)
    marks = [f & flat for f in faces] if transverse else faces
    neighbors = [sum(1 << j for j, g in enumerate(faces) if f & g)
                 for f in faces]
    families = [(0, 0, 0)]
    for f in marks:
        n = sum(1 << j for j, g in enumerate(faces) if f & g)
        families += [(s | f, h | n, k + 1) for s, h, k in families if not h & n]
    count = 1 << (3 * cols + 1)
    packing = [max(k for s, _, k in families if not s & ~j) for j in range(count)]
    for j in range(count):
        forced = sum(j & cut for cut in cuts if (j & cut).bit_count() == 1)
        bad = (j & flat) if transverse else (j & ~forced)
        if transverse:
            if all(j & cut for cut in cuts):
                assert cols + bad.bit_count() <= j.bit_count()
        else:
            assert j.bit_count() <= cols + bad.bit_count()
        near = 0
        for i, face in enumerate(faces):
            if not marks[i] & ~j:
                assert not marks[i] & ~bad
            if face & bad:
                near |= neighbors[i]
        assert near.bit_count() <= 4 * 2**2 * bad.bit_count()
        for i, face in enumerate(faces):
            assert packing[j & ~face] >= packing[j] - 1
            if not near & (1 << i):
                assert packing[j & ~face] >= packing[j]
                # In the transverse case every occupied longitudinal edge
                # can disappear, even though the marked part is filled.
                assert packing[(j & ~face) | marks[i]] >= packing[j] + 1
    assert max(packing) >= 2
    return count


def casimir(n, rows):
    """Row formula, independent of the shifted denominators in the proof."""
    boxes = sum(rows)
    content = sum(r * (r - 2 * i + 1) for i, r in enumerate(rows, 1))
    return Fraction(n * (n * boxes + content) - boxes**2, 2 * n)


def check_channels(n, a):
    """Reconstruct the four branches directly from their Young diagrams."""
    c = casimir(n, [1] * a)
    d = 4 * casimir(n, [1])
    channels = []
    s = t = sum_reciprocals = 0
    for b in (a, n - a):
        rows = ([1] * (b + 1), [2] + [1] * (b - 1))
        dims = (comb(n, b + 1), b * comb(n + 1, b + 1))
        assert sum(dims) == n * comb(n, a)
        gaps = [3 * d / 4 + casimir(n, r) - c for r in rows]
        assert min(gaps) >= d / 2
        assert sum(m * g for m, g in zip(dims, gaps)) == sum(dims) * d
        for m, g in zip(dims, gaps):
            channels.append((g, Fraction(m, sum(dims))))
            s += Fraction(m, sum(dims)) / g
            t += Fraction(m, sum(dims)) / g**2
        sum_reciprocals += 1 / ((d - Fraction((n + 1) * b, n)) *
                                (d + Fraction(n - b, n)))
    assert s <= 4 / d and t <= 8 / d**2
    e4 = 8 * n**4 * (2 / d - s) / c
    assert e4 == -16 * n**3 / d * sum_reciprocals
    assert e4 <= -4
    assert 4 * c / (n * d**3) <= s - 2 / d <= 8 * c / (n * d**3)
    assert -e4 / d**2 <= Fraction(2, (n - 1)**2)
    return e4, channels


def cell_interval(n, channels, t, second):
    """Exact bracket for the energy lowering on a small Galerkin space.

    The basis is the constant, the four projected modes of W, and optionally
    the scalar h = W^2 - 2. Its Fourier expansion is Sym^2 + wedge^2, their
    conjugates, and twice the adjoint. At rank four wedge^2 is self-dual.
    At rank five the determinant contributes to the fifth moment of W.
    Eliminating h and the modes reduces the matrix to a secular equation.
    """
    if second:
        mult = 4 if n == 4 else 2
        norm2 = 2 + mult + 4
        energy = 4 * (2 * casimir(n, [2]) + mult * casimir(n, [1, 1]) + 4 * n)
        energy = (energy - t * (2 if n == 5 else 0)) / norm2

    def secular(s):
        response = sum(weight / (gap + s) for gap, weight in channels)
        if second:
            denom = 1 - t**2 * norm2 * response / (4 * (energy + s))
            assert denom > 0
            response /= denom
        return s - t**2 * response

    # The right side of s = t^2 response(s) is positive and decreasing.
    lo, hi = Fraction(0), Fraction(1)
    assert secular(lo) < 0 < secular(hi)
    for _ in range(90):
        mid = (lo + hi) / 2
        if secular(mid) <= 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


def check_cells(n, channels, values):
    d = 4 * casimir(n, [1])
    for t, second in product((Fraction(1, 20), Fraction(-1, 20)), (False, True)):
        vac_lo, vac_hi = cell_interval(n, [(d, Fraction(2))], t, second)
        previous = Fraction(1)
        for a in range(1, n // 2 + 1):
            lo, hi = cell_interval(n, channels[a], t, second)
            c = casimir(n, [1] * a)
            ell_lo, ell_hi = (lo - vac_hi) / c, (hi - vac_lo) / c
            assert 0 < ell_lo <= ell_hi < previous
            previous = ell_lo
            assert 8 * n**4 * ell_lo + t**2 * values[a] >= -50 * t**4 / (n - 1)**2
            assert 8 * n**4 * ell_hi + t**2 * values[a] <= 302 * t**4 / (n - 1)**2



def check_ordering(n):
    pairs = {q: check_channels(n, q) for q in range(1, n)}
    values = {q: p[0] for q, p in pairs.items()}
    if n <= 12 or n == 32:
        check_cells(n, {q: p[1] for q, p in pairs.items()}, values)
    assert values[1] == Fraction(-16 * n**6 * (3 * n**2 - 5),
                                 (n**2 - 1)**2 * (2 * n**2 - 1) * (4 * n**2 - 9))
    # DPRV (3.14), the exact fraction before expansion.
    p = (12 * n**6 + 14 * n**5 - 46 * n**4 - 47 * n**3 +
         61 * n**2 + 34 * n - 24)
    r = Fraction(4 * n**3 * (n - 3) * p,
                 (n - 2) * (4 * n**2 - 9) * (n**2 - 1)**2 *
                 (2 * n**2 - 1) * (2 * n**2 + n - 4))
    assert values[2] - values[1] == r
    for q, value in values.items():
        assert value == values[n - q]
        for k in range(q + 1, n // 2 + 1):
            lower = Fraction((k - q) * (n - k - q), (n - 1)**2)
            assert values[k] - value >= lower > 0


def main():
    for n in range(4, 33):
        check_ordering(n)
    supports = check_packing()
    assert check_packing(transverse=True) == supports
    print(f"Passed {supports} ladder supports with both markings, "
          "all exterior channels and charge comparisons for N=4..32, "
          "and two cell compressions at both signs for N=4..12 and 32.")


if __name__ == "__main__":
    main()
