#!/usr/bin/env python3
"""Exact band solver for the seventh Casimir of arXiv:2407.19181v2, Eq. (67).

    python seventh_casimir_band.py 1 1 1 1 1 1 --det 3
    python seventh_casimir_band.py 1 1 1 1 1 1 --state 0
    python seventh_casimir_band.py 4 4 4 4 4 4 --zero
    python seventh_casimir_band.py 999999 999999 999999 999999 999999 999999 --bits 20
    python seventh_casimir_band.py 4 4 4 4 4 4 --levels --check-states

The labels are p0 p1 p2 q0 q1 q2. All inputs except the displayed physical
levels use the integer spectral coordinate z = totalScale * eigenvalue.
Scalar determinants, rational states, --zero and --bits use only Python.
The polynomial, root isolation and simultaneous algebraic states use python-flint.

This is an executable transcription of IntegerGauge, IntegerRecurrence,
BorderFactors, AlternatingKernel, BinaryFidelity, SpectralState and SpectralDual in
LGTLean/Models/SU3Vertex.
The Lean proofs concern the formulas. This implementation is independent.
"""
from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from functools import cached_property, lru_cache
from itertools import permutations
from math import gcd, isqrt, prod

Triple = tuple[int, int, int]
CYCLIC = ((0, 1, 2), (1, 2, 0), (2, 0, 1))


def rise(x: Triple, j: int) -> Triple:
    return x[0] + j, x[1] + j, x[2] + j


def near(r, x, y):
    """Nearest coefficient of a single triangle descent (PassiveValues)."""
    return (prod(r) + r[1]*r[2]*(y[0]+1) + r[2]*r[0]*(y[1]+1) + r[0]*r[1]*(y[2]+1)
            + r[2]*y[0] + r[1]*(y[2]+1) + r[2]*(y[1]+1)
            - (x[0]-1)*(y[1]+1)*(y[2]+1) - x[1]*y[0]*(y[2]+1) - (x[2]+1)*y[0]*y[1])


def drift(r, x):
    return sum(r[i] * (r[j] - x[i] + 1) for i, j, _ in CYCLIC)


def stay(r, x, y, u):
    def minor(i, j, k):
        return (r[i]*r[j]*(x[k]*y[k] + x[k]*x[i] + y[j]*y[k])
                - x[k]*y[k]*(y[i]*(x[j]+1) + x[i]*(y[j]+1)) + r[j]*x[k]*y[k]
                + r[j]*y[j]*y[k]*(x[i]+1) + r[i]*x[i]*x[k]*(y[j]+1))

    return (sum(r[k]*minor(i, j, k) for i, j, k in CYCLIC)
            + prod(r)*(u+1)*(sum(x) + sum(y) + u + 2))


def entries(passive, r, x, y, t):
    """Center and two nearest coefficients before volume rescaling."""
    xp, yp = rise(x, 1), rise(y, 1)
    if passive:
        center = near(r, xp, y)*prod(xp) + near(r, yp, x)*prod(yp)
        return center, near(r, x, yp) - prod(xp), near(r, y, xp) - prod(yp)
    u = t + 1
    a, b = near(r, x, y), near(r, y, x)
    center = a*prod(x) + b*prod(y) + u*stay(r, x, y, u)
    return (center, a - prod(rise(x, -1)) + u*drift(r, x),
            b - prod(rise(y, -1)) + u*drift(r, y))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def det(rows):
    """Leibniz expansion of order at most four, valid over any commutative ring."""
    return sum((-1)**sum(j > k for i, j in enumerate(p) for k in p[i+1:])
               * prod(row[j] for row, j in zip(rows, p)) for p in permutations(range(len(rows))))


def sweep(bands, size, z, *, save=False, modulus=None):
    """Solve the first size-width equations. Return the boundary rows and optional table."""
    width = min(size, 4)
    window = deque(maxlen=2*width)
    table, residual = [], []
    for i in range(width):
        row = [int(i == j) for j in range(width)]
        window.append(row)
        if save:
            table.append(row)
    for i, band in enumerate(bands):
        start = min(size, i + width) - len(window)
        row = [z*a for a in window[i - start]]
        for j, b in band.items():
            if j == i + width:
                continue
            previous = window[j - start]
            for k in range(width):
                row[k] -= b*previous[k]
        if modulus is not None:
            row = [a % modulus for a in row]
        if i + width < size:
            if band[i + width] != 1:
                raise ArithmeticError("outer coefficient must be one")
            window.append(row)
            if save:
                table.append(row)
        else:
            residual.append(row)
    return residual, table


def clog(base, n):
    k, p = 0, 1
    while p < n:
        p *= base
        k += 1
    return k


@dataclass(frozen=True)
class Compressed:
    """Coefficients start at ket 'first'. Missing entries are zero.

    'sites' counts all scalar unknowns in local systems, with repeats.
    'largest' counts the largest such system, including the peak search.
    """
    first: int
    center: int
    values: tuple[int, ...]
    radius: int
    margin: int
    ceiling: int
    sites: int
    largest: int
    probes: int


@dataclass(frozen=True)
class Chain:
    """The ket order is increasing N_01, after exchanging species if needed."""
    x: Triple
    y: Triple
    t: int
    size: int

    @classmethod
    def from_labels(cls, p: Triple, q: Triple) -> Chain:
        if len(p) != 3 or len(q) != 3 or min(*p, *q) < 0:
            raise ValueError("six nonnegative integer labels required")
        if sum(p) < sum(q):
            p, q = q, p
        t, rem = divmod(sum(p) - sum(q), 3)
        if rem:
            raise ValueError("empty sector (triality)")
        # Set N_01 to zero, solve the row and column sums, then vary
        # all three forward counts together against the reverse counts.
        r = rise(p, -t)
        a = q[2] - r[0]
        b = q[0] - r[1] + a
        x, y = (a, b, 0), (r[2] - b, r[0], r[1] - a)
        size = min(x) + min(y) + 1
        if size < 1:
            raise ValueError("empty sector (no nonnegative off-diagonal table)")
        return cls(rise(x, -min(x)), rise(y, -min(y)), t, size)

    @property
    def probe(self):
        return 0 if sum(self.x) <= sum(self.y) else max(self.size - 2, 0)

    def rates(self, passive):
        u = self.t + 2*(self.size-2) + 2 + int(passive)
        return tuple(u + self.x[i] + self.x[j] + self.y[i] + self.y[j] for i, j, _ in
                     ((1, 2, 0), (2, 0, 1), (0, 1, 2)))

    @property
    def scale(self):
        return 1 if self.size == 1 else prod(self.rates(False))*prod(self.rates(True))

    def factor(self, passive, j):
        """One column of a five-diagonal integer factor, including its extra column."""
        n = self.size - 2
        r = self.rates(passive)
        if j == n+1:
            if n < 0:
                return {}
            column = {n: -near(r, rise(self.x, n+1), self.y)}
            if n > 0:
                column[n-1] = -1
            return column
        x, y = rise(self.x, j), rise(self.y, n-j)
        center, left, right = entries(passive, r, x, y, self.t)
        g = prod(rise(x, 1))
        down = g*prod(y)
        column = (-1, -left, center, -right*down,
                  -down*prod(rise(x, 2))*prod(rise(y, -1)))
        return {i: a for i, a in enumerate(column, j-2) if 0 <= i <= n}

    def bands(self, *, short=False, reflected=False):
        """Stream rows of A B, or of its reflected transpose. All caches have fixed size."""
        size = self.size - int(short)

        @lru_cache(maxsize=12)
        def column(j):
            return self.factor(False, j), self.factor(True, j)

        for i in range(size):
            if reflected:
                j = size - 1 - i
                row = {}
                for k, b in column(j)[1].items():
                    for l, a in column(k)[0].items():
                        v = size - 1 - l
                        row[v] = row.get(v, 0) + a*b
            else:
                row = {j: 0 for j in range(max(i-4, 0), min(i+5, size))}
                for k in range(max(i-2, 0), min(i+3, size)):
                    a = column(k)[0].get(i, 0)
                    if a:
                        for j in range(max(k-2, 0), min(k+3, size)):
                            row[j] += a*column(j)[1].get(k, 0)
            yield row

    @cached_property
    def _constants(self):
        """Seven integer invariants from SymmetricRow and RowConstants."""
        x, y, t = self.x, rise(self.y, self.size-2), self.t

        def second(u):
            return u[0]*u[1] + u[1]*u[2] + u[2]*u[0]

        a = sum(x)+sum(y)+t+3
        difference = second(x)-second(y)
        f = (a+1)*(a*(sum(y)+t+4)+difference+t+3)
        g = (a+1)*(a*(sum(x)+t+4)-difference+t+3)
        return sum(x), second(x), sum(self.y), second(self.y), f, g, (a+1)*(a+2*t+6)

    def zero_row(self, i):
        """Magnitudes (a,b,c,d) of the signed [a,b,-c,-d] annihilation row."""
        sx, px, sy, py, f, g, slope = self._constants
        j = self.size-2-i

        def x(k):
            return k*(k*(k+sx)+px)

        def y(k):
            return k*(k*(k+sy)+py)

        u, v, h = x(i), y(j), slope*i
        left, right = y(j+1), x(i+1)
        return (left*y(j+2) if i else 0, left*(g+h-v+2*u), right*(f-h-u+2*v),
                right*x(i+2) if j else 0)

    def _magnitudes(self, lo, hi):
        """Continuants for rows lo..hi, independent at the two new boundaries."""
        def step(front, a, b, c, d):
            p, q, r = front
            return b*p + a*q, c*p - a*r, d*p

        left = [(1, 0, 0)]
        rows = [self.zero_row(i) for i in range(lo, hi+1)]
        if rows:
            rows[0] = (0, *rows[0][1:])
            rows[-1] = (*rows[-1][:-1], 0)
        for row in rows:
            left.append(step(left[-1], *row))
        right = (1, 0, 0)
        z = [0]*(hi-lo+2)
        for i in range(hi+1, lo-1, -1):
            p, _, r = left.pop()
            z[i-lo] = p*right[0] - r*right[2]
            if i > lo:
                right = step(right, *rows.pop()[::-1])
        return z

    def zero(self, *, primitive=True):
        """Strictly alternating kernel in naive order, two division-free passes.

        Optional final gcd reduction gives the primitive integer amplitudes.
        """
        z = self._magnitudes(0, self.size-2)
        common = gcd(*z) if primitive else 1
        return [(-a if i % 2 else a) // common for i, a in enumerate(z)]

    def compress(self, bits=20):
        """Integer state of squared fidelity at least 1-2**(-bits).

        Uses only integer comparisons, segment solves and integer division.
        Even locating the peak uses short segments. See binary_ground.
        """
        if bits <= 0:
            raise ValueError("the requested number of bits must be positive")
        n = self.size - 2
        if n < 0:
            return Compressed(0, 0, (1,), 0, 0, 1, 0, 0, 0)
        sites = largest = probes = 0

        def solve(lo, hi):
            nonlocal sites, largest
            count = hi - lo + 2
            sites += count
            largest = max(largest, count)
            return self._magnitudes(lo, hi)

        lo, hi = 0, n+1
        probe_pad = clog(7, n+1)
        while hi > lo+2:
            i = (lo + hi - 1) // 2
            left = max(0, i - probe_pad)
            z = solve(left, min(n, i + probe_pad))
            probes += 1
            if z[i-left] <= z[i-left+1]:
                lo = i
            else:
                hi = i+1
        center = (lo + hi) // 2

        # ceil(sqrt(7*(d+1)*(bits+1)/10)) with no floating-point conversion.
        w = 1 + isqrt((7*(n+3)*(bits+1)-1)//10)
        width = w+1
        pad = clog(49, width*width << bits)
        limit = 8*(width+1)*(2*width+1) << bits
        q = 7**(pad+1)

        @lru_cache(maxsize=1)
        def block(index):
            a = (pad+1)*index
            start = max(0, a-pad)
            return start, solve(start, min(n, a+2*pad))

        # Keep the central blocks for the two passes. Pinning them
        # prevents a second solve after returning from the left end.
        central = {i//(pad+1): None for i in (center-1, center) if 0 <= i <= n}
        for index in central:
            central[index] = block(index)

        def ratio(i, step):
            index = min(i, i+step)//(pad+1)
            start, z = central[index] if index in central else block(index)
            return (q-1)*z[i+step-start], q*z[i-start]

        # Compare the first ratio in either direction to one, exactly.
        top, bottom = 1, 1
        first = max(0, center-width)
        last = min(n+1, center+width)
        values = [0]*(last-first+1)
        sides = [(step, end) for step, end in ((-1, first), (1, last)) if end != center]
        initial = {step: ratio(center, step) for step, _ in sides}
        for num, den in initial.values():
            if num*bottom > den*top:
                top, bottom = num, den
        values[center-first] = limit*bottom//top
        for step, end in sides:
            # Use the unrounded seed on the first step only.
            num, den = initial[step]
            value = (num*limit*bottom)//(den*top)
            i = center+step
            values[i-first] = value
            while i != end:
                num, den = ratio(i, step)
                value = num*value//den
                i += step
                values[i-first] = value
        return Compressed(first, center, tuple(-a if i % 2 else a
                                              for i, a in enumerate(values, first)),
                          w, pad, limit, sites, largest, probes)

    def evaluate(self, z, modulus=None):
        """P(z) = det(z I - scale C_T). One pass with at most 32 carried scalars."""
        if modulus is not None:
            if modulus < 1:
                raise ValueError("modulus must be positive")
            z %= modulus
        if self.size == 1:
            return z
        d = self.size - 1
        residual, _ = sweep(self.bands(short=True), d, z, modulus=modulus)
        value = z * (-1)**max(d-4, 0) * det(residual)
        return value if modulus is None else value % modulus

    def polynomial(self):
        from flint import fmpz_poly

        return self.evaluate(fmpz_poly([0, 1]))

    def _vectors(self, z, modulus=None):
        """One right and one reflected solve. Optionally work in Q[X]/P."""
        def reduce(a):
            return a if modulus is None else (a + 0*z) % modulus

        def solve(a, b):
            # Inverse of a normal matrix of order at most four.
            d = reduce(det(a))
            if modulus is None:
                inv = Fraction(1, d)
            else:
                g, inv, _ = d.xgcd(modulus)
                if g != 1:
                    raise ArithmeticError("singular boundary system")
            return [reduce(inv*reduce(det([row[:j] + [x] + row[j+1:]
                                            for row, x in zip(a, b)]))) for j in range(len(b))]

        def vector(reflected, right=None):
            r, table = sweep(self.bands(reflected=reflected), self.size, z, save=True)
            cols = list(zip(*table))
            q = ([reduce(dot(right[::-1], col)) for col in cols] if reflected
                 else table[self.probe])
            augmented = list(zip(*r, q))
            seeds = solve([[reduce(dot(x, y)) for y in augmented] for x in augmented], q)
            v = [reduce(dot(row, seeds)) for row in table]
            if reduce(dot(q, seeds)) != 1 or any(reduce(dot(row, seeds)) != 0 for row in r):
                raise ArithmeticError("failed exact boundary check")
            return v[::-1] if reflected else v

        right = vector(False)
        left = vector(True, right)
        if reduce(dot(left, right)) != 1:
            raise ArithmeticError("failed exact normalization check")
        for v, reflected in ((right, False), (left[::-1], True)):
            for i, row in enumerate(self.bands(reflected=reflected)):
                if reduce(sum(b*v[j] for j, b in row.items()) - z*v[i]) != 0:
                    raise ArithmeticError("failed exact eigenvector check")
        return right, left

    def naive(self, right, left):
        """Undo the diagonal scaling and signed first differences for both vectors."""
        scale = 1
        state, dual = [], []
        previous = 0
        for i, (x, y) in enumerate(zip(right, left, strict=True)):
            if i:
                scale *= prod(rise(self.x, i))
            current = x / scale
            state.append((-1)**i * (current - previous))
            dual.append(y * scale)
            previous = current
        suffix = 0
        for i in reversed(range(self.size)):
            suffix += dual[i]
            dual[i] = (-1)**i * suffix
        return state, dual

    def state(self, z: int):
        """Exact state and dual row, in the naive ket order, at a scaled integer root."""
        if self.evaluate(z):
            raise ValueError("not a root in the scaled coordinate")
        return self.naive(*self._vectors(z))

    def algebraic_states(self):
        """Return P, and right and left vectors in naive order as polynomials modulo P.

        Substituting any scaled eigenvalue in the last two outputs gives
        the entire right column and inverse row at that eigenvalue.
        """
        from flint import fmpq_poly

        p = fmpq_poly(self.polynomial())
        z = fmpq_poly([0, 1])
        return p, *self.naive(*self._vectors(z, p))

    def levels(self, digits):
        """Isolate roots with Arb and display in the physical energy coordinate."""
        import flint

        with flint.ctx.workdps(digits):
            roots = self.polynomial().complex_roots()
            if (len(roots) != self.size or
                    any(m != 1 or not w.imag.is_zero() for w, m in roots)):
                raise ArithmeticError("root isolation failed")
            return [str(w.real / self.scale) for w, _ in sorted(roots, key=lambda x: x[0].real)]


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("labels", type=int, nargs=6)
    parser.add_argument("--det", type=int, help="evaluate the monic integer polynomial at z")
    parser.add_argument("--mod", type=int, help="reduce --det in the indicated residue ring")
    parser.add_argument("--state", type=int, help="exact state and dual at an integer root z")
    parser.add_argument("--zero", action="store_true", help="primitive integer ground state")
    parser.add_argument("--bits", type=int, help="compress with infidelity at most 2^-BITS")
    parser.add_argument("--show", action="store_true", help="print all --bits coefficients")
    parser.add_argument("--levels", action="store_true", help="show physical levels")
    parser.add_argument("--digits", type=int, default=25, help="decimal precision for --levels")
    parser.add_argument("--check-states", action="store_true",
                        help="check the right and left equations at all roots simultaneously")
    args = parser.parse_args()
    if args.show and args.bits is None:
        parser.error("--show requires --bits")
    if args.mod is not None and args.det is None:
        parser.error("--mod requires --det")
    try:
        c = Chain.from_labels(tuple(args.labels[:3]), tuple(args.labels[3:]))
        print(f"dimension {c.size}, spectral scale {c.scale}, sample {c.probe}")
        if args.det is not None:
            print(c.evaluate(args.det, args.mod))
        if args.state is not None:
            for label, v in zip(("state", "dual"), c.state(args.state)):
                print(label, *v)
        if args.zero:
            print("zero", *c.zero())
        if args.bits is not None:
            result = c.compress(args.bits)
            print(f"first {result.first}, center {result.center}, retained {len(result.values)}, "
                  f"nonzero {sum(a != 0 for a in result.values)}, "
                  f"max bits {max(a.bit_length() for a in result.values)}")
            print(f"probes {result.probes}, total sites {result.sites}, largest {result.largest}")
            if args.show:
                print("coefficients", *result.values)
        if args.levels:
            print(*c.levels(args.digits), sep="\n")
        if args.check_states:
            p, _, _ = c.algebraic_states()
            print(f"Exact right and left equations passed modulo P of degree {p.degree()}.")
        if (args.det is None and args.state is None and not args.zero and
                args.bits is None and not args.levels and not args.check_states):
            print(c.polynomial())
    except ImportError:
        parser.error("this operation requires python-flint")
    except (ValueError, ArithmeticError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
