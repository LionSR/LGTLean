"""Small-matrix spectral tests for the SU(3) plaquette band.

    python3 su3_glueball_modes.py
    python3 su3_glueball_modes.py --bench

The generic marked quotient takes color multiplicities and an entry
oracle for a Hermitian pair matrix invariant under relabeling within each
color.  It does not need the axes or the full matrix.  The example oracle
implements the *second-order* model.  The Lean theorem on compression
also applies to the full symmetric representative, if its entries are
available.  Floating point results are diagnostic only.
"""

from itertools import combinations, permutations, product
from math import comb, cos, prod, sqrt
from statistics import median
from time import perf_counter

import numpy as np

from su3_glueball import GlueballKernel


def marked_quotient(counts, entry):
    """Return the Hermitian quotient and diagonal weights for spectral traces.

    'entry(p, q)' accepts pairs of axes.  An axis is (color, zero-based
    index within color).  Mark the first two axes in each color if present.
    Every column cell splits into at most seven overlap types relative to
    the ordered row pair.  See PairAssembly and OrbitEigenvectors.
    """
    if sum(counts) < 2 or not counts or min(counts) < 1:
        raise ValueError("positive color counts and at least two directions required")

    tags = [(c, i) for c, n in enumerate(counts) for i in range(min(3, n))]

    def size(tag):
        c, i = tag
        return 1 if i < 2 else counts[c]-2

    def choose(tag, excluded):
        c, first = tag
        # No more than three axes have already been used.
        return next((c, j) for j in range(first, first+size(tag))
                    if (c, j) not in excluded)

    def tag_of(axis):
        return axis[0], min(axis[1], 2)

    def subtotal(p, a, b):
        # Either endpoint can be p[0], p[1], or an unused axis.
        # Reusing the same endpoint twice would be a loop.
        def options(t):
            taken = [v for v in p if tag_of(v) == t]
            return taken + ([None] if size(t) > len(taken) else [])

        def free(t):
            return size(t) - sum(tag_of(v) == t for v in p)

        result = 0j
        for u, v in product(options(a), options(b)):
            if u is not None and u == v:
                continue
            ways = (free(a) if u is None else 1)
            if v is None:
                ways *= free(b) - (u is None and a == b)
            if not ways:
                continue
            x = choose(a, p) if u is None else u
            y = choose(b, (*p, x)) if v is None else v
            result += ways * entry(p, (x, y))
        return result

    cells = [(a, b) for a, b in product(tags, repeat=2) if a != b or size(a) > 1]
    index = {cell: j for j, cell in enumerate(cells)}
    weights = np.zeros(len(cells))
    for c, d in product(range(len(counts)), repeat=2):
        multiplicity = counts[c] * (counts[d] - (c == d))
        if multiplicity:
            weights[index[((c, 0), (d, int(c == d)))]] = multiplicity
    sizes = [size(a) * (size(b) - (a == b)) for a, b in cells]
    matrix = np.empty((len(cells), len(cells)), dtype=np.complex128)
    for i, (a, b) in enumerate(cells):
        u = choose(a, ())
        p = u, choose(b, (u,))
        for j, (s, t) in enumerate(cells):
            matrix[i, j] = subtotal(p, s, t) * sqrt(sizes[i]/sizes[j])
    return matrix, weights


def model(d, a, beta):
    """Centers and signed Gram coefficients from FourierThree."""
    x = beta**2 / a
    e = 16*a/3 + beta + x*(13/40 - 11/612*(8*d-16))
    o = 16*a/3 - beta + x*(1/4 - 11/612*(8*d-12) - 4*5/1224)
    return e, o, -11/612*x, 5/1224*x


def model_oracle(d, k, a, beta):
    """Entries on ordered pairs. k contains one angle per color."""
    e, o, t, u = model(d, a, beta)
    wave = np.exp(1j*np.asarray(k))
    plus, minus = 1+wave, 1-wave

    def entry(p, q):
        result = ((e+o)*(p == q) + (e-o)*(p == q[::-1])) / 2
        for i, x in enumerate(p):
            for j, y in enumerate(q):
                if x == y:
                    v, w = p[1-i][0], q[1-j][0]
                    result += (t*plus[v]*plus[w].conjugate()
                               + (-1)**(i+j)*u*minus[v]*minus[w].conjugate())/2
        return result

    return entry


def secular(k, a, beta, z):
    """One scalar charpoly evaluation, including coincident directions."""
    d = len(k)
    p = comb(d, 2)
    e, o, t, u = model(d, a, beta)
    r = sum(2-2*cos(x) for x in k)
    if d == 2:
        return (z-e-t*(8-r)) * (z-o-u*r)
    total = 4*d - r
    v, h = 1, 0
    for x in k:
        c = 2+2*cos(x)
        gap = z-e-t*(total-2*c)
        v, h = v*gap, h*gap+v*t*c
    return (z-e)**(p-d) * (v-h) * (z-o)**(p-d+1) * (z-o-u*r)**(d-1)


def dense_bloch(k, a, beta):
    """Unsigned and signed incidence matrices in the parity basis."""
    d, p = len(k), comb(len(k), 2)
    e, o, t, u = model(d, a, beta)
    b = np.zeros((p, d), complex)
    c = np.zeros((p, d), complex)
    wave = np.exp(1j*np.asarray(k))
    for row, (i, j) in enumerate(combinations(range(d), 2)):
        b[row, i], b[row, j] = 1+wave[j], 1+wave[i]
        c[row, i], c[row, j] = 1-wave[j], wave[i]-1
    return e*np.eye(p) + t*b@b.conj().T, o*np.eye(p) + u*c@c.conj().T


def compare(entry, counts, reference):
    """Test the spectrum and multiplicities against an independent full calculation."""
    matrix, weights = marked_quotient(counts, entry)
    np.testing.assert_allclose(matrix, matrix.conj().T, atol=2e-13)
    assert len(weights) <= min(len(reference), 9*len(counts)**2)
    assert sum(weights) == len(reference)
    levels, vecs = np.linalg.eigh(matrix)
    masses = weights @ np.abs(vecs)**2
    # Only the sum over an entire eigenspace is an integer.
    cuts = np.where(np.diff(levels) > 1e-9)[0]+1
    expanded = []
    for indices in np.split(np.arange(len(levels)), cuts):
        mult = sum(masses[indices])
        np.testing.assert_allclose(mult, round(mult), rtol=0, atol=2e-7)
        expanded.extend([levels[indices[0]]] * round(mult))
    np.testing.assert_allclose(expanded, sorted(reference), rtol=0, atol=2e-10)


def check():
    rng = np.random.default_rng(20261229)
    cases = [(1, 1), (2,), (3,), (4,), (12,), (2, 3), (6, 7),
             (1, 2, 3), (4, 5, 6), (1, 1, 2, 4)]
    # An arbitrary complex Hermitian matrix with the same color symmetries.
    # No incidence formula and no reversal symmetry are assumed here.
    for counts in cases:
        axes = [(i, j) for i, n in enumerate(counts) for j in range(n)]
        pairs = list(permutations(axes, 2))
        values = {}

        def sample(p, q):
            key = tuple(i for i, _ in p+q) + tuple(x == y for x in p for y in q)
            if key not in values:
                values[key] = rng.normal() + 1j*rng.normal()
            return values[key]

        def arbitrary(p, q):
            return sample(p, q) + sample(q, p).conjugate()

        dense = np.array([[arbitrary(p, q) for q in pairs] for p in pairs])
        compare(arbitrary, counts, np.linalg.eigvalsh(dense))

    tests = 0
    for counts in cases:
        for beta in (-0.37, 0.29):
            d = sum(counts)
            for k in (rng.uniform(0, np.pi, len(counts)), np.arange(len(counts))*np.pi):
                expanded = np.repeat(k, counts)
                even, odd = dense_bloch(expanded, 0.9, beta)
                levels = np.concatenate([np.linalg.eigvalsh(a) for a in (even, odd)])
                compare(model_oracle(d, k, 0.9, beta), counts, levels)
                for z in [4.8+0.8j, *model(d, 0.9, beta)[:2]]:
                    np.testing.assert_allclose(secular(expanded, 0.9, beta, z),
                                               prod(z-levels), atol=2e-13, rtol=2e-11)
                tests += 1
    print(f"Checked weighted spectra on {len(cases)} random invariant matrices"
          f" and {tests} Bloch matrices, with three secular tests each.")
    for d, length in [(2, 3), (3, 5), (4, 3)]:
        beta, a = -0.31, 1.2
        p = comb(d, 2)
        op = GlueballKernel(a, np.full((p,)+(length,)*d, beta))
        k = np.arange(1, d+1)*2*np.pi/length
        phase = np.exp(1j*np.tensordot(k, np.indices((length,)*d), axes=1))
        parity = dense_bloch(k, a, beta)
        basis = np.eye(p)
        for sign, block in zip((1, -1), parity):
            for v in basis:
                def lift(w):
                    return np.multiply.outer(np.stack((w, sign*w)), phase)
                x = lift(v)
                np.testing.assert_allclose(op(x)+16*a/3*x, lift(block@v), atol=1e-13)
    print("Matched all orientation columns to plane waves on three tori.")


def bench():
    for counts in [(25, 25), (500, 500), (500000, 500000)]:
        d = sum(counts)
        entry = model_oracle(d, (0.4, 1.7), 1., -0.1)
        times = []
        for _ in range(5):
            start = perf_counter()
            m, weights = marked_quotient(counts, entry)
            vals, vecs = np.linalg.eigh(m)
            masses = weights @ np.abs(vecs)**2
            times.append(perf_counter()-start)
        np.testing.assert_allclose(sum(masses), d*(d-1))
        print(f"D={d}  original={d*(d-1)}  reduced={len(vals)}"
              f"  median={median(times):.4g}s")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bench", action="store_true")
    args = parser.parse_args()
    check()
    if args.bench:
        bench()
