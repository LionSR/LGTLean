"""Matrix-free SU(3) glueball correction through order two.

The formulas are proved in Examples/GlueballFormThree.lean and
Models/YangMills/IncidenceThree.lean. The input beta has one complex
coefficient per face, with shape (D choose 2, L, ..., L) in lexicographic
order of direction pairs. The leading axis of a state chooses orientation.
The common vacuum energy and 16 a / 3 are omitted.

Run this file to compare the two-pass kernel to a dense sum over channels.
Pass --bench to time some larger examples. Only NumPy is required.
"""

from itertools import combinations, product
from math import comb
from time import perf_counter

import numpy as np


def _incidences(d):
    for q, (i, j) in enumerate(combinations(range(d), 2)):
        # Face at x. Store links in the positive coordinate directions.
        yield q, i, None, False
        yield q, j, i, False
        yield q, i, j, True
        yield q, j, None, True


def _shift(x, axis, step):
    return x if axis is None else np.roll(x, step, axis=axis)


class GlueballKernel:
    """Linear operator with fixed a and possibly disordered complex beta."""

    def __init__(self, a, beta):
        beta = np.asarray(beta, dtype=np.complex128)
        shape = beta.shape[1:]
        d = len(shape)
        if d < 2 or beta.shape[0] != comb(d, 2) or len(set(shape)) != 1 or shape[0] < 3:
            raise ValueError("Expected one coefficient per face on a torus with D ≥ 2, L ≥ 3")
        if not np.isscalar(a) or not np.isrealobj(a) or not np.isfinite(a) or a <= 0:
            raise ValueError("Expected a positive real electric scale")
        if not np.all(np.isfinite(beta)):
            raise ValueError("Nonfinite coupling")
        self.edges = tuple(_incidences(d))
        self.w = np.stack([beta, beta.conj()])
        self.a = float(a)
        self.link_shape = (d, *shape)

        # The real part of the record is independent of the state.
        sq = np.abs(beta) ** 2
        link_weight = np.zeros(self.link_shape)
        for q, i, j, _ in self.edges:
            link_weight[i] += _shift(sq[q], j, 1)
        near = -4 * sq
        for q, i, j, _ in self.edges:
            near[q] += _shift(link_weight[i], j, -1)
        self.diagonal = ((23 / 80 + 1 / 36) * sq - (11 / 612) * near) / self.a
        self.flip = self.w.conj() + (3 / 80 + 3 / 68) * self.w**2 / self.a

    def __call__(self, x):
        """Apply the matrix to one state. All intermediate arrays scale linearly."""
        x = np.asarray(x, dtype=np.complex128)
        if x.shape != self.w.shape:
            raise ValueError(f"Expected state of shape {self.w.shape}")
        weighted = self.w.conj() * x
        contribution = weighted / 144 + (3 / 272) * weighted[::-1]
        buffer = np.zeros((2, *self.link_shape), dtype=np.complex128)
        for q, i, j, back in self.edges:
            for s in range(2):
                buffer[s ^ back, i] += _shift(contribution[s, q], j, 1)
        gathered = np.zeros_like(x)
        for q, i, j, back in self.edges:
            for s in range(2):
                gathered[s, q] += _shift(buffer[s ^ back, i], j, -1)
        return self.diagonal * x + self.flip * x[::-1] - self.w * gathered / self.a


def dense_reference(a, beta):
    """Independent check on small tori, retaining the extensive vacuum subtraction."""
    d = beta.ndim - 1
    length = beta.shape[-1]
    faces = []
    for i, j in combinations(range(d), 2):
        for x in product(range(length), repeat=d):
            y = list(x)
            y[i] = (y[i] + 1) % length
            z = list(x)
            z[j] = (z[j] + 1) % length
            faces.append({(x, i): 0, (tuple(y), j): 0, (tuple(z), i): 1, (x, j): 1})
    n = len(faces)
    b = beta.ravel()
    w = np.stack((b, b.conj()))
    h = np.zeros((2, n, 2, n), dtype=np.complex128)
    # In units of a. The two weights are the dimensions divided by 9.
    vacuum = -1 / (16 / 3)
    parallel = (6 / 9) / (8 + 10 / 3 - 16 / 3) + (3 / 9) / (8 + 4 / 3 - 16 / 3)
    opposite = (8 / 9) / (8 + 3 - 16 / 3) + (1 / 9) / (8 - 16 / 3)
    neutral = vacuum + 1 / (12 - 16 / 3)
    symmetric = 1 / (40 / 3 - 16 / 3)
    ground = 2 * np.sum(np.abs(b) ** 2) / (16 / 3)
    for p, left in enumerate(faces):
        for s in range(2):
            h[s, p, s, p] = (ground - (symmetric + neutral) * abs(b[p]) ** 2) / a
            h[s, p, 1 - s, p] = w[s, p].conjugate() - neutral * w[s, p] ** 2 / a
        for q, right in enumerate(faces):
            if q == p:
                continue
            common = left.keys() & right.keys()
            assert len(common) <= 1
            for s, t in product(range(2), repeat=2):
                if common:
                    e, = common
                    channel = parallel if left[e] ^ s == right[e] ^ t else opposite
                else:
                    channel = 1 / (32 / 3 - 16 / 3)
                h[s, p, s, p] -= channel * abs(b[q]) ** 2 / a
                h[s, p, t, q] = -(vacuum + channel) * w[s, p] * w[t, q].conjugate() / a
    return h.reshape(2 * n, 2 * n)


def check():
    rng = np.random.default_rng(62098)
    for d, length in [(2, 3), (2, 5), (3, 3), (4, 3)]:
        shape = (comb(d, 2),) + (length,) * d
        beta = rng.standard_normal(shape) + 1j * rng.standard_normal(shape)
        beta.ravel()[::7] = 0
        op = GlueballKernel(1.37, beta)
        h = dense_reference(op.a, beta)
        np.testing.assert_allclose(h, h.T.conj(), atol=2e-14)
        error = 0.0
        for _ in range(3):
            x = rng.standard_normal(op.w.shape) + 1j * rng.standard_normal(op.w.shape)
            want = h @ x.ravel()
            got = op(x).ravel()
            np.testing.assert_allclose(got, want, rtol=1e-11, atol=1e-11)
            error = max(error, np.max(np.abs(got - want)))
        print(f"D={d} L={length}  {beta.size:4d} faces  max absolute error {error:.3g}")


def bench():
    for length in (8, 16, 32, 48):
        beta = np.full((3, length, length, length), -0.05)
        op = GlueballKernel(1, beta)
        x = np.ones_like(op.w)
        op(x)
        times = []
        for _ in range(5):
            start = perf_counter()
            op(x)
            times.append(perf_counter() - start)
        dense_gib = (2 * beta.size) ** 2 * 16 / 2**30
        print(f"D=3 L={length:2d}  {beta.size:7d} faces  median {np.median(times):.4g}s"
              f"  dense complex128 would use {dense_gib:.3g} GiB")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bench", action="store_true", help="time larger products")
    args = parser.parse_args()
    check()
    if args.bench:
        bench()
