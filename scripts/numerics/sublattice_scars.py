"""Sublattice scars of the U(1) quantum link model, for docs/conjectures/dynamics_candidates.md.

On an X x Y torus of plaquettes, X and Y even, every link belongs to one even plaquette. So the
configurations with all even plaquettes flippable are the choices of an orientation for each even
plaquette, and O_kin acts as minus the sum of the flips. An odd plaquette is not flippable exactly
if its neighbours do not all have the same orientation. The script finds the states supported on
the configurations without a flippable odd plaquette that are eigenvectors of O_kin.
"""

import itertools

import numpy as np


def lattice(X, Y):
    index = {}
    for x in range(X):
        for y in range(Y):
            if (x + y) % 2 == 0:
                index[x, y] = len(index)
    faces = [{index[(x + 1) % X, y], index[(x - 1) % X, y], index[x, (y + 1) % Y],
              index[x, (y - 1) % Y]} for x in range(X) for y in range(Y) if (x + y) % 2]
    return index, [sorted(f) for f in faces]


def scars(X, Y, value):
    """An orthonormal basis of the scars with O_kin = value, as functions on all orientations."""
    index, faces = lattice(X, Y)
    n = len(index)
    states = np.arange(1 << n)
    bits = (states[:, None] >> np.arange(n)) & 1
    allowed = np.ones(1 << n, bool)
    for f in faces:
        s = bits[:, f].sum(1)
        allowed &= (s > 0) & (s < len(f))
    support = states[allowed]
    M = np.zeros((1 << n, len(support)))
    for a, s in enumerate(support):
        for p in range(n):
            M[s ^ (1 << p), a] -= 1
        M[s, a] -= value
    _, sv, vt = np.linalg.svd(M, full_matrices=False)
    basis = np.zeros((1 << n, int((sv < 1e-9).sum())))
    basis[support] = vt[sv < 1e-9].T
    return basis, bits, n


if __name__ == "__main__":
    for X, Y in ((4, 2), (6, 2), (8, 2), (4, 4)):
        out = {}
        for value in (0, 2, -2, 4, -4):
            basis, bits, n = scars(X, Y, value)
            out[value] = basis.shape[1]
            if value in (0, 2) and basis.shape[1]:
                # charge conjugation reverses all orientations
                sign = (-1) ** (n // 2 + value // 2)
                assert np.allclose(basis[::-1], sign * basis)
        print(f"{X}x{Y}: number of scars for each O_kin:", out)
    basis, bits, n = scars(4, 4, 2)
    sz = bits.sum(1) - n / 2
    print("4x4, O_kin = 2: values of S^z that occur:",
          sorted({float(v) for v in sz[(abs(basis) > 1e-9).any(1)]}))
    image = sz[:, None] * basis
    zero = scars(4, 4, 0)[0]
    print("4x4, S^z times the scars with O_kin = 2 lies in the scars with O_kin = 0:",
          np.allclose(zero @ (zero.T @ image), image))
