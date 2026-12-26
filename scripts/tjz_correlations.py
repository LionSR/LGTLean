"""Time averages of spin correlations in the t-J_z chain, against a conjecture of arXiv:1910.06341.

See docs/conjectures/dynamics_candidates.md. A is the exact infinite-time average at infinite
temperature, D the value from all conserved spin patterns, C the conjectured value from the q_k.
"""

import itertools
from math import comb

import numpy as np


def patterns_and_charges(L):
    sites, ks = range(1, L + 1), range(1, L + 1)
    p = np.array([[2**k * comb(i - 1, k - 1) / 3**i if k <= i else 0 for k in ks] for i in sites])
    tail = np.array([sum(2**n * comb(L, n) for n in range(k, L + 1)) / 3**L for k in ks])
    C = (p / tail) @ p.T
    D = np.zeros((L, L))
    for n in ks:
        h = np.array([[comb(i - 1, k - 1) * comb(L - i, n - k) / comb(L, n)
                       for k in range(1, n + 1)] for i in sites])
        D += 2**n * comb(L, n) / 3**L * h @ h.T
    return C, D


def time_average(L, t=1.0, J=0.25):
    out = np.zeros((L, L))
    for n in range(L + 1):
        positions = list(itertools.combinations(range(L), n))
        index = {p: a for a, p in enumerate(positions)}
        for s in itertools.product((1, -1), repeat=n):
            if n and s[0] < 0:
                continue  # equal to the pattern with all spins flipped
            H = np.zeros((len(positions),) * 2)
            S = np.zeros((L, len(positions)))
            for a, p in enumerate(positions):
                for k, q in enumerate(p):
                    S[q, a] = s[k]
                    if q + 1 < L and q + 1 not in p:
                        b = index[p[:k] + (q + 1,) + p[k + 1:]]
                        H[a, b] = H[b, a] = -t
                H[a, a] = J * sum(s[k] * s[k + 1] for k in range(n - 1) if p[k + 1] == p[k] + 1)
            e, V = np.linalg.eigh(H)
            M = np.einsum("ax,ja,ay->jxy", V, S, V)
            equal = (abs(e[:, None] - e[None]) < 1e-9) * 1.0
            out += (2 if n else 1) * np.einsum("ixy,jxy,xy->ij", M, M, equal)
    return out / 3**L


if __name__ == "__main__":
    for L in range(3, 10):
        C, D = patterns_and_charges(L)
        A = time_average(L)
        j = L // 2 - 1
        print(L, "least eigenvalues of A-D, D-C:", np.linalg.eigvalsh(A - D)[0].round(12),
              np.linalg.eigvalsh(D - C)[0].round(12), "centre A, D, C:", A[j, j].round(4),
              D[j, j].round(4), C[j, j].round(4))
    for L in (16, 32, 64, 128):
        C, D = patterns_and_charges(L)
        j = L // 2 - 1
        distance = ((D - C)[j] ** 2).sum()
        print(L, "D/C at the centre:", (D[j, j] / C[j, j]).round(4), "sum of squares times sqrt(L):",
              (distance * np.sqrt(L)).round(4))
