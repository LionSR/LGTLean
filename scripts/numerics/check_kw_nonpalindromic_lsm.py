"""Self-dual stabilizer states for non-palindromic Kramers-Wannier clusters (arXiv:2612.39163, SM).

For a cluster O_j = prod_{e in eta} Z_{j+e} and the reflection duality
D_k : X_j -> O_{-j-k}, O_j -> X_{-j-k}, the script checks for the n-periodic stabilizers
K_j = s_j * (X_j times the product of the O_l, l in r_j), made Hermitian, that
  (1) every K_j is Hermitian and the K_j commute, with X-part the single site j
      (so on the infinite chain they fix a unique pure state);
  (2) D_k(K_j), computed on the generators X, O, is a product of K's with sign +.
Pauli operators are multiplied site by site with 2x2 matrices; nothing is shared with the search code.
"""
import numpy as np

I2 = np.eye(2, dtype=complex); X = np.array([[0, 1], [1, 0]], complex); Z = np.diag([1, -1]).astype(complex)

def mul(P, Q):
    c = P[0] * Q[0]; d = dict(P[1])
    for i, m in Q[1].items():
        m = d.get(i, I2) @ m
        d[i] = m
    out = {}
    for i, m in d.items():                 # strip scalars
        if np.allclose(m, m[0, 0] * I2) and abs(m[0, 0]) > .5:
            c *= m[0, 0]
        else:
            out[i] = m
    return c, out

def dag(P): return np.conj(P[0]), {i: m.conj().T for i, m in P[1].items()}

def equal(P, Q):
    c, d = mul(P, dag(Q))
    return not d and abs(c - 1) < 1e-9

def check(eta, n, k, r, s):
    x = lambda j: (1, {j: X})
    o = lambda j: (1, {j + e: Z for e in eta})
    refl = lambda j: -j - k
    def word(j, a, b):                     # K_j as a word in a = X or its image, b = O or its image
        P = (1, {})
        P = mul(P, a(j))
        for d in r[j % n]: P = mul(P, b(j + d))
        return P
    phase = {}
    for j in range(n):
        P = word(j, x, o)
        herm = equal(P, dag(P))
        phase[j] = (-1) ** s[j] * (1 if herm else 1j)
    def K(j):
        c, d = word(j, x, o); return c * phase[j % n], d
    def DK(j):
        c, d = word(j, lambda i: o(refl(i)), lambda i: x(refl(i))); return c * phase[j % n], d
    for j in range(n):
        P = K(j)
        assert equal(P, dag(P)) and equal(mul(P, P), (1, {}))
        offdiag = [i for i, m in P[1].items() if abs(m[0, 0]) < .5]
        assert offdiag == [j]
        for l in range(j - 40, j + 41): assert equal(mul(P, K(l)), mul(K(l), P))
        Q = (1, {})
        for d in r[j]: Q = mul(Q, K(refl(j + d)))
        assert equal(DK(j), Q), (j, 'image is not the product of the K with sign +')
    print('eta', eta, 'n', n, 'k', k, ': self-dual stabilizer state confirmed')

def cols(sol, n): return [sorted(d for d, j in sol if j == i) for i in range(n)]

check((0, 1, 4), 6, 1, cols([(-4, 1), (-3, 0), (-3, 1), (-3, 3), (-3, 4), (-2, 0), (-2, 2), (-2, 3),
    (-2, 5), (-1, 0), (-1, 1), (-1, 3), (0, 3)], 6), (0, 0, 0, 0, 1, 0))
check((0, 1, 2, 4), 14, 0, cols([(-5, 6), (-5, 8), (-5, 11), (-4, 0), (-4, 5), (-4, 7), (-4, 10),
    (-4, 11), (-4, 13), (-3, 0), (-3, 1), (-3, 6), (-3, 8), (-3, 9), (-3, 10), (-3, 11), (-3, 12),
    (-2, 0), (-2, 1), (-2, 2), (-2, 3), (-2, 7), (-2, 8), (-2, 10), (-2, 11), (-2, 12), (-1, 1),
    (-1, 2), (-1, 3), (-1, 4), (-1, 8), (-1, 9), (-1, 10), (-1, 12), (0, 1), (0, 2), (0, 3), (0, 4),
    (0, 6), (0, 9), (0, 10), (1, 1), (1, 3), (1, 6)], 14), (0,) * 9 + (1, 1, 0, 1, 1))
