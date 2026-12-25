#!/usr/bin/env python3
"""Exact rational checks of the large-N one-link formula of arXiv:2008.00773.

1. B_N(r,q) from the partition sum (QSUN), (QSUN_small) against (BNrs) and the content product.
2. The Toda recursion in N for the coefficients of log H_N, from the content product.
3. The limit recursion against the coefficients of h^2/4 - P(x), equation (Px_def).
4. The finite-N coefficients of N^{-2} log H_N at growing N against the limit.
"""
from fractions import Fraction as Fr
from itertools import product
from math import factorial as fac, comb

ORDER = 10  # coefficients of (h/2)^{2n}, n <= ORDER


def partitions(r, m=None):
    m = r if m is None else m
    if r == 0:
        yield ()
        return
    for k in range(min(r, m), 0, -1):
        for p in partitions(r - k, k):
            yield (k,) + p


def d(lam):
    """Equation (dim_l)."""
    l = len(lam)
    num, den = fac(sum(lam)), 1
    for i in range(l):
        den *= fac(lam[i] + l - i - 1)
        for j in range(i + 1, l):
            num *= lam[i] - lam[j] + j - i
    return num // den


def det(m):
    m = [row[:] for row in m]
    n, s = len(m), Fr(1)
    for c in range(n):
        p = next((i for i in range(c, n) if m[i][c] != 0), None)
        if p is None:
            return Fr(0)
        if p != c:
            m[c], m[p], s = m[p], m[c], -s
        s *= m[c][c]
        for i in range(c + 1, n):
            f = m[i][c] / m[c][c]
            for j in range(c, n):
                m[i][j] -= f * m[c][j]
    return s


def A(N, k, q):
    inv = lambda m: Fr(1, fac(m)) if m >= 0 else Fr(0)
    return det([[inv(k[i] + i - j + q) for j in range(N)] for i in range(N)])


def B_partition(N, r, q):
    Q = sum(d(l) * d(tuple(x + q for x in l + (0,) * (N - len(l))))
            for l in partitions(r) if len(l) <= N)
    return Fr(Q) / (fac(r + q * N) * A(N, (0,) * N, q))


def B_composition(N, r, q):
    s = Fr(0)
    for k in product(range(r + 1), repeat=N):
        if sum(k) == r:
            c = fac(r)
            for x in k:
                c //= fac(x)
            s += c * A(N, k, q)
    return s / A(N, (0,) * N, q)


def B_content(N, r, q):
    s = Fr(0)
    for l in partitions(r):
        if len(l) > N:
            continue
        w = Fr(d(l) ** 2, fac(r))
        for i, row in enumerate(l):
            for j in range(row):
                w *= Fr(N + j - i, N + q + j - i)
        s += w
    return s


def log_coeffs(N, q, order):
    """Coefficients in t = (Nh/2)^2 of log H_N."""
    h = [B_content(N, r, q) / fac(r) for r in range(order + 1)]
    f = [Fr(0)] * (order + 1)
    for n in range(1, order + 1):
        f[n] = h[n] - sum(Fr(j, n) * f[j] * h[n - j] for j in range(1, n))
    return f


def omega_poly(k, m):
    """Omega(k,m), written with Pochhammer symbols."""
    r = Fr(4 ** k, fac(k + 1) * fac(2 * k + 1))
    for i in range(k):
        r *= Fr(m, 2) + 1 + i
    for i in range(2 * k):
        r *= m + i
    return r


def limit_coeff(n, x):
    """Coefficient of (h/2)^{2n} in h^2/4 - P(x): sum_m p(m)(-x)^m is a rational function
    with denominator (1+x)^{3n-2}, recovered from finitely many terms."""
    D = 3 * n - 2
    c = [Fr(int(n == 1))] + [(-1) ** m * omega_poly(n - 1, m) / n for m in range(1, 2 * D + 6)]
    num = [sum(comb(D, i) * c[m - i] for i in range(min(D, m) + 1)) for m in range(len(c))]
    assert all(v == 0 for v in num[D + 1:])
    return sum(v * x ** m for m, v in enumerate(num)) / (1 + x) ** D


if __name__ == "__main__":
    for N, q in product((1, 2, 3), (0, 1, 2)):
        for r in range(5):
            assert B_partition(N, r, q) == B_composition(N, r, q) == B_content(N, r, q)
    print("definitions of B_N agree")
    for q in range(4):
        F = {N: log_coeffs(N, q, 7) for N in range(8)}
        for N in range(1, 7):
            dd = [F[N + 1][j] + F[N - 1][j] - 2 * F[N][j] for j in range(8)]
            e = [Fr(1)]
            for n in range(1, 7):
                e.append(sum(j * dd[j] * e[n - j] for j in range(1, n + 1)) / n)
            assert all((n + 1) ** 2 * F[N][n + 1] == Fr(N, N + q) * e[n] for n in range(7))
    print("Toda recursion holds")
    # limit recursion, on series in x: homogeneous of degree 2-2n, D acts as d - x d/dx
    M = 40
    c = {n: [Fr(int(n == 1))] + [(-1) ** m * omega_poly(n - 1, m) / n for m in range(1, M)]
         for n in range(1, ORDER + 1)}
    mul = lambda u, v: [sum(u[i] * v[m - i] for i in range(m + 1)) for m in range(M)]
    e = [[Fr(int(m == 0)) for m in range(M)]]
    geo = [Fr((-1) ** m) for m in range(M)]
    for n in range(ORDER):
        if n:
            s = [Fr(0)] * M
            for j in range(1, n + 1):
                dd = [(2 - 2 * j - m) * (1 - 2 * j - m) * c[j][m] for m in range(M)]
                s = [a + j * b for a, b in zip(s, mul(dd, e[n - j]))]
            e.append([v / n for v in s])
        assert [(n + 1) ** 2 * v for v in c[n + 1]] == mul(geo, e[n]), n
    print(f"(Px_def) solves the limit recursion for n <= {ORDER}, mod x^{M}")
    for x in (Fr(1, 2), Fr(1), Fr(2)):
        for n in range(1, 9):
            lim = limit_coeff(n, x)
            for N in (20, 200, 2000):
                v = log_coeffs(N, int(x * N), 8)[n] * Fr(N) ** (2 * n - 2)
                print(f"x={x} n={n} N={N:5d} limit {float(lim):+.6e} "
                      f"difference {float(v - lim):+.3e}")
