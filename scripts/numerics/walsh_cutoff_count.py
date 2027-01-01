#!/usr/bin/env python3
"""Walsh coefficients of the maximally coupled magnetic term of arXiv:2211.10497v1.

The function is f = cos(B_1 + ... + B_N) with B = -b + l * 2b / 2^n, l = 0, ..., 2^n - 1, written with n
qubits. With theta_m = b / 2^m (m = 1, ..., n) and phi = N b / 2^n the coefficient of the Walsh function
of a set S of qubits has the absolute value
    prod_{S} sin(theta) * prod_{not S} cos(theta) * (|cos phi| if |S| is even, else |sin phi|).
The script compares this with the fast Walsh transform, and counts the rotations that are kept by the
cutoff of the source, 2 |a_S| / g^2 >= ratio (ratio = theta_min / delta t), for large N.

Usage: python3 scripts/numerics/walsh_cutoff_count.py
"""
from math import comb, cos, pi, sin, sqrt, log

import numpy as np


def fwht(a):
    a = a.copy()
    h = 1
    while h < len(a):
        a = a.reshape(-1, 2, h)
        a = np.stack([a[:, 0] + a[:, 1], a[:, 0] - a[:, 1]], axis=1).reshape(-1)
        h *= 2
    return a / len(a)


def direct(N, n, b):
    B = -b + np.arange(2**n) * 2 * b / 2**n
    s = np.zeros(1)
    for _ in range(N):
        s = np.add.outer(s, B).reshape(-1)
    return np.abs(fwht(np.cos(s)))


def classes(N, n, b):
    """Pairs (absolute value, multiplicity), one for each numbers of qubits of each significance."""
    val, mul, par = np.ones(1), np.ones(1), np.zeros(1, int)
    k = np.arange(N + 1)
    for m in range(1, n + 1):
        t = b / 2**m
        v = np.sin(t) ** k * np.cos(t) ** (N - k)
        c = np.array([float(comb(N, j)) for j in k])
        val = np.multiply.outer(val, v).reshape(-1)
        mul = np.multiply.outer(mul, c).reshape(-1)
        par = np.add.outer(par, k).reshape(-1) % 2
    phi = N * b / 2**n
    return val * np.where(par == 0, abs(cos(phi)), abs(sin(phi))), mul


def growth(n, b):
    r = 1.0
    for m in range(1, n + 1):
        r *= cos(b / 2**m) + sin(b / 2**m)
    return r


if __name__ == "__main__":
    err = 0.0
    for n in (1, 2, 3, 4):
        for N in range(1, 16 // n + 1):
            for b in (0.3, 0.5 * pi, pi):
                d = np.sort(direct(N, n, b))
                v, c = classes(N, n, b)
                e = np.sort(np.repeat(v, c.astype(int)))
                err = max(err, np.abs(d - e).max())
    print(f"largest deviation of the formula from the fast Walsh transform: {err:.1e}")
    print("growth of the L1 norm per plaquette, and 2^(n/4) of the source's reference line, b = pi/2")
    for n in range(1, 11):
        v, c = classes(20, n, pi / 2) if n <= 4 else (None, None)
        extra = f"  L1(N=20)^(1/20) = {(v * c).sum() ** (1 / 20):.4f}" if n <= 4 else ""
        print(f"  n={n:2d}  {growth(n, pi / 2):.4f}  {2 ** (n / 4):.4f}{extra}")
    g, n = 0.1, 3
    b = g * 2**n / 2 * sqrt(sqrt(8) * pi / 2**n) * 2**0.25
    print(f"g={g} n={n} b_max={b:.4f} (beta_R/beta_B = sqrt 2)")
    for ratio in (1, 1 / 2, 1 / 8):
        print(f"ratio={ratio}  Parseval bound {(2 / (g * g * ratio)) ** 2:.2e}")
        last = None
        for N in (1, 2, 3, 4, 5, 6, 7, 10, 15, 20, 30, 40, 60, 80, 100, 120, 150, 180, 200, 220, 250, 300):
            v, c = classes(N, n, b)
            K = c[2 * v / (g * g) >= ratio].sum()
            slope = "" if last is None or K == 0 or last[1] == 0 else \
                f"{log(K / last[1]) / log(N / last[0]):6.2f}"
            print(f"  N={N:4d}  kept={K:12.0f}  local exponent {slope}")
            last = (N, K)
