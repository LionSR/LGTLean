"""Weak-coupling saddle points of the simplicial chiral models (hep-lat/9609003, eq. simpl-SP at r = 0)
by Newton's method, against 1/(beta d) = 2 J - J^2 + N^-2 sum 1/z_i^2."""
import numpy as np


def residual(z, d, beta):
    n = len(z)
    x = z * z
    den = x[:, None] - x[None, :] + np.eye(n)
    k = ((4 - d) * z[:, None] + d * z[None, :]) / den
    np.fill_diagonal(k, 0)
    return z / (2 * beta) - d - k.sum(1) / n


def solve(n, d, beta):
    center = beta * d * (1 + np.sqrt(1 - 1 / (beta * d)))
    z = center + np.sqrt(8 * beta) * np.cos(np.pi * (np.arange(n) + 0.5) / n)[::-1] * 0.8
    z = np.maximum(z, 0.05 * center + 0.01 * np.arange(n))
    f = residual(z, d, beta)
    for _ in range(4000):
        jac = np.empty((n, n))
        for i in range(n):
            e = np.zeros(n)
            e[i] = 1e-6
            jac[:, i] = (residual(z + e, d, beta) - residual(z - e, d, beta)) / 2e-6
        step, t = np.linalg.solve(jac, f), 1.0
        while t > 1e-9:
            new = z - t * step
            if new[0] > 0 and (np.diff(new) > 0).all():
                g = residual(new, d, beta)
                if np.abs(g).max() < np.abs(f).max():
                    break
            t /= 2
        else:
            return None
        z, f = new, g
        if np.abs(f).max() < 1e-11:
            return z
    return None


for d in (2, 3, 4, 5, 6, 10):
    for bd in (1.3, 1.6, 3.0):
        for n in (6, 20):
            z = solve(n, d, bd / d)
            if z is None:
                print(f"d={d} beta d={bd} N={n}: no convergence")
                continue
            j, s = (1 / z).mean(), (1 / z**2).sum() / n**2
            assert abs(2 * j - j * j + s - 1 / bd) < 1e-8, (d, bd, n)
            if n == 20:
                print(f"d={d} beta d={bd} N=20: J={j:.5f}, 1-sqrt(1-1/(beta d))={1-np.sqrt(1-1/bd):.5f}")
