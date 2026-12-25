"""Weak-coupling critical configurations of the simplicial chiral models, beta d = 1 and J = 1, by
Newton's method: the width r = z_1^2 of the coexistence interval, against r <= 1/N for d <= 4
and the lower bound uniform in N for large d."""
import numpy as np


def equations(z, d):
    n = len(z)
    diff, add = z[:, None] - z[None, :] + np.eye(n), z[:, None] + z[None, :]
    pair = 2 / diff + 2 / add
    np.fill_diagonal(pair, 0)
    return d * z / 2 - (d / z[None, :] - d / add + pair).sum(1) / n


def jacobian(z, d):
    n = len(z)
    diff, add = z[:, None] - z[None, :] + np.eye(n), z[:, None] + z[None, :]
    m = (d / z[None, :] ** 2 - d / add**2 - 2 / diff**2 + 2 / add**2) / n
    off = 1 - np.eye(n)
    diag = d / 2 - (d / add**2 - (2 / diff**2 + 2 / add**2) * off).sum(1) / n
    np.fill_diagonal(m, diag + (d / z**2 - d / (2 * z) ** 2) / n)
    return m


def solve(n, d):
    for scale in (1.0, 0.6, 0.3):
        c = np.cos(np.pi * (np.arange(n) + 0.5) / n)[::-1]
        z = np.maximum(1 + min(0.95, 3 / np.sqrt(d)) * scale * c, 0.01) + 1e-4 * np.arange(n)
        f = equations(z, d)
        for _ in range(3000):
            step, t = np.linalg.solve(jacobian(z, d), f), 1.0
            while t > 1e-13:
                new = z - t * step
                if new[0] > 0 and (np.diff(new) > 0).all():
                    g = equations(new, d)
                    if np.linalg.norm(g) < np.linalg.norm(f):
                        break
                t /= 2
            else:
                break
            z, f = new, g
        if np.linalg.norm(f) < 1e-8:
            return z
    raise RuntimeError((n, d))


for d in (1, 2, 3, 4, 4.5, 5, 6, 8, 12, 30):
    row = []
    for n in (5, 10, 20, 40, 80, 160):
        z = solve(n, d)
        assert abs((1 / z).mean() - 1) < 1e-6
        assert d > 4 or z[0] ** 2 <= 1 / n
        row.append(f"{z[0]**2:.5f}")
    print(f"d={d}: r for N = 5, 10, ..., 160:", " ".join(row))

# the lower bound of SimplicialFirstOrder.lean, for large d
for d in (4000, 20000, 200000):
    row = []
    for n in (5, 20, 80):
        z = solve(n, d)
        s = np.linspace(0.01, 0.99, 99)
        bound = (s**2 - 320 * (1 + s) / (d * (1 - s))).max()
        assert z[0] ** 2 >= max(bound, 0.01)
        row.append(f"{z[0]**2:.4f}")
    print(f"d={d}: r for N = 5, 20, 80:", " ".join(row), f"against the bound {bound:.4f}")

# the main inequality of SimplicialGap.lean, for decreasing functions psi of w = z^2
for d in (4.5, 6, 20):
    for n in (5, 40):
        z = solve(n, d)
        w = z**2
        assert (1 / w).mean() <= d / (d - 4)
        low = np.minimum(z[:, None], z[None])
        kern = d / 2 * low / (z[:, None] + z[None]) + 2 * low**2 / (
            abs(w[:, None] - w[None]) + np.eye(n))
        for psi in (-np.log(w), 1.0 * (w < np.median(w)), w**-2.0):
            jump = abs(psi[:, None] - psi[None]) / (w[:, None] * w[None])
            assert (d - 4) / 4 * jump.sum() <= (jump * kern).sum()
print("the main inequality holds at the solutions tested")
