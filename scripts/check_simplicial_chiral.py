"""Direct minimization of the effective action S_d of the simplicial chiral models (hep-th/9508015,
eqs. seff and fxi): the phase of the minimizer against beta d = 1, and J = 1 - sqrt(1 - 1/(beta d))
in the weak phase. The action is minimized without use of the phase it ends in."""
import numpy as np


def r_of(x):
    """The parameter r: zero in the weak phase, else the solution of J(r) = 1."""
    j = lambda r: np.mean(1 / np.sqrt(r + x))
    if x.min() > 0 and j(0.0) <= 1:
        return 0.0
    lo, hi = 0.0, 4.0
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if j(mid) > 1 else (lo, mid)
    return (lo + hi) / 2


def action(x, beta, d):
    n, r = len(x), r_of(x)
    s = np.sqrt(r + x)
    f = s.mean() - np.log((s[:, None] + s[None, :]) / 2).sum() / (2 * n * n) - r / 4 - 0.75
    diff = np.abs(x[:, None] - x[None, :]) + np.eye(n)
    return n * x.sum() / (4 * beta) - n * n * d * f - np.log(diff).sum() + n * n * beta * d


def gradient(x, beta, d):
    """dF/dr vanishes in the strong phase and r is constant in the weak phase."""
    n, s = len(x), np.sqrt(r_of(x) + x)
    df = 1 / (2 * n * s) - (1 / (2 * s) * (1 / (s[:, None] + s[None, :])).sum(1)) / (n * n)
    diff = x[:, None] - x[None, :] + np.eye(n)
    inv = 1 / diff - np.eye(n)
    return n / (4 * beta) - n * n * d * df - 2 * inv.sum(1)


def minimize(n, beta, d, start):
    """Projected Newton steps with a numerical Hessian and backtracking."""
    x = start.copy()
    for _ in range(300):
        g = gradient(x, beta, d)
        free = ~((x <= 1e-13) & (g > 0))
        idx = np.flatnonzero(free)
        if np.abs(g[free]).max() < 1e-7:
            break
        hess = np.empty((len(idx), len(idx)))
        for a, i in enumerate(idx):
            e = np.zeros(n)
            e[i] = 1e-6 * max(1e-3, x[i])
            hess[:, a] = ((gradient(x + e, beta, d) - g) / e[i])[idx]
        w, v = np.linalg.eigh((hess + hess.T) / 2)
        step = np.zeros(n)
        step[idx] = v @ ((v.T @ g[idx]) / np.maximum(np.abs(w), 1e-6))
        t, s0 = 1.0, action(x, beta, d)
        while t > 1e-14:
            new = np.maximum(x - t * step, 0)
            if (np.diff(np.sort(new)) > 0).all() and action(new, beta, d) < s0:
                break
            t /= 2
        else:
            break
        x = new
    return x


for d in (1.5, 3, 5, 8):
    for bd in (0.7, 0.9, 0.97, 1.03, 1.1, 1.5):
        n, beta = 5, bd / d
        grid = np.arange(n, dtype=float)
        starts = [0.05 * grid, 0.5 + grid, 3 + 2 * grid, 0.3 * grid]
        x = min((minimize(n, beta, d, s) for s in starts), key=lambda y: action(y, beta, d))
        r = r_of(x)
        assert (r > 0) == (bd < 1), (d, bd, r)
        if bd > 1:
            j = np.mean(1 / np.sqrt(x))
            assert abs(j - (1 - np.sqrt(1 - 1 / bd))) < 1e-5, (d, bd, j)
print("N = 5: strong phase for beta d < 1, weak phase with J = 1 - sqrt(1 - 1/(beta d)) for beta d > 1")
