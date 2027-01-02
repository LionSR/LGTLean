#!/usr/bin/env python3
"""Protection of the Z2 gauge symmetry by local pseudogenerators with a noncompliant sequence.

The model is that of arXiv:2108.02203v2: H0 + lam H1 + V sum_j c_j (W_j - 1) on an open chain of L
sites with N bosons, c_j = (6 (-1)^j + 5) / 11, J = 1, h = 0.54, and tau^x_{0,1} = s0 fixed. For all
states in the target sector G_j = 1 the script computes the violation 1 - sum_j <G_j> / L, averaged
over infinite time, by exact diagonalization: its maximum over all states and over product states.

For the dimer state of `LGT.Z2Pseudogenerator.exists_le_violation` it checks the two eigenvectors and
the amplitude of second order for random parameters, and computes the largest violation in time in the
effective model of second order on the level zero of the protection, for V = 10^5.

The coefficients alpha_j are those used in the source for chi = 1.84, normalized to the sum one.
Nothing in the proofs depends on this script. It needs numpy and runs in about a minute.
"""
import itertools

import numpy as np

ALPHA = (0.5110421, -0.4953434, 0.7695617, 0.2147396)


def flip(s, l):
    return s[:l] + (-s[l],) + s[l + 1:]


def model(L, N, h=0.54, a=ALPHA, s0=1):
    """Configurations, H0, H1, the eigenvalues of G_j, and those of sum_j c_j (W_j - 1)."""
    conf = [(n, s) for n in itertools.product((0, 1), repeat=L) if sum(n) == N
            for s in itertools.product((1, -1), repeat=L)]
    ix = {k: i for i, k in enumerate(conf)}
    h0, h1 = np.zeros((len(conf),) * 2), np.zeros((len(conf),) * 2)
    g, w = np.zeros((len(conf), L)), np.zeros((len(conf), L))
    for (n, s), i in ix.items():
        h0[i, i] -= h * sum(s)
        for j in range(L):
            x = (s0 if j == 0 else s[j - 1]) * s[j]
            g[i, j], w[i, j] = (-1) ** n[j] * x, x + 2 * n[j]
        for l in range(L - 1):
            if n[l] != n[l + 1]:
                m = n[:l] + (n[l + 1], n[l]) + n[l + 2:]
                sg = 1 if n[l + 1] else -1
                h0[ix[m, flip(s, l)], i] += 1
                h1[ix[m, s], i] += (a[0] + a[1]) * s[l] / 2
                h1[ix[m, flip(s, l)], i] += sg * (a[0] - a[1]) * s[l] / 2
            h1[ix[n, flip(s, l)], i] += a[2] * n[l] - a[3] * n[l + 1]
    c = np.array([(6 * (-1) ** (j + 1) + 5) / 11 for j in range(L)])
    return conf, h0, h1, g, (w - 1) @ c


def infinite_time(L, N, lam, V, s0):
    conf, h0, h1, g, d = model(L, N, s0=s0)
    target = np.where((g == 1).all(1))[0]
    e, u = np.linalg.eigh(h0 + lam * h1 + V * np.diag(d))
    m = u.T @ ((1 - g.mean(1))[:, None] * u)
    cut = np.r_[0, np.where(np.diff(e) > 1e-9)[0] + 1, len(e)]
    k = np.zeros_like(m)
    for a, b in zip(cut[:-1], cut[1:]):
        k[a:b, a:b] = m[a:b, a:b]
    r = u[target] @ k @ u[target].T
    return np.linalg.eigvalsh(r)[-1], r.diagonal().max(), conf[target[r.diagonal().argmax()]]


def dimer_states(conf, L, r, s0=1):
    """The dimer state and the state with G_1 = G_3 = -1, not normalized."""
    ix, psi, phi = {k: i for i, k in enumerate(conf)}, np.zeros(len(conf)), np.zeros(len(conf))
    for (n, s), i in ix.items():
        p = (s0,) + s
        if s[-1] == 1 and all((p[j] == 1 or p[j + 1] == 1) and n[j] == (p[j] != p[j + 1])
                              for j in range(L)):
            psi[i] = np.prod([(-r) ** j for j in range(L) if s[j] == -1])
    for (n, s), i in ix.items():
        if s[0] == 1 and s[1] == -1 and n[2] == 0:
            phi[i] = psi[ix[n, (-1, 1) + s[2:]]]
    return psi, phi


def split(h0, h1, lam, d):
    """The part on the level zero, the coupling to the other levels and their values."""
    zero = np.abs(d) < 1e-9
    m = h0 + lam * h1
    return zero, m[np.ix_(zero, zero)], m[np.ix_(~zero, zero)], d[~zero]


def ratio(a, lam):
    x = lam * (a[0] - a[1]) / 2
    return (1 - x) / (1 + x)


def check_dimers():
    rng = np.random.default_rng(1)
    print("dimer state, random coefficients: residuals of the eigenvectors, amplitude - formula")
    for L, N in ((3, 2), (4, 2), (5, 2), (5, 4), (6, 4), (7, 6)):
        a, h, lam = rng.normal(size=4), rng.normal(), 0.37
        conf, h0, h1, _, d = model(L, N, h, a)
        r = ratio(a, lam)
        psi, phi = dimer_states(conf, L, r)
        zero, b, e, dv = split(h0, h1, lam, d)
        x, y = psi[zero], phi[zero]
        amp = -(e @ y) @ ((e @ x) / dv)
        k = 44 * a[2] * (a[2] - a[3]) - 5 * (a[0] + a[1]) ** 2 * r
        print(f"L={L} N={N}: {abs(b @ x + h * (L - N) * x).max():.0e} "
              f"{abs(b @ y + h * (L - N) * y).max():.0e} "
              f"{abs(amp + 11 / 480 * lam ** 2 * k * (y @ y)):.0e}")


def dimer_dynamics(L, N, lam=0.03, V=1e5):
    conf, h0, h1, g, d = model(L, N)
    keep = np.array([s[-1] == 1 for _, s in conf])  # the last link is conserved
    conf = [c for c, q in zip(conf, keep) if q]
    h0, h1, g, d = h0[np.ix_(keep, keep)], h1[np.ix_(keep, keep)], g[keep], d[keep]
    zero, b, e, dv = split(h0, h1, lam, d)
    psi = dimer_states(conf, L, ratio(ALPHA, lam))[0][zero]
    psi /= np.linalg.norm(psi)
    w, u = np.linalg.eigh(b - (e.T / dv) @ e / V)
    c = u.T @ psi
    big = np.abs(c) > 1e-9
    viol = (1 - g.mean(1))[zero]
    s = np.linspace(0, 200, 4001)
    # phases relative to the energy of the state, in units of the slow time
    ph = np.exp(-1j * np.outer(s * V / lam ** 2, w[big] - w[np.argmax(np.abs(c))]))
    v = (np.abs((ph * c[big]) @ u[:, big].T) ** 2) @ viol
    return v.max(), s[int(np.argmax(v))]


def main():
    print("violation averaged over infinite time, lam = 0.1")
    for L, N in ((3, 2), (4, 2), (5, 2), (6, 2), (6, 3)):
        for V in (100.0, 1000.0):
            for s0 in (1, -1):
                x, y, c = infinite_time(L, N, 0.1, V, s0)
                print(f"L={L} N={N} V={V:.0f} s0={s0:+d}: all states {x:.1e}, product states {y:.1e}"
                      + (f" {c}" if y > 1e-2 else ""))
    check_dimers()
    print("dimer state, lam = 0.03: largest violation for t <= 200 V / lam^2")
    for L, N in ((3, 2), (4, 2), (5, 2), (5, 4), (6, 2), (6, 4), (7, 4)):
        v, s = dimer_dynamics(L, N)
        print(f"L={L} N={N}: {v:.1e} at t = {s:.1f} V / lam^2")


if __name__ == "__main__":
    main()
