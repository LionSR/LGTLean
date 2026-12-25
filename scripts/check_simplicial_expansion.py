"""The 1/d expansion of the simplicial chiral models at criticality (hep-lat/9609003, after
beta_c d = 1): the fixed point over the integers of the system for the centre, the width and the
moments of the density, against Newton solutions of the integral equation. That the coefficients are
integers to all orders is proved in LGTLean/Examples/OneLink/SimplicialExpansion.lean.
Prints the coefficients of (a_c + b_c)/2 and a_c b_c, which the source found to be integers through
order 8."""
import sys
from math import comb

import numpy as np

M = int(sys.argv[1]) if len(sys.argv) > 1 else 16  # orders 0, ..., M - 1


def mul(f, g):
    h = [0] * M
    for i, x in enumerate(f):
        if x:
            for j in range(M - i):
                h[i + j] += x * g[j]
    return h


def add(*fs):
    return [sum(t) for t in zip(*fs)]


def scale(k, f):
    return [k * x for x in f]


def powers(f, n):
    out = [[1] + [0] * (M - 1)]
    for _ in range(n):
        out.append(mul(out[-1], f))
    return out


def gsum(f):
    """sum over p of g^p f(p)."""
    h = [0] * M
    for p in range(M):
        for n, x in enumerate(f(p)[:M - p]):
            h[n + p] += x
    return h


def inverse(f):
    assert f[0] == 1
    delta = powers([-x for x in f[1:]] + [0], M)
    return gsum(lambda k: delta[k])


def half(k):
    """Half the central binomial coefficient, k >= 1."""
    return comb(2 * k - 1, k)


CAT = [comb(2 * i, i) // (i + 1) for i in range(M + 2)]
K = 2 * M + 2


def step(e, nu, p_old):
    w = powers(inverse([1] + e[:-1]), 2 * K + 4)

    def coeff_h(j):
        def term(k):
            return scale((-1) ** (k + j) * comb(k + j, j), mul(nu[k], w[k + j + 1]))
        h = gsum(lambda p: term(0) if p == 0 else add(term(2 * p - 1), term(2 * p)))
        h = add(h, scale(-2, [0] + h[:-1]))
        return add(h, [2 * (j == 1)] + [0] * (M - 1))
    h = {j: coeff_h(j) for j in range(1, 2 * M + 2)}
    old = powers(p_old, M)
    p = inverse(gsum(lambda j: scale(half(j + 1), mul(h[2 * j + 1], old[j]))))
    pw = powers(p, M + 3)
    beta = [gsum(lambda j: scale(half(j + l + 1), mul(h[2 * j + 1], pw[j]))) for l in range(M + 2)]
    alpha = [None] + [gsum(lambda j: scale(half(j + 1 + l) - 2 * half(l) * half(j + 1),
                                           mul(h[2 * j + 2], pw[j]))) for l in range(1, M + 3)]
    new = [[1] + [0] * (M - 1)]
    for n in range(1, K + 1):
        m = n // 2
        if n % 2 == 0:
            s = add(beta[m], *(scale(-2 * CAT[i], beta[m - 1 - i]) for i in range(m)))
            new.append(mul(pw[m + 1], s))
        else:
            s = add(alpha[m + 1], *(scale(-2 * CAT[i], alpha[m - i]) for i in range(m)))
            new.append(mul(pw[m + 2], s))
    e = gsum(lambda p: add(scale(-2 * 4**p, mul(new[2 * p + 1], w[2 * p + 1])),
                           scale(4 * 4**p, mul(new[2 * p + 2], w[2 * p + 2]))))
    return e, new, p


e, nu, p = [0] * M, [[1] + [0] * (M - 1)] + [[0] * M for _ in range(K)], [0] * M
for _ in range(3 * M):
    old = (e, nu, p)
    e, nu, p = step(e, nu, p)
    if (e, nu, p) == old:
        break
else:
    raise RuntimeError("no fixed point")
c = [1] + e[:-1]
ab = add(mul(c, c), scale(-16, [0] + p[:-1]))
print("(a+b)/2:", c)
print("a b    :", ab)
assert c[:9] == [1, 2, 2, 0, -6, -20, -48, -92, -118]

# the integral equation at d = 200 by Gauss-Chebyshev quadrature: rho = sqrt((b-z)(z-a)) phi(z) / pi
d, n = 200.0, 60
th = np.pi * np.arange(1, n + 1) / (n + 1)
wt, pt = np.pi / (n + 1) * np.sin(th) ** 2, np.cos(th)
sc = np.cos(np.pi * (np.arange(n + 1) + 0.5) / (n + 1))  # collocation points


def system(v):
    phi, mid, wid = v[:n], v[n], v[n + 1]
    z, y = mid + wid * pt, mid + wid * sc
    kern = 2 / (y[:, None] - z[None, :]) - (d - 2) / (y[:, None] + z[None, :])
    return np.append(d * (y / 2 - 1) - (kern * wt * phi).sum(1), (wt * phi).sum() - 1)


v = np.append(np.full(n, 2 / np.pi), [1 + 2 / d, 4 / np.sqrt(d)])
for _ in range(60):
    f = system(v)
    jac = np.array([(system(v + 1e-7 * u) - f) / 1e-7 for u in np.eye(n + 2)]).T
    v = v - np.linalg.lstsq(jac, f, rcond=None)[0]
mid, wid = v[n], v[n + 1]
print(f"d = 200: (a+b)/2 = {mid:.9f} against {sum(x / d**i for i, x in enumerate(c)):.9f}, "
      f"ab = {mid**2 - wid**2:.9f} against {sum(x / d**i for i, x in enumerate(ab)):.9f}")
assert abs(mid - sum(x / d**i for i, x in enumerate(c))) < 1e-5
