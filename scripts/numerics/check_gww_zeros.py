"""Zeros of the U(N) one-plaquette partition function Z_N(x) = det I_{j-k}(x) (hep-lat/9307016, Eq.
eq:BessDet and Table tab:Bess_zeros; 2604.00095, Sec. on complex coupling), against two claims:
(A) at x = N t every zero has kapteyn(t) > 1, kapteyn(t) = |t exp(s)/(1+s)|, s = sqrt(1-t^2);
(B) for even N no zero is purely imaginary. Zeros are found by Newton's method from a grid."""
from mpmath import besseli, besselj, det, exp, findroot, matrix, mp, mpc, mpf, sqrt


def toeplitz(f, n):
    return det(matrix([[f(i - j) for j in range(n)] for i in range(n)]))


def z(n, x):
    v = [besseli(k, x) for k in range(n)]
    return toeplitz(lambda k: v[abs(k)], n)


def kapteyn(t):
    s = sqrt(1 - t * t)
    return abs(t * exp(s) / (1 + s))


TABLE = {1: (0, 2.404825), 2: (.639801, 1.490191), 3: (.810578, 1.130558), 4: (.883926, .930444)}
for n, (a, b) in TABLE.items():
    assert abs(findroot(lambda x: z(n, x), mpc(a, b) * n) / n - mpc(a, b)) < 2e-6
for n in (4, 6, 10):
    mp.dps, found = 30 + n, []
    for i in range(11):
        for j in range(1, 13):
            try:
                r = findroot(lambda x: z(n, x) * exp(-x * x / 4), mpc(i, j) / 10 * n,
                             tol=1e-12, maxsteps=25) / n
            except (ValueError, ZeroDivisionError):
                continue
            if abs(r) < 1.6 and all(abs(r - q) > 1e-6 for q in found):
                found.append(r)
    low = min(kapteyn(r) for r in found)
    assert low > 1
    print(f"N={n}: {len(found)} zeros with |t| < 1.6, least value of kapteyn: {mp.nstr(low, 6)}")
for n in range(1, 9):
    vals = []
    for k in range(1, 400):
        v = [besselj(m, mpf(k) / 10) for m in range(n)]
        vals.append(toeplitz(lambda m: v[m] if m >= 0 else (-1) ** m * v[-m], n))
    changes = sum(a * b < 0 for a, b in zip(vals, vals[1:]))
    assert n % 2 or min(vals) > 0
    print(f"N={n}: {changes} sign changes of Z_N(iy) for 0 < y < 40")
