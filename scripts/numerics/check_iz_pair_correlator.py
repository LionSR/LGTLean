"""The character expansion proposed in arXiv:2612.07961, Eqs. (master201), (master301), for the pair
correlator int dU U_ij (U^+)_ji exp(Tr X U Y U^+) over U(N), X = diag(x), Y = diag(y):
  sum_lambda sum_{mu = lambda - box} d_lambda^2 / (s_lambda(1^N) d_mu) P_{lambda,mu}(x) P_{lambda,mu}(y),
d_lambda = f^lambda / n!, P_{lambda,mu} the component of d s_lambda / d x_i with eigenvalue the content of
the removed box for J_1 = x_1 d_1 + sum_a x_a / (x_1 - x_a) (1 - P_{1a}).
Exact comparison, degree by degree, with Weingarten calculus at rational points. The case
lambda = (3,2,1), N = 3, with three removable boxes is not among the examples of the source."""
import sys
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import permutations
from math import factorial

import sympy as sp


def parts(n, m=None):
    m = n if m is None else m
    if n == 0:
        yield ()
    for k in range(min(n, m), 0, -1):
        for r in parts(n - k, k):
            yield (k, *r)


@lru_cache(None)
def chi(lam, rho):
    """Murnaghan-Nakayama by beta numbers."""
    if not rho:
        return 1
    r, L, tot = rho[0], len(lam), 0
    beta = [lam[i] + L - 1 - i for i in range(L)]
    for i, b in enumerate(beta):
        c = b - r
        if c >= 0 and c not in beta:
            sgn = (-1) ** sum(c < z < b for z in beta)
            nb = sorted(beta[:i] + beta[i + 1:] + [c], reverse=True)
            new = tuple(v for v in (nb[j] - (L - 1 - j) for j in range(L)) if v)
            tot += sgn * chi(new, rho[1:])
    return tot


def dim(lam):
    return chi(lam, (1,) * sum(lam))


def dim_gl(lam, N):
    v = Fr(dim(lam), factorial(sum(lam)))
    for i, row in enumerate(lam):
        for j in range(row):
            v *= N + j - i
    return v


def cycles(p):
    seen, out = set(), []
    for i in range(len(p)):
        if i not in seen:
            k, j = 0, i
            while j not in seen:
                seen.add(j)
                j, k = p[j], k + 1
            out.append(k)
    return out[0], tuple(sorted(out[1:], reverse=True)), tuple(sorted(out, reverse=True))


def exact(N, n, x, y):
    """The part of degree n-1 in x and in y at i = j = 1."""
    perms = list(permutations(range(n)))
    wg = {rho: sum(Fr(dim(l) ** 2 * chi(l, rho)) / dim_gl(l, N) for l in parts(n) if len(l) <= N)
          / factorial(n) ** 2 for rho in parts(n)}
    p = lambda z, k: sum(v ** k for v in z)

    def f(z, c):
        v = z[0] ** (c[0] - 1)
        for k in c[1]:
            v *= p(z, k)
        return v
    cyc = {s: cycles(s) for s in perms}
    val = {c[:2]: (f(x, c), f(y, c)) for c in cyc.values()}
    # by invariance under conjugation by S_{n-1}: one tau for each class, with its multiplicity
    classes = {}
    for t in perms:
        classes.setdefault(cyc[t][:2], []).append(t)
    tot = Fr(0)
    for key, ts in classes.items():
        t = ts[0]
        inner = sum(wg[cyc[tuple(s[t[i]] for i in range(n))][2]] * val[cyc[s][:2]][1] for s in perms)
        tot += len(ts) * val[key][0] * inner
    return tot / factorial(n - 1)


def schur(lam, X):
    N = len(X)
    l = list(lam) + [0] * (N - len(lam))
    num = sp.Matrix(N, N, lambda i, j: X[i] ** (l[j] + N - 1 - j)).det()
    den = sp.prod(X[i] - X[j] for i in range(N) for j in range(i + 1, N))
    return sp.expand(sp.cancel(num / den))


def J(F, X):
    out = X[0] * sp.diff(F, X[0])
    for a in X[1:]:
        G = F.subs({X[0]: a, a: X[0]}, simultaneous=True)
        out += a * sp.cancel((F - G) / (X[0] - a))
    return sp.expand(out)


def proposed(N, n, x, y):
    X, tot = sp.symbols(f"x1:{N + 1}"), Fr(0)
    for lam in parts(n):
        if len(lam) > N:
            continue
        ext = (*lam, 0)
        rem = [r for r in range(len(lam)) if lam[r] > ext[r + 1]]
        cont = {r: lam[r] - 1 - r for r in rem}
        F = sp.expand(sp.diff(schur(lam, X), X[0]))
        for r in rem:
            mu = tuple(v for v in (lam[k] - (k == r) for k in range(len(lam))) if v)
            P = F
            for q in rem:
                if q != r:
                    P = sp.expand((J(P, X) - cont[q] * P) / (cont[r] - cont[q]))
            assert sp.expand(J(P, X) - cont[r] * P) == 0
            e = [P.subs(dict(zip(X, z))) if X else P for z in (x, y)]
            e = [Fr(int(sp.Rational(v).p), int(sp.Rational(v).q)) for v in e]
            w = Fr(dim(lam), factorial(n)) ** 2 / dim_gl(lam, N) / Fr(dim(mu), factorial(n - 1))
            tot += w * e[0] * e[1]
    return tot


pts = {2: ((2, -3), (5, 1)), 3: ((2, -3, 7), (1, 4, -2)), 4: ((1, -2, 3, 5), (2, 7, -1, 3))}
nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 6
for N in (2, 3, 4):
    for n in range(1, nmax + 1 if N < 4 else min(nmax, 5) + 1):
        a, b = exact(N, n, *pts[N]), proposed(N, n, *pts[N])
        assert a == b, (N, n, a, b)
        print(f"N={N} |lambda|={n}: {a}")
