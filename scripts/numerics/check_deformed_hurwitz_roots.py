"""Roots of the deformed monotone Hurwitz polynomials H_{g,n}(mu; t) at large g, arXiv:2308.04015, conjecture
"con:largeg" (TeX lines 945-951). From the one- and n-point character formula, connected part by set partitions.
Checked: the limit polynomial prod_{c=1}^{d-1} (d-1-c + c t), and the sign of the next term at its zeros,
(a - 2) (d - 2 + m_1), a = (d-1)/c, where m_1 is the number of parts equal to one.
The sign of the next term is claimed for every mu in an anonymous unrefereed preprint, Zenodo 24546686, which also
notes that the approach is not monotone from the start; the last lines check this for mu = (2,2), g = 0, 1.
Method: exact power series in h; H(sigma) = sum_lambda f^lambda chi^lambda(sigma) / d! prod_boxes
(1 - (1-t) h c) / (1 - h c), then Moebius inversion over the partitions of the set of cycles."""
from fractions import Fraction as Fr
from functools import lru_cache
from math import factorial

import sympy as sp

t, h = sp.symbols("t h")


def parts(n, m=None):
    m = n if m is None else m
    if n == 0:
        yield ()
    for k in range(min(n, m), 0, -1):
        for r in parts(n - k, k):
            yield (k, *r)


@lru_cache(None)
def chi(lam, rho):
    if not rho:
        return 1
    L, tot = len(lam), 0
    beta = [lam[i] + L - 1 - i for i in range(L)]
    for i, b in enumerate(beta):
        c = b - rho[0]
        if c >= 0 and c not in beta:
            nb = sorted(beta[:i] + beta[i + 1:] + [c], reverse=True)
            new = tuple(v for v in (nb[j] - (L - 1 - j) for j in range(L)) if v)
            tot += (-1) ** sum(c < z < b for z in beta) * chi(new, rho[1:])
    return tot


@lru_cache(None)
def disc(mu):
    d = sum(mu)
    out = 0
    for lam in parts(d):
        w = Fr(chi(lam, (1,) * d) * chi(lam, mu), factorial(d))
        if w:
            e = sp.Rational(w.numerator, w.denominator)
            for i, row in enumerate(lam):
                for j in range(row):
                    e *= (1 - (1 - t) * h * (j - i)) / (1 - h * (j - i))
            out += e
    return sp.together(out)


def setparts(s):
    if not s:
        yield []
        return
    for p in setparts(s[1:]):
        yield [[s[0]]] + p
        for i in range(len(p)):
            yield p[:i] + [[s[0]] + p[i]] + p[i + 1:]


def conn(mu):
    tot = 0
    for p in setparts(list(range(len(mu)))):
        e = sp.Integer((-1) ** (len(p) - 1) * factorial(len(p) - 1))
        for b in p:
            e *= disc(tuple(sorted((mu[i] for i in b), reverse=True)))
        tot += e
    return tot


def coeffs(mu, rmax):
    num, den = sp.fraction(sp.cancel(sp.together(conn(mu))))
    num, den = sp.Poly(num, h).all_coeffs()[::-1], sp.Poly(den, h).all_coeffs()[::-1]
    out = []
    for r in range(rmax + 1):
        v = num[r] if r < len(num) else 0
        v -= sum(den[k] * out[r - k] for k in range(1, min(r, len(den) - 1) + 1))
        out.append(sp.expand(v / den[0]))
    return out


for mu in ((4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1), (5,), (3, 2), (2, 2, 1), (6,), (4, 1, 1), (2, 2, 2)):
    d, n = sum(mu), len(mu)
    m1 = mu.count(1)
    G = 16
    cs = coeffs(mu, d + 2 * G - 2 + n)
    prev = None
    for g in range(8, G + 1):
        p = sp.Poly(cs[d + 2 * g - 2 + n], t)
        assert p.degree() == d - 1
        rts = sorted(sp.Poly(p, t).nroots(n=30, maxsteps=500), key=lambda z: sp.re(z))
        assert all(abs(sp.im(z)) < 1e-20 for z in rts)
        lim = [-sp.Rational(d - 1 - c, c) for c in range(1, d)]
        dev = [sp.re(z) - l for z, l in zip(rts, lim)]
        for e, l, q in zip(dev, lim, prev or dev):
            if l < -1:
                assert e < 0 and abs(e) <= abs(q)
            elif -1 < l < 0:
                assert e > 0 and abs(e) <= abs(q)
            else:
                assert abs(e) < 1e-20
        prev = dev
    # the coefficient of the next exponential, at the zeros of the limit polynomial
    r = d + 2 * G - 2 + n
    for c in range(1, d - 1):
        a = sp.Rational(d - 1, c)
        val = [cs[k].subs(t, 1 - a) for k in (r - 2, r)]
        s = (a - 2) * (d - 2 + m1)
        N = sp.prod([1 - a * sp.Rational(b, d - 2) for b in range(d - 1)])
        D = sp.prod([1 - sp.Rational(b, d - 2) for b in range(d - 2)])
        pred = 2 * s * N / D / factorial(d) * sp.Integer(d - 2) ** r
        if a == 2:
            assert val[1] == 0
        else:
            assert abs(val[1] / pred - 1) < 0.05, (mu, c, sp.N(val[1] / pred))
    print(mu, "limit, monotonicity and next term checked; deviations at g =", G, [sp.N(e, 5) for e in dev])

cs = coeffs((2, 2), 6)
assert sp.expand(cs[4] - cs[4].coeff(t, 1) * t * (t + 2) * (2 * t + 1) / 2) == 0
assert sp.expand(cs[6] - cs[6].coeff(t, 1) * t * (25 * t**2 + 64 * t + 25) / 25) == 0
print("(2,2): the zero at g = 0 is the limit -2; at g = 1 it is", sp.N((-32 - sp.sqrt(399)) / 25, 8))
