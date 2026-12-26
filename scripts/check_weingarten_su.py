"""Checks of the leading term of the SU(N) Weingarten function (arXiv:1812.06069, eq. WgSUN_asymp)
in exact arithmetic from the definition, eq. Wgn_SUN, for r = 0, 1, 2."""
from fractions import Fraction as F
from math import factorial, prod


def dim_sym(p):
    n, l = len(p), [x + len(p) - 1 - i for i, x in enumerate(p)]
    num = factorial(sum(p)) * prod(l[i] - l[j] for i in range(n) for j in range(i + 1, n))
    return F(num, prod(map(factorial, l)))


def dim_u(p):
    n = len(p)
    return prod(F(p[i] - p[j] + j - i, j - i) for i in range(n) for j in range(i + 1, n))


# partition -> values of the character at the identity and (r = 2) at the transposition
CHARS = {0: {(): (1,)}, 1: {(1,): (1,)}, 2: {(2,): (1, 1), (1, 1): (1, -1)}}


def wg(n, q, r, s):
    total = F(0)
    for p, chi in CHARS[r].items():
        lam = list(p) + [0] * (n - len(p))
        total += dim_sym(lam) * dim_sym([x + q for x in lam]) / dim_u(lam) * chi[s]
    return total / (factorial(r) * factorial(r + n * q))


for r in CHARS:
    for q in range(4):
        for s in range(2 if r == 2 else 1):
            for n in (4, 8, 16):
                w = n**r * wg(n, q, r, s)
                good = w * prod(F(factorial(n + j), factorial(j)) for j in range(q))
                printed = w * factorial(n) ** q
                assert abs(good - (s == 0)) <= F((r + 1) * (r + q + 1), n), (r, q, s, n)
                if s == 0 and n == 16:
                    print(f"r={r} q={q} N=16: corrected {float(good):.4f}, printed {float(printed):.3e}")
