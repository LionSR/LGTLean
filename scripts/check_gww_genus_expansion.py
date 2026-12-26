"""The gapped-phase genus expansion of W_1 = <Tr U>/N in the Gross-Witten-Wadia model, against the form
of arXiv:1707.09625, Eq. (3.43): the coefficient of N^{-2p}, p >= 2, is (g-1)^{2-3p} times a polynomial
in g of degree at most p-2. Method: alpha_n = E_n/D_n, xi = n/x, h = 1/x, alpha^2 = sum h^{2p} b_p(xi)
from discrete Painleve II, b_p = xi q_p(xi)/(xi-1)^{3p-1}, and d/dx (x <Tr U>) = x (1 - alpha_N^2).
The exact identities, <Tr U> = (x/2) (1 - alpha_N^2) (1 + alpha_{N+1} alpha_{N-1}) among them, are
checked first."""
import sympy as sp
from mpmath import besseli, det, diff, matrix, mp, mpf

mp.dps = 40


def dets(n, x):
    v = [besseli(k, x) for k in range(n + 2)]
    return [det(matrix([[v[abs(i - j + s)] for j in range(n)] for i in range(n)])) if n else mpf(1)
            for s in (0, 1)]


for n, x in ((2, mpf("1.7")), (4, mpf(9))):
    a = [(lambda t: t[1] / t[0])(dets(m, x)) for m in (n - 1, n, n + 1)]
    trace = diff(lambda y: mp.log(dets(n, y)[0]), x)
    curl = diff(lambda y: y * diff(lambda u: mp.log(dets(n, u)[0]), y), x)
    assert abs(curl - x * (1 - a[1] ** 2)) < 1e-12
    assert abs((1 - a[1] ** 2) * (a[2] + a[0]) - 2 * n / x * a[1]) < 1e-20
    assert abs(trace - x / 2 * (1 - a[1] ** 2) * (1 + a[2] * a[0])) < 1e-15

P = 5
s, xi, g, A = sp.symbols("s xi g A")


def even(f, k):
    for _ in range(2 * k):
        f = sp.cancel(-sp.diff(f, s) / (2 * s))
    return f / sp.factorial(2 * k)


a = [s]
for p in range(1, P + 1):
    al = a + [A]
    shifts = [2 * sum(even(a[q], r - q) if q < p else (A if r == q else 0) for q in range(r + 1))
              for r in range(p + 1)]
    one = [sp.Integer(r == 0) - sum(al[i] * al[r - i] for i in range(r + 1)) for r in range(p + 1)]
    eq = sp.expand(sum(one[i] * shifts[p - i] for i in range(p + 1)) - 2 * (1 - s**2) * A)
    a.append(sp.factor(-eq.subs(A, 0) / eq.coeff(A, 1)))
for p in range(2, P + 1):
    b = sp.cancel(sum(a[i] * a[p - i] for i in range(p + 1)))
    b = sp.factor(b.subs(s, sp.sqrt(1 - xi)))
    q = sp.cancel(b * (xi - 1) ** (3 * p - 1) / xi)
    assert q.is_polynomial(xi) and sp.degree(q, xi) <= p - 1
    prim = sp.integrate(sp.apart(sp.cancel(xi ** (2 * p - 3) * b), xi), xi)
    prim = sp.cancel(sp.together(prim - prim.subs(xi, 0)))
    w = sp.factor(sp.cancel((xi * prim).subs(xi, 1 / g)))
    c = sp.cancel(w * (g - 1) ** (3 * p - 2))
    assert c.is_polynomial(g) and sp.degree(c, g) <= p - 2
    print(f"p={p}: W_1 coefficient {w}")

# W_3 and <Tr U Tr U^2>_c: the series of LGTLean/Examples/OneLink/GenusLoops.lean against the terms
# printed in the source for p = 0, 1, 2, 3. Series in h: lists of coefficients of h^m, m <= M.
M = 6
al = [a[m // 2] if m % 2 == 0 else sp.Integer(0) for m in range(M + 1)]


def dxi(f):
    return -sp.diff(f, s) / (2 * s)


def shift(f, c):
    out = []
    for m in range(M + 1):
        t = 0
        for j in range(m + 1):
            d = f[m - j]
            for _ in range(j):
                d = dxi(d)
            t += sp.Rational(c**j, sp.factorial(j)) * d
        out.append(sp.expand(t))
    return out


def mul(f, k):
    return [sp.expand(sum(f[i] * k[m - i] for i in range(m + 1))) for m in range(M + 1)]


def const(c):
    return [sp.expand(c)] + [sp.Integer(0)] * M


def lin(*ts):
    return [sp.expand(sum(c * f[m] for c, f in ts)) for m in range(M + 1)]


sq, e = mul(al, al), const(1)
Y = mul(lin((1, e), (-1, sq)), lin((1, e), (1, mul(shift(al, 1), shift(al, -1)))))
h2 = [sp.Integer(m == 2) for m in range(M + 1)]
Y3 = lin((1, mul(lin((1, e), (-1, Y)), lin((1, Y), (-1, const(4 * (1 - s**2) ** 2))))),
         (-4, mul(h2, lin((1, e), (-1, sq), (-1, Y)))))
V = lin((2, e), (-1, sq), (-2, Y))
w3 = [(g - 1)**2 * (2*g - 5) / (2*g**3), (15*g**2 - 28*g + 10) / (8*(g - 1)*g**3),
      -3*(35*g**3 - 96*g**2 + 90*g - 20) / (128*(g - 1)**4*g**3),
      -27*(35*g**3 - 85*g**2 + 62*g + 30) / (1024*(g - 1)**7*g**2)]
w12 = [-2*(g - 2)*(g - 1) / g**3, (4 - 5*g) / (4*(g - 1)**2*g**3),
       -9*(7*g - 3) / (64*(g - 1)**5*g**2), -27*(75*g**2 + 40*g - 17) / (512*(g - 1)**8*g**2)]
for p in range(4):
    c3 = (g ** (1 - 2 * p) / 2 * Y3[2 * p]).subs(s, sp.sqrt(1 - 1 / g))
    c12 = (-2 * g ** (-2 * p - 1) * V[2 * p]).subs(s, sp.sqrt(1 - 1 / g))
    assert sp.simplify(c3 - w3[p]) == 0 and sp.simplify(c12 - w12[p]) == 0
    print(f"p={p}: W_3 and W_(1,2) agree with the source")
