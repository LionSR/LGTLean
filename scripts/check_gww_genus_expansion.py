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
