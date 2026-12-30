"""Two sites of the SU(N) Polyakov-loop model, exact moments, N = 2, 3, 4.

1. mu = 0: the bounds S(alpha + 2 b v)^2 exp(-2 N^2 b v^2) <= Z_2 <= Z_1^2.
2. mu != 0: Z_2 <= Z_1^2 coefficient by coefficient in (b, alpha e^mu, alpha e^-mu). This is an
   observation without proof.
3. mu != 0: the positivity int int (z1+z2)^p conj(z1+z2)^q |z1-z2|^(2k) >= 0, which would imply 2,
   is false."""
from fractions import Fraction
from functools import lru_cache
from math import comb, exp, factorial, log, prod


def partitions(r, n, largest=None):
    largest = r if largest is None else largest
    if n == 0:
        if r == 0:
            yield ()
        return
    for a in range(min(r, largest), -1, -1):
        if a * n < r:
            break
        for rest in partitions(r - a, n - 1, a):
            yield (a,) + rest


def dim(p):
    n = len(p)
    l = [p[i] + n - 1 - i for i in range(n)]
    num = factorial(sum(p)) * prod(l[i] - l[j] for i in range(n) for j in range(i + 1, n))
    return num // prod(map(factorial, l))


@lru_cache(None)
def moment(n, p, q):
    """int z^p conj(z)^q over SU(n), z the trace."""
    p, q = max(p, q), min(p, q)
    if (p - q) % n:
        return 0
    c = (p - q) // n
    return sum(dim(l) * dim(tuple(x + c for x in l)) for l in partitions(q, n))


def orders(n, m, p, q):
    """Coefficients of b^m (A z)^p (B conj z)^q in Z_2 and in Z_1^2."""
    z2 = z1 = Fraction(0)
    for k in range(m + 1):
        for i in range(p + 1):
            for j in range(q + 1):
                w = Fraction(1, factorial(k) * factorial(m - k) * factorial(i) * factorial(p - i)
                             * factorial(j) * factorial(q - j))
                z2 += w * moment(n, k + i, m - k + j) * moment(n, m - k + p - i, k + q - j)
                z1 += w * moment(n, k + i, k + j) * moment(n, m - k + p - i, m - k + q - j)
    return z2, z1


for n in (2, 3, 4):
    for m in range(1, 7):
        for p in range(9):
            for q in range(p % n, p + 1, n):
                z2, z1 = orders(n, m, p, q)
                assert z2 <= z1, (n, m, p, q)
print("2: coefficients of Z_2 are at most those of Z_1^2")


def source(n, h, top=60):
    """int exp(n h Re z)."""
    x = n * h / 2
    return sum(moment(n, p, q) * x ** (p + q) / factorial(p) / factorial(q)
               for p in range(top) for q in range(p % n, top - p, n))


for n, top in ((2, 24), (3, 20)):
    for b, al in ((0.2, 0.2), (0.4, 0.3), (0.6, 0.2)):
        x = n * al / 2
        z2 = z1 = 0.0
        for m in range(top):
            for p in range(top - m):
                for q in range(p % n, top - m, n):
                    c2, c1 = orders(n, m, p, q) if m + p + q < top else (0, 0)
                    z2, z1 = z2 + float(c2) * b**m * x**(p + q), z1 + float(c1) * b**m * x**(p + q)
        low = max(2 * log(source(n, al + 2 * b * v / 20, 40)) - 2 * n * n * b * (v / 20) ** 2
                  for v in range(21))
        assert low <= log(z2) + 1e-6 and z2 <= z1 * (1 + 1e-9), (n, b, al)
        print(f"1: N={n} b={b} alpha={al}: {low/2/n/n:.5f} <= {log(z2)/2/n/n:.5f} <= "
              f"{log(z1)/2/n/n:.5f}; limit {al*al/4/(1-b):.5f}")


def coeffs(a, k):
    return [sum(comb(a, i - j) * comb(k, j) * (-1) ** (k - j)
                for j in range(max(0, i - a), min(k, i) + 1)) for i in range(a + k + 1)]


n, a, c, k = 3, 3, 0, 3
u, v = coeffs(a, k), coeffs(c, k)
value = sum(u[i] * v[j] * moment(n, i, j) * moment(n, a + k - i, c + k - j)
            for i in range(a + k + 1) for j in range(c + k + 1))
assert value == -24
print("3: the positivity fails: N=3, p=3, q=0, k=3 gives", value)
