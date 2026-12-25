"""The matrix M_0^{-1} M_1 of arXiv:1705.06542, Sec. "Master field of GWW model", eq:master-wind:
tr (M_0^{-1} M_1)^k against <Tr U^k> = tr M_0^{-1} M_k (eq:exact-tr), (M_k)_{ij} = I_{k+j-i}(N/g).
The difference is compared with the bound k - 1 of LGTLean/Examples/OneLink/MasterField.lean; the ratio
is printed too. Words in X and its adjoint M_0^{-1} M_{-1} are compared with the bound length - 1."""
from itertools import product

from mpmath import besseli, matrix, mp, mpf

mp.dps = 60
for g in (mpf(1) / 2, 1, mpf(3) / 2, 4):
    for n in (3, 10, 25):
        v = [besseli(k, n / mpf(g)) for k in range(n + 6)]
        m = [matrix([[v[abs(k + j - i)] for j in range(n)] for i in range(n)]) for k in range(5)]
        inv = m[0] ** -1
        a, power, row = inv * m[1], inv * m[1], []
        for k in range(1, 5):
            exact, master = (sum(x[i, i] for i in range(n)) for x in (inv * m[k], power))
            assert abs(exact - master) <= k - 1 + 1e-30
            row.append(f"{mp.nstr(exact - master, 3)} (ratio {mp.nstr(master / exact, 4)})")
            power = power * a
        print(f"g={mp.nstr(g, 3)}, N={n}:", ", ".join(row))

for g, n in ((mpf(1) / 2, 8), (3, 8)):
    v = [besseli(k, n / mpf(g)) for k in range(n + 6)]
    m = {k: matrix([[v[abs(k + j - i)] for j in range(n)] for i in range(n)]) for k in range(-4, 5)}
    inv, worst = m[0] ** -1, 0
    for length in (2, 3, 4):
        for word in product((1, -1), repeat=length):
            a = inv * m[word[0]]
            for e in word[1:]:
                a = a * (inv * m[e])
            gap = abs(sum((a - inv * m[sum(word)])[i, i] for i in range(n))) / (length - 1)
            worst = max(worst, gap)
    assert worst <= 1 + 1e-30
    print(f"g={mp.nstr(g, 3)}, N={n}: largest difference / (length - 1) = {mp.nstr(worst, 8)}")
