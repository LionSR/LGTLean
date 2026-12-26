"""The matrix M_0^{-1} M_1 of arXiv:1705.06542, Sec. "Master field of GWW model", eq:master-wind:
tr (M_0^{-1} M_1)^k against <Tr U^k> = tr M_0^{-1} M_k (eq:exact-tr), (M_k)_{ij} = I_{k+j-i}(N/g).
The difference is compared with 2 k; the ratio is printed too."""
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
            assert abs(exact - master) <= 2 * k
            row.append(f"{mp.nstr(exact - master, 3)} (ratio {mp.nstr(master / exact, 4)})")
            power = power * a
        print(f"g={mp.nstr(g, 3)}, N={n}:", ", ".join(row))
