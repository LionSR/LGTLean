"""Number of physical states of Z_N gauge theory with staggered fermions, N = 2^eta
(arXiv:2607.14861, app:number_physical_states).

S(N, n) = sum_r C(2n, n + rN), V = 2n sites; D = N^(E-V+1) S(N, n).
Checks the 2-adic valuation v(S(N, n)) = q - 1 + s(r) for 2n >= N, where n = q N/4 + r, 0 <= r < N/4,
and s(r) is the number of binary digits 1 of r; v(S) = s(n) for 2n < N; and the valuation q + s(r)
of the alternating sum over r of (-1)^r C(2n, n + rN/2).
"""
from math import comb
v = lambda x: (x & -x).bit_length() - 1
s = lambda x: bin(x).count('1')
for eta in range(2, 9):
    N = 2 ** eta; M = N // 4
    for n in range(1, 420):
        q, r = divmod(n, M)
        S = sum(comb(2 * n, n + k * N) for k in range(-(n // N), n // N + 1))
        h = N // 2
        A = sum((-1) ** abs(k) * comb(2 * n, n + k * h) for k in range(-(n // h), n // h + 1))
        assert v(S) == (q - 1 + s(r) if 2 * n >= N else s(n))
        assert v(A) == q + s(r)
        assert v(S) <= n and (n == 1 or S > 2 ** n)
print('valuations confirmed for N = 4, ..., 256 and V <= 838')
