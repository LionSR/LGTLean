"""Families A, B, C of arXiv:2606.05719: the amplitude <+...+| E |-...-> of the iterated bracket
E = [d, ad_c^(M-1) u], c = [d, u], where d and u are the parts of the hopping term that raise H_g by 2 and
change H_m by -4 and +4. Exact integers. Expected value: M 2^M, with N = 2 M.

With Gauss's law solved, the states are the signs x_n of the links; the hopping term flips x_n if the
two neighbouring links agree, H_g = sum x_n and H_m = sum x_{n-1} x_n.

Usage: python3 z2_ansatz_controllability.py [N ...]
"""
import sys
from collections import defaultdict


def amplitudes(N):
    """Amplitudes of the words in d, u from all minus to all plus, letters in the order of application."""
    cur = {(0, ''): 1}
    for _ in range(N):
        new = defaultdict(int)
        for (s, w), a in cur.items():
            for n in range(N):
                left, right = s >> ((n - 1) % N) & 1, s >> ((n + 1) % N) & 1
                if not s >> n & 1 and left == right:
                    new[(s | 1 << n, w + ('u' if left else 'd'))] += a
        cur = new
    return {w: a for (_, w), a in cur.items()}


def bracket(P, R):
    out = defaultdict(int)
    for a, x in P.items():
        for b, y in R.items():
            out[b + a] += x * y      # words are in the order of application, P R applies R first
            out[a + b] -= x * y
    return {k: v for k, v in out.items() if v}


for N in map(int, sys.argv[1:] or (4, 6, 8, 10, 12, 14)):
    M, d, u = N // 2, {'d': 1}, {'u': 1}
    c, P = bracket(d, u), u
    for _ in range(M - 1):
        P = bracket(c, P)
    E, f = bracket(d, P), amplitudes(N)
    value = sum(x * f.get(w, 0) for w, x in E.items())
    assert abs(value) == M * 2 ** M, (N, value)
    print(N, value)
