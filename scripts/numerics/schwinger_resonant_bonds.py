"""Resonant bonds of the lattice Schwinger model at strong coupling, for dynamics_candidates.md.

arXiv:2409.08320v2, eq. resonant_hop_condition at theta = pi: with spins s_j = +-1 of total zero and
background charges q_j in {-1, 0, 1} of total zero, the exchange of the spins l, l+1 costs no energy
if s_1 + ... + s_(l-1) + 2 (q_1 + ... + q_l) = (l mod 2) - 1. All averages are exact sums over the
uniform distributions. The script prints, for the central bond, the probability of the condition
times sqrt(N), and the mean number of bonds with the condition and with opposite spins, divided by
sqrt(N): for random charges, and the largest value over all charges. This number is the second
moment of the spectrum of the hopping term within the degenerate levels, in units of w^2.
A direct enumeration checks the formulas for small N.
"""

from itertools import product
from math import comb, pi, sqrt


def trinomial(n):
    row = [1.0]
    rows = [row]
    for _ in range(n):
        new = [0.0] * (len(row) + 2)
        for i, x in enumerate(row):
            for d in range(3):
                new[i + d] += x / 3
        row = new
        rows.append(row)
    return rows


def spins(N, l, total, opposite):
    """Probability that the first l - 1 spins have the sum `total` (and that s_l = -s_(l+1))."""
    up, odd = divmod(l - 1 + total, 2)
    if odd or not 0 <= up <= l - 1:
        return 0.0
    rest, free = N // 2 - up, N - l + 1
    if opposite:
        return 2 * comb(l - 1, up) * (comb(free - 2, rest - 1) if rest >= 1 else 0) / comb(N, N // 2)
    return comb(l - 1, up) * (comb(free, rest) if rest >= 0 else 0) / comb(N, N // 2)


def averages(N):
    rows = trinomial(N)
    central, mean, largest = 0.0, 0.0, 0.0
    for l in range(1, N):
        target = l % 2 - 1
        best = 0.0
        for q in range(-min(l, N - l), min(l, N - l) + 1):
            weight = rows[l][q + l] * rows[N - l][N - l - q] / rows[N][N]
            p = spins(N, l, target - 2 * q, True)
            mean += weight * p
            best = max(best, p)
            if l == N // 2:
                central += weight * spins(N, l, target - 2 * q, False)
        largest += best
    return central, mean, largest


def enumerate_mean(N):
    total = count = 0
    states = [s for s in product((-1, 1), repeat=N) if sum(s) == 0]
    for q in product((-1, 0, 1), repeat=N):
        if sum(q):
            continue
        for s in states:
            count += 1
            total += sum(s[l - 1] != s[l] and sum(s[:l - 1]) + 2 * sum(q[:l]) == l % 2 - 1
                         for l in range(1, N))
    return total / count


if __name__ == "__main__":
    for n in (4, 6, 8):
        print(f"N = {n}: mean number {averages(n)[1]:.6f}, by enumeration {enumerate_mean(n):.6f}")
    print(f"limit for the central bond, local limit theorem: {sqrt(24 / (11 * pi)):.4f}")
    for n in (16, 32, 64, 128, 256, 512):
        c, m, b = averages(n)
        r = sqrt(n)
        print(f"N = {n}: central bond {c * r:.4f}, mean number {m / r:.4f}, "
              f"largest over charges {b / r:.4f}  (all divided by the power of N)")
