"""Winding sectors of dimers on an L x L torus, for docs/conjectures/dynamics_candidates.md.

In the sector of maximal winding along z, the cubic dimer model of arXiv:2508.03802 is a stack of
layers, each a dimer model on an L x L torus. The script counts the coverings n(wx, wy) of one layer
by winding with a transfer matrix, in exact integers, and from them the ratio of the stack of L
layers with winding (0, 0) to all stacks with total winding (0, 0).
"""

import math
from collections import defaultdict


def layer(L):
    """The number of dimer coverings of the L x L torus for each pair of winding numbers."""
    rows = defaultdict(list)
    for below in range(1 << L):

        def fill(x, above, used, wx, below=below):
            # the sites of the row with bits in below are covered from the previous row
            if x == L:
                rows[below].append((above, wx))
                return
            if used >> x & 1:
                fill(x + 1, above, used, wx)
                return
            fill(x + 1, above | 1 << x, used | 1 << x, wx)
            if x + 1 < L and not used >> (x + 1) & 1:
                fill(x + 2, above, used | 3 << x, wx)

        fill(0, 0, below, 0)
        if not below & 1 and not below >> (L - 1) & 1:
            # a horizontal dimer over the boundary between the columns L - 1 and 0
            fill(0, 0, below | 1 | 1 << (L - 1), 1)
    even = sum(1 << x for x in range(0, L, 2))
    count = defaultdict(int)
    for start in range(1 << L):
        # vertical dimers over the horizontal boundary, with alternating signs
        wy = 2 * (start & even).bit_count() - start.bit_count()
        vec = {(start, 0): 1}
        for y in range(L):
            new = defaultdict(int)
            for (s, wx), c in vec.items():
                for above, h in rows[s]:
                    new[above, wx + (h if y % 2 == 0 else -h)] += c
            vec = new
        for (s, wx), c in vec.items():
            if s == start:
                count[wx, wy] += c
    return dict(count)


def stacks(count, layers):
    """The number of stacks with total winding (0, 0)."""
    total = {(0, 0): 1}
    for _ in range(layers):
        new = defaultdict(int)
        for (a, b), c in total.items():
            for (x, y), d in count.items():
                new[a + x, b + y] += c * d
        total = new
    return total[0, 0]


if __name__ == "__main__":
    theta = sum(math.exp(-math.pi / 2 * w * w) for w in range(-9, 10))
    print(f"limit: n(1,0)/n(0,0) = {math.exp(-math.pi / 2):.4f}, sum/n(0,0) = {theta ** 2:.4f}")
    for L in (2, 4, 6, 8):
        n = layer(L)
        n0 = n[0, 0]
        assert n0 == max(n.values())
        total = stacks(n, L)
        print(f"L = {L}: coverings {sum(n.values())}, n(0,0) = {n0}, n(1,0)/n(0,0) = "
              f"{n[1, 0] / n0:.4f}, sum/n(0,0) = {sum(n.values()) / n0:.4f}, "
              f"N_largest/N_total = {n0 ** L / total:.3e}, 5^(-L/2) = {5 ** (-L / 2):.3e}")
    n = layer(8)
    for m in (8, 16, 32, 64):
        r = stacks(n, m)
        print(f"8 x 8 layers, {m} of them: (N_total/N_largest)^(1/{m}) = "
              f"{math.exp((math.log(r) - m * math.log(n[0, 0])) / m):.4f}, sqrt 5 = 2.2361")
