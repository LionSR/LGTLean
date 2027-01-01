"""Steps of the proof of the rank of the short singlet scars on Lx x 4, for dynamics_candidates.md.

Every column has two active plaquettes, in a singlet or a triplet. The script prints the ranks of
the vertical coverings, of the four horizontal ones that are not vertical, and of all, and for which
numbers of triplet columns the components of a horizontal covering vanish (only for one).
"""

import itertools

from singlet_scar_rank import coverings, loops, rank


def swap_column(c, x, Ly=4):
    low, high = [(x, y) for y in range(Ly) if (x + y) % 2 == 0]
    image = {low: high, high: low}
    return {image.get(p, p): image.get(q, q) for p, q in c.items()}


def is_vertical(c, Lx):
    return len({(p[0] % 2, (q[0] - p[0]) % Lx) for p, q in c.items()}) == 2


def overlaps(a, b):
    return [[2 ** loops(c, d) for d in b] for c in a]


for Lx in (4, 6, 8):
    every = coverings(Lx, 4)
    vertical = [c for c in every if is_vertical(c, Lx)]
    horizontal = [c for c in every if not is_vertical(c, Lx)]
    print(f"{Lx} x 4: rank of {len(vertical)} vertical {rank(overlaps(vertical, vertical))}, "
          f"of {len(horizontal)} horizontal {rank(overlaps(horizontal, horizontal))}, "
          f"of all {rank(overlaps(every, every))}")
    subsets = list(itertools.product((0, 1), repeat=Lx))
    value = {}
    for A in subsets:
        c = horizontal[0]
        for x in range(Lx):
            if A[x]:
                c = swap_column(c, x)
        value[A] = 2 ** loops(horizontal[0], c)
    zero, nonzero = set(), set()
    for singlets in subsets:
        norm = sum(v * (-1) ** sum(a * b for a, b in zip(A, singlets)) for A, v in value.items())
        (nonzero if norm else zero).add(Lx - sum(singlets))
    print(f"   triplet columns, component zero: {sorted(zero)}, not zero: {sorted(nonzero)}")
