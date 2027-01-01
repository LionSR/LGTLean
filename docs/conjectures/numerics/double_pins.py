"""Check the energy law in Models/PureGauge/Double/Pinned in integer arithmetic.

Run with Python 3, standard library only. Use the 2 by 2 periodic square.
All states in the star orbit of the identity have flat plaquettes. It
therefore suffices to keep q^3 configurations out of q^8 and count failed
stars. All vertex translations are applied to the physical oriented links.
"""

from itertools import combinations, permutations, product
from math import comb


# Each vertex is a pair of bits. Positive steps toggle the corresponding bit.
# The opposite links in the two-site periodic directions are separate registers.
EDGES = [(v, v ^ axis) for v in range(4) for axis in (1, 2)]


def star_blocks(states, mul, inv, v):
    """The matrix q A_v has an all-ones block on each orbit of the v action."""
    seen = set()
    for x, i in states.items():
        if i in seen:
            continue
        block = []
        for u in range(len(mul)):
            y = tuple(mul[u][b] if s == v else mul[b][inv[u]] if t == v else b
                      for b, (s, t) in zip(x, EDGES))
            block.append(states[y])
        assert len(set(block)) == len(mul) and seen.isdisjoint(block)
        seen.update(block)
        yield block


def distribution(q, states, stars, support):
    """Apply the product of q A_v + z q (1 - A_v) to the unnormalized ket."""
    coeffs = [[int(i in support) for i in range(len(states))]]
    for blocks in stars:
        updated = [[0] * len(states) for _ in range(len(coeffs) + 1)]
        for k, vector in enumerate(coeffs):
            for block in blocks:
                total = sum(vector[i] for i in block)
                for i in block:
                    updated[k][i] += total
                    updated[k + 1][i] += q * vector[i] - total
        coeffs = updated
    counts = [sum(vector[i] for i in support) for vector in coeffs]
    denominator = q**4 * len(support)
    assert sum(counts) == denominator
    return counts, denominator


def check(name, group):
    """The identity permutation is first in each group."""
    q = len(group)
    index = {x: i for i, x in enumerate(group)}
    mul = [[index[tuple(x[i] for i in y)] for y in group] for x in group]
    inv = [row.index(0) for row in mul]
    assert mul[0] == list(range(q))

    def links(g):
        return tuple(mul[g[s]][inv[g[t]]] for s, t in EDGES)

    # Common right translation leaves every link invariant.
    states = {links((0,) + g): i for i, g in enumerate(product(range(q), repeat=3))}
    assert len(states) == q**3
    for x in states:
        for s in range(4):
            assert mul[x[2*s]][x[2*(s ^ 1)+1]] == mul[x[2*s+1]][x[2*(s ^ 2)]]
    stars = [list(star_blocks(states, mul, inv, v)) for v in range(4)]

    for s in range(1, 5):
        for pins in combinations(range(4), s):
            choices = [range(1) if v in pins else range(q) for v in range(4)]
            support = {states[links(y)] for y in product(*choices)}
            assert len(support) == q**(4-s)
            counts, denominator = distribution(q, states, stars, support)
            for k, count in enumerate(counts):
                predicted = comb(s, k) * ((q-1)**k + (q-1)*(-1)**k)
                assert count * q**s == predicted * denominator, (name, pins, k)
    print(f"{name} of order {q}, {len(states)} pure gauge states, all 15 pin sets passed")


if __name__ == "__main__":
    check("S3", list(permutations(range(3))))
    check("D4", sorted(tuple((s*i + j) % 4 for i in range(4))
                       for s in (-1, 1) for j in range(4)))
    check("S4", list(permutations(range(4))))
