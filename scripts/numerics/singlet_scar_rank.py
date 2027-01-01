"""Linearly independent short singlet scars of arXiv:2311.06773v1, lines 511-532.

The active plaquettes (x, y), x + y even, of an Lx x Ly torus carry spins 1/2. A short singlet scar
is a product of singlets on a covering by parallel dimers in strips of width two: for a vertical
strip x = a, a + 1 all dimers are (x, y) - (x + 1, y + 1) or all are (x, y) - (x + 1, y - 1); the
strips are chosen independently, a has one of two parities; the same for horizontal strips. Every
dimer joins even x to odd x, so with this orientation the overlap of two coverings with N dimers is
2^(loops - N). The script prints the number of coverings, the rank of the matrix of overlaps modulo
a large prime (a lower bound for the rank, equal to it unless the prime divides a minor), the value
3 + 2^(Lx/2 + 1) of the source for Ly = 4, and the number 2^(Lx/2+1) + 2^(Ly/2+1) - 4 of coverings.
"""

from itertools import product

P = 2 ** 61 - 1


def coverings(Lx, Ly):
    out = set()
    for swap, (A, B) in ((False, (Lx, Ly)), (True, (Ly, Lx))):
        for parity in (0, 1):
            for signs in product((1, -1), repeat=A // 2):
                c = {}
                for k, s in enumerate(signs):
                    a = 2 * k + parity
                    for b in range(B):
                        if (a + b) % 2 == 0:
                            p, q = (a % A, b), ((a + 1) % A, (b + s) % B)
                            if swap:
                                p, q = p[::-1], q[::-1]
                            c[p], c[q] = q, p
                out.add(tuple(sorted(c.items())))
    return [dict(c) for c in out]


def loops(c, d):
    left, n = set(c), 0
    while left:
        start = p = next(iter(left))
        n += 1
        while True:
            left.discard(p)
            q = c[p]
            left.discard(q)
            p = d[q]
            if p == start:
                break
    return n


def rank(m):
    m, r = [row[:] for row in m], 0
    for c in range(len(m[0])):
        piv = next((i for i in range(r, len(m)) if m[i][c]), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = pow(m[r][c], -1, P)
        for i in range(r + 1, len(m)):
            if m[i][c]:
                f = m[i][c] * inv % P
                m[i] = [(x - f * y) % P for x, y in zip(m[i], m[r])]
        r += 1
    return r


if __name__ == "__main__":
    for Lx, Ly in ((4, 4), (6, 4), (8, 4), (10, 4), (12, 4), (6, 6), (8, 6), (10, 6), (8, 8), (10, 8)):
        cs = coverings(Lx, Ly)
        r = rank([[pow(2, loops(c, d), P) for d in cs] for c in cs])
        print(f"{Lx} x {Ly}: coverings {len(cs)}, formula {2 ** (Lx // 2 + 1) + 2 ** (Ly // 2 + 1) - 4}, "
              f"rank {r}, source for Ly = 4: {3 + 2 ** (Lx // 2 + 1)}", flush=True)
