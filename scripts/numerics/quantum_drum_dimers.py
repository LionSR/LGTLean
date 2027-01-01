"""The two quantum drums of arXiv:2208.13800, for dynamics_candidates.md.

*Checkerboard drum.* Hard-core particles, no two on neighbouring sites, on an L x L lattice with
ring exchange on elementary plaquettes. The reference state has particles at x - y = off (mod 4). The plaquettes on which moves occur are those with
x + y even (relative to the state). The number of particles on every other plaquette, also on those
cut by the boundary, is conserved and equal to 0 or 1. So the states are perfect matchings: the
other plaquettes with one particle are the vertices, the sites are the edges. The script compares
the fragment, found by a search, with the number of matchings, computed by a Kasteleyn determinant
over the integers, and prints when the bound 4 phi^(L^2 / 4) of eq. boundch is exceeded.

*Close-packed drum.* The reference state has particles at x - y = off (mod 3). The script compares
the fragment with the bound 4 (phi^(L^2 / 6) + 2^(L^2 / 9)) of eq. boundcp. It also counts the
states of a block of the plane, the last row and column of the block and everything outside being
frozen in the reference state. Blocks of this kind move independently.
"""

from fractions import Fraction
from math import log, sqrt

PHI = (1 + sqrt(5)) / 2


def fragment(L, off, cap=10 ** 6, mod=4):
    start = frozenset((x, y) for x in range(L) for y in range(L) if (x - y - off) % mod == 0)
    seen, todo = {start}, [start]
    while todo:
        s = todo.pop()
        for x in range(L - 1):
            for y in range(L - 1):
                a, b = {(x, y), (x + 1, y + 1)}, {(x + 1, y), (x, y + 1)}
                for old, new in ((a, b), (b, a)):
                    if old <= s and not new & s:
                        t = (s - old) | new
                        if all((p + d, q + e) not in t for p, q in new
                               for d, e in ((1, 0), (-1, 0), (0, 1), (0, -1))):
                            t = frozenset(t)
                            if t not in seen:
                                seen.add(t)
                                todo.append(t)
        if len(seen) > cap:
            return None
    return len(seen)


def block(a, b, off=0, mod=3):
    """States of the a x b block inside the frozen reference state."""
    def ref(x, y):
        return (x - y - off) % mod == 0

    start = frozenset((x, y) for x in range(a - 1) for y in range(b - 1) if ref(x, y))
    seen, todo = {start}, [start]
    while todo:
        s = todo.pop()
        for x in range(a - 2):
            for y in range(b - 2):
                p, q = {(x, y), (x + 1, y + 1)}, {(x + 1, y), (x, y + 1)}
                for old, new in ((p, q), (q, p)):
                    if not old <= s or new & s:
                        continue
                    t = frozenset((s - old) | new)
                    near = {(u + d, v + e) for u, v in new
                            for d, e in ((1, 0), (-1, 0), (0, 1), (0, -1))}
                    if all(z not in t if 0 <= z[0] < a - 1 and 0 <= z[1] < b - 1
                           else not ref(*z) for z in near) and t not in seen:
                        seen.add(t)
                        todo.append(t)
    return len(seen)


def matchings(L, off):
    """Perfect matchings, with plaquettes (x, y) .. (x+1, y+1) of odd type as vertices."""
    par = next(p for p in (0, 1) if all(
        sum((i - j - off) % 4 == 0 for i in (x, x + 1) for j in (y, y + 1)
            if 0 <= i < L and 0 <= j < L) <= 1
        for x in range(-1, L) for y in range(-1, L) if (x + y) % 2 == p))
    load = {}
    for x in range(-1, L):
        for y in range(-1, L):
            if (x + y) % 2 == par:
                load[x, y] = sum((i - j - off) % 4 == 0 for i in (x, x + 1) for j in (y, y + 1)
                                 if 0 <= i < L and 0 <= j < L)
    left = {v: i for i, v in enumerate(v for v in load if load[v] and v[0] % 2 == 0)}
    right = {v: i for i, v in enumerate(v for v in load if load[v] and v[0] % 2)}
    assert len(left) == len(right)
    rows = [dict() for _ in left]
    for x in range(L):
        for y in range(L):
            ends = [(i, j) for i in (x - 1, x) for j in (y - 1, y) if (i + j) % 2 == par]
            assert len(ends) == 2
            if all(e in left or e in right for e in ends):
                (u, v) = ends if ends[0] in left else ends[::-1]
                # rotated square lattice: a sign for one of the four directions
                rows[left[u]][right[v]] = -1 if (v[0] - u[0], v[1] - u[1]) == (1, 1) else 1
    return abs(determinant(rows, len(right)))


def determinant(rows, n, primes=(2 ** 61 - 1, 2 ** 31 - 1, 10 ** 18 + 9, 10 ** 18 + 3, 10 ** 9 + 7,
                                 998244353, 10 ** 18 + 31, 10 ** 18 + 79)):
    """Determinant up to sign, by the Chinese remainder theorem. All moduli are prime."""
    value, modulus = 0, 1
    for p in primes:
        m = [dict((k, v % p) for k, v in r.items()) for r in rows]
        det = 1
        for c in range(n):
            piv = min((i for i in range(c, n) if m[i].get(c)), key=lambda i: len(m[i]), default=None)
            if piv is None:
                det = 0
                break
            if piv != c:
                m[c], m[piv] = m[piv], m[c]
                det = -det
            det = det * m[c][c] % p
            inv = pow(m[c][c], -1, p)
            for i in range(c + 1, n):
                f = m[i].pop(c, 0)
                if f:
                    f = f * inv % p
                    for k, v in m[c].items():
                        if k > c:
                            w = (m[i].get(k, 0) - f * v) % p
                            if w:
                                m[i][k] = w
                            else:
                                m[i].pop(k, None)
        value += modulus * ((det - value) * pow(modulus, -1, p) % p)
        modulus *= p
    return min(value, modulus - value)


if __name__ == "__main__":
    for size in range(4, 9):
        for o in range(3):
            print(f"L = {size}, off = {o}: fragment {fragment(size, o)}, "
                  f"matchings {matchings(size, o)}")
    for size in range(10, 35, 2):
        n = max(matchings(size, o) for o in range(4))
        print(f"L = {size}: {n}, log / L^2 = {log(n) / size ** 2:.4f}, claimed bound "
              f"{4 * PHI ** Fraction(size * size, 4):.4g}, exceeded: "
              f"{n > 4 * PHI ** (size * size / 4)}")
    for size in range(6, 10):
        n = max(fragment(size, o, mod=3) for o in range(3))
        bound = 4 * (PHI ** (size * size / 6) + 2 ** (size * size / 9))
        print(f"close-packed, L = {size}: {n}, claimed bound {bound:.1f}, exceeded: {n > bound}")
    for a, b in ((6, 6), (6, 9), (9, 9)):
        n = block(a, b)
        print(f"close-packed, block {a} x {b}: {n}, phi^(area / 6) = {PHI ** (a * b / 6):.2f}, "
              f"log / area = {log(n) / (a * b):.4f}, claimed rate {log(PHI) / 6:.4f}")
