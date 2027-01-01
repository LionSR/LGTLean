"""Finite checks and constants for docs/conjectures/bilayer_dimer_flux_free.md.

For the circumferences 4 and 6: the eight closed pieces of a window, their words, and the constants
r, kappa, p of the counting argument, from the transfer matrix between the sets of links that leave
a column. Integers are exact.
"""

import itertools
import math

from fractions import Fraction

from bilayer_dimer_words import columns

# the piece of length 3 for each circumference: (right, b0, b1, h) in each column, as bits
# y + Y * layer for the links along the cylinder and y for the others
BASE = {
    4: ("11000110 0010 0001 0000", "00101000 0000 0000 0001", "00000000 0001 0010 0100"),
    6: ("111100011110 000010 000001 000000", "000010100000 000000 000000 000001",
        "000000000000 010001 010010 000100"),
}


def bits(text):
    return sum(1 << i for i, c in enumerate(text) if c == "1")


def rotate(v, Y):
    """The links y -> y - 1."""
    return (v >> 1 | (v & 1) << (Y - 1)) & ((1 << Y) - 1)


def flipped(piece, Y):
    """Exchange the layers and rotate by one site."""
    low = (1 << Y) - 1
    return tuple((rotate(a >> Y, Y) | rotate(a & low, Y) << Y, rotate(b1, Y), rotate(b0, Y),
                  rotate(h, Y)) for a, b0, b1, h in piece)


def swapped(piece, Y):
    """Exchange the layers."""
    low = (1 << Y) - 1
    return tuple((a >> Y | (a & low) << Y, b1, b0, h) for a, b0, b1, h in piece)


def raw_word(state, Y, start):
    """Letters (phi, exponent) in the order of x, without reduction, and the final chiralities."""
    phi, w = [0] * Y, []
    for i, (_, b0, b1, h) in enumerate(state):
        x = start + i
        w += [(phi[y], -1 if (x + y) % 2 else 1) for y in range(Y) if h >> y & 1]
        for y in range(Y):
            phi[y] += (-1 if (x + y) % 2 else 1) * ((b0 >> y & 1) - (b1 >> y & 1))
    return w, phi


def is_closed_state(state, Y):
    m = 0
    for c in state:
        if c not in columns(m, Y):
            return False
        m = c[0]
    return m == 0


def letters(Y):
    """The pieces for x^{+-1} (even start) and y^{+-1} (odd start)."""
    base = tuple(tuple(map(bits, c.split())) for c in BASE[Y])
    if Y == 4:
        return {("x", 1): base, ("x", -1): flipped(base, 4),
                ("y", 1): flipped(base, 4), ("y", -1): base}
    even = sum(1 << y for y in range(0, Y, 2))
    odd = sum(1 << y for y in range(1, Y, 2))
    # one column of dimers around the cylinder, with flux +1 at an even or at an odd position
    up = {0: (0, even, odd, 0), 1: (0, odd, even, 0)}
    down = {k: (0, c[2], c[1], 0) for k, c in up.items()}
    before = (up[1], up[0], up[1])
    after = (down[1], down[0], down[1])
    out = {("x", 1): base, ("x", -1): flipped(base, Y)}
    for e, piece in ((1, base), (-1, flipped(base, Y))):
        out["y", e] = before + piece + after
    return out


def check_window(Y):
    pieces = letters(Y)
    for (name, e), piece in sorted(pieces.items()):
        start = 0 if name == "x" else 1
        w, phi = raw_word(piece, Y, start)
        assert is_closed_state(piece, Y) and phi == [0] * Y
        print(f"  {name}^{e:+d}: length {len(piece)}, start {'odd' if start else 'even'}, "
              f"word {w}")
    for b in itertools.product((1, -1), repeat=3):
        state = ()
        for i, e in enumerate(b + b):
            piece = pieces["xy"[i % 2], e]
            assert len(state) % 2 == i % 2
            state += piece
        assert is_closed_state(state, Y) and len(state) % 2 == 0
    print(f"  window: 6 pieces, length {len(state)}")
    return len(state)


def product(A, B):
    return [[sum(x * y for x, y in zip(row, col) if x) for col in zip(*B)] for row in A]


def constants(Y, window):
    dist, todo = {0: 0}, [0]
    for m in todo:
        for c in columns(m, Y):
            if c[0] not in dist:
                dist[c[0]] = dist[m] + 1
                todo.append(c[0])
    masks = sorted(dist)
    index = {m: i for i, m in enumerate(masks)}
    T = [[0] * len(masks) for _ in masks]
    for m in masks:
        for c in columns(m, Y):
            T[index[m]][index[c[0]]] += 1
    assert all(T[i][j] == T[j][i] for i in range(len(T)) for j in range(i))
    r = max(dist.values())
    r += r % 2
    print(f"  {len(masks)} sets of links occur, distance to the empty set at most "
          f"{max(dist.values())}, r = {r}, block length B = {window + 2 * r}")
    if Y > 4:
        return
    P = T
    for _ in range(r - 1):
        P = product(P, T)
    n = range(len(masks))
    assert all(P[i][0] > 0 for i in n)
    kappa = max(Fraction(P[i][j], P[i][0]) for i in n for j in n)
    Q = P
    for _ in range(window + r):
        Q = product(Q, T)
    p = min(Fraction(8 * P[i][0] * P[0][j], Q[i][j]) for i in n for j in n)
    total = sum(map(sum, T))
    print(f"  T: sum of the entries {total}, largest row sum {max(map(sum, T))}")
    print(f"  kappa = {kappa} = {float(kappa):.3f}, p = {float(p):.3e} = 1/{math.ceil(1 / p)}")


for circumference in (4, 6):
    print(f"circumference {circumference}")
    constants(circumference, check_window(circumference))
