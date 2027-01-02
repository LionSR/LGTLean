"""Ordered words of interlayer dimers in the bilayer dimer model of arXiv:2011.10055.

For dynamics_candidates.md. An open cylinder of length X and circumference Y, two layers. States are
drawn uniformly with a transfer matrix. The dimers between the layers, in the order of x, give a word
in letters a_phi with exponents +-1; letters with |phi - phi'| <= Y / 2 - 1 commute, since two such
dimers in one column cannot differ more in phi. This is the map Phi of arXiv:2209.03109 (stated there
for open strips), used here on the cylinder. The script checks exactly on small cylinders that the
flips conserve the reduced word, and samples its length and the probability that it is empty.

usage: bilayer_dimer_words.py [samples]
"""

import bisect
import random
import sys

from collections import defaultdict
from functools import lru_cache
from itertools import accumulate


@lru_cache(None)
def columns(mask, Y):
    """Fillings of one column: (links to the right, links around in layers 0 and 1, interlayer)."""
    out = []

    def rec(covered, right, b, h):
        s = next((s for s in range(2 * Y) if not covered >> s & 1), None)
        if s is None:
            out.append((right, b[0], b[1], h))
            return
        y, z = s % Y, s // Y
        rec(covered | 1 << s, right | 1 << s, b, h)
        for link, y2 in ((y, (y + 1) % Y), ((y - 1) % Y, (y - 1) % Y)):
            t = y2 + Y * z
            if not covered >> t & 1:
                c = list(b)
                c[z] |= 1 << link
                rec(covered | 1 << s | 1 << t, right, tuple(c), h)
        if z == 0 and not covered >> (y + Y) & 1:
            rec(covered | 1 << s | 1 << (y + Y), right, b, h | 1 << y)

    rec(mask, 0, (0, 0), 0)
    return out


def word(state, Y):
    """The reduced word, the values Q_phi and the flux."""
    gap = Y // 2 - 1
    phi, w, charge = [0] * Y, [], defaultdict(int)
    for x, (_, b0, b1, h) in enumerate(state):
        for y in range(Y):
            if h >> y & 1:
                q = -1 if (x + y) % 2 else 1
                charge[phi[y]] += q
                for i in range(len(w) - 1, -1, -1):
                    if w[i] == (phi[y], -q):
                        del w[i]
                        break
                    if abs(w[i][0] - phi[y]) > gap:
                        w.append((phi[y], q))
                        break
                else:
                    w.append((phi[y], q))
        for y in range(Y):
            phi[y] += (-1 if (x + y) % 2 else 1) * ((b0 >> y & 1) - (b1 >> y & 1))
    assert len(set(phi)) == 1
    return w, {k: v for k, v in charge.items() if v}, phi[0]


def normal_form(w, gap):
    """The lexicographically first form of a reduced word."""
    w, out = list(w), []
    while w:
        free = [i for i in range(len(w)) if all(abs(w[j][0] - w[i][0]) <= gap for j in range(i))]
        out.append(w.pop(min(free, key=lambda i: w[i])))
    return tuple(out)


def all_states(X, Y):
    layer = [((), 0)]
    for _ in range(X):
        layer = [(s + (c,), c[0]) for s, m in layer for c in columns(m, Y)]
    return [s for s, m in layer if m == 0]


def flips(state, Y):
    """The states one flip away. A state is a tuple of columns."""
    X = len(state)

    def new(changes):
        s = [list(c) for c in state]
        for x, i, bits in changes:
            s[x][i] ^= bits
        return tuple(map(tuple, s))

    for x in range(X):
        right, b0, b1, h = state[x]
        for y in range(Y):
            y1 = (y + 1) % Y
            pair, two = 1 << y | 1 << y1, 1 << y | 1 << y + Y
            # plaquettes with two interlayer links, around the cylinder
            if h & pair == pair or (b0 >> y & 1 and b1 >> y & 1):
                yield new([(x, 3, pair), (x, 1, 1 << y), (x, 2, 1 << y)])
            if x + 1 == X:
                continue
            # the same along the cylinder
            if (h >> y & 1 and state[x + 1][3] >> y & 1) or right & two == two:
                yield new([(x, 3, 1 << y), (x + 1, 3, 1 << y), (x, 0, two)])
            for z in range(2):
                along = pair << Y * z
                if right & along == along or (
                    state[x][1 + z] >> y & 1 and state[x + 1][1 + z] >> y & 1
                ):
                    yield new([(x, 0, along), (x, 1 + z, 1 << y), (x + 1, 1 + z, 1 << y)])


def check(X, Y):
    gap = Y // 2 - 1
    states = all_states(X, Y)
    value = {}
    for s in states:
        w, charge, flux = word(s, Y)
        value[s] = (normal_form(w, gap), flux, tuple(sorted(charge.items())))
    ok = all(value[t] == value[s] for s in states for t in flips(s, Y))
    print(f"{X} x {Y}: {len(states)} states, {len({v[1:] for v in value.values()})} values of the "
          f"labels, {len(set(value.values()))} of the word, conserved: {ok}")


def sample(X, Y, samples, rng):
    size = 1 << 2 * Y
    weight = [[0.0] * size for _ in range(X + 1)]
    weight[X][0] = 1.0
    for x in range(X - 1, -1, -1):
        row = [sum(weight[x + 1][c[0]] for c in columns(m, Y)) for m in range(size)]
        top = max(row)
        weight[x] = [v / top for v in row]

    @lru_cache(None)
    def table(x, m):
        return list(accumulate(weight[x + 1][c[0]] for c in columns(m, Y)))

    rows = []
    for _ in range(samples):
        m, s = 0, []
        for x in range(X):
            t = table(x, m)
            c = columns(m, Y)[bisect.bisect_right(t, rng.random() * t[-1])]
            s.append(c)
            m = c[0]
        rows.append(word(s, Y))
    for name, part in (("all", rows), ("W = 0", [r for r in rows if r[2] == 0])):
        n = len(part)
        if n:
            print(f"X = {X:4}, Y = {Y}, {name:5}: {n:5} samples, word / X "
                  f"{sum(len(r[0]) for r in part) / n / X:.4f}, sum |Q| / X "
                  f"{sum(sum(map(abs, r[1].values())) for r in part) / n / X:.4f}, "
                  f"all Q = 0: {sum(not r[1] for r in part) / n:.4f}, "
                  f"word empty: {sum(not r[0] for r in part) / n:.4f}")


if __name__ == "__main__":
    for size in ((2, 4), (3, 4), (4, 4), (2, 6)):
        check(*size)
    number = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    generator = random.Random(1)
    for length in (50, 100, 200, 400, 800):
        sample(length, 4, number, generator)
