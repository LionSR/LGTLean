"""The largest set of states with the same values of all Q_phi at a given flux, for section 11 of
docs/conjectures/bilayer_dimer_flux_free.md.

Exact: all label sets on short cylinders of circumference 4. Sampled: uniform states with a given
flux W = w X, the share of the most frequent label set among the samples.

usage: bilayer_dimer_labels.py [samples]
"""

import random
import sys

from bisect import bisect_right
from collections import Counter, defaultdict
from itertools import accumulate
from math import log

import numpy as np

from bilayer_dimer_words import columns, word


def charge_steps(mask, phi, x, Y):
    """Columns after a mask with the label changes, given all chiralities."""
    for a, b0, b1, h in columns(mask, Y):
        sgn = [-1 if (x + y) % 2 else 1 for y in range(Y)]
        q = tuple((phi[y], sgn[y]) for y in range(Y) if h >> y & 1)
        new = tuple(phi[y] + sgn[y] * ((b0 >> y & 1) - (b1 >> y & 1)) for y in range(Y))
        yield a, new, q


def exact(X, Y):
    layer = {(0, (0,) * Y, ()): 1}
    for x in range(X):
        new = defaultdict(int)
        for (m, phi, lab), n in layer.items():
            for a, phi2, q in charge_steps(m, phi, x, Y):
                d = dict(lab)
                for f, s in q:
                    d[f] = d.get(f, 0) + s
                new[a, phi2, tuple(sorted((f, v) for f, v in d.items() if v))] += n
        layer = new
    best, total = Counter(), Counter()
    for (m, phi, lab), n in layer.items():
        if m == 0:
            total[phi[0]] += n
            best[phi[0]] = max(best[phi[0]], n)
    return best, total


def masks(Y):
    seen, todo = {0}, [0]
    for m in todo:
        for c in columns(m, Y):
            if c[0] not in seen:
                seen.add(c[0])
                todo.append(c[0])
    return sorted(seen)


def sample(X, Y, W, samples, rng):
    M = masks(Y)
    index = {m: i for i, m in enumerate(M)}
    step = {(p, d): np.zeros((len(M), len(M))) for p in (0, 1) for d in (-1, 0, 1)}

    def shift(c, x):
        return ((c[1] & 1) - (c[2] & 1)) * (-1 if x % 2 else 1)

    for m in M:
        for c in columns(m, Y):
            for p in (0, 1):
                step[p, shift(c, p)][index[m], index[c[0]]] += 1
    # weight[x][W - height, mask]: fillings from column x on that end with the flux W
    size = 2 * X + 3
    weight = [None] * (X + 1)
    weight[X] = np.zeros((size, len(M)))
    weight[X][X + 1, 0] = 1
    for x in range(X - 1, -1, -1):
        w = sum(np.roll(weight[x + 1], d, axis=0) @ step[x % 2, d].T for d in (-1, 0, 1))
        w[0] = w[-1] = 0
        weight[x] = w / w.max()
    count = Counter()
    for _ in range(samples):
        m, left, s = 0, W, []
        for x in range(X):
            cs = columns(m, Y)
            acc = list(accumulate(weight[x + 1][X + 1 + left - shift(c, x), index[c[0]]] for c in cs))
            c = cs[min(bisect_right(acc, rng.random() * acc[-1]), len(cs) - 1)]
            left -= shift(c, x)
            m = c[0]
            s.append(c)
        _, labels, flux = word(s, Y)
        assert flux == W
        count[tuple(sorted(labels.items()))] += 1
    return count


if __name__ == "__main__":
    print("exact, circumference 4: largest share of a label set, W = 0 and W = X / 2")
    for length in range(2, 11, 2):
        best, total = exact(length, 4)
        half = length // 2
        print(f"  X = {length:2}: {best[0] / total[0]:.4f}  {best[half] / total[half]:.4f}")
    number = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    generator = random.Random(2)
    for Y, lengths in ((4, (10, 20, 40, 60, 80)), (6, (10, 20, 40, 60, 80))):
        for w in (0.0, 0.4):
            for length in lengths:
                c = sample(length, Y, round(w * length), number, generator)
                top = c.most_common(1)[0][1]
                print(f"Y = {Y}, w = {w}, X = {length:3}: {number} samples, {len(c)} label sets, "
                      f"largest share {top / number:.4f}, -log / X {-log(top / number) / length:.4f}, "
                      f"all Q = 0: {c[()] / number:.4f}", flush=True)
