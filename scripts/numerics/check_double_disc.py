#!/usr/bin/env python3
"""Check the two negative contracted weights by an independent color sum.

Run with Python 3.10+ and no extra packages. The calculation has no chosen
gluing order. It sums both endpoint permutations at every four-strand link
and verifies a polynomial identity in N, without sampling or floating point.
"""

from collections import Counter, defaultdict
from itertools import product
from math import comb, factorial, prod

# Each face is (x + 3y + 9z + 27w, first axis, second axis, orientation).
SHEET = [
    (1, 1, 2, 1), (1, 1, 3, -1), (1, 2, 3, 1), (4, 2, 3, -1), (9, 0, 1, 1),
    (9, 0, 3, -1), (9, 1, 3, 1), (12, 0, 1, 1), (12, 1, 3, 1), (13, 0, 1, 1),
    (13, 0, 3, -1), (14, 1, 3, -1), (15, 0, 3, 1), (16, 0, 3, 1), (28, 0, 1, 1),
    (28, 0, 2, -1), (29, 1, 2, -1), (30, 0, 1, 1), (30, 0, 2, -1), (30, 1, 2, 1),
    (31, 0, 1, 1), (32, 1, 2, -1), (33, 0, 2, 1), (34, 0, 2, 1), (36, 0, 1, -1),
    (37, 0, 1, -1),
]
DISC = [(39, 0, 1, -1), (40, 0, 1, -1)]
CAPS = [
    (48, 0, 1, -1), (39, 0, 2, -1), (42, 0, 2, 1), (39, 1, 2, 1), (40, 1, 2, -1),
    (67, 0, 1, -1), (40, 0, 3, -1), (43, 0, 3, 1), (40, 1, 3, 1), (41, 1, 3, -1),
]


def matchings(faces):
    """Pair forward and backward matrix entries, indexed by face corners."""
    links = defaultdict(lambda: ([], []))
    for j, (v, a, b, s) in enumerate(faces):
        assert 0 <= v < 81 and 0 <= a < b < 4 and abs(s) == 1
        assert all(v // 3**axis % 3 < 2 for axis in (a, b))
        x, y = 3**a, 3**b
        for u, axis, tail, head, sign in ((v, a, v, v+x, s), (v+x, b, v+x, v+x+y, s),
                                           (v+y, a, v+y, v+x+y, -s), (v, b, v, v+y, -s)):
            links[u, axis][sign < 0].append((j, tail, head))
    simple, double = [], []
    for forward, backward in links.values():
        k = len(forward)
        assert k == len(backward) and k in (1, 2)
        options = []
        for swaps in product(range(k), repeat=2):
            # A swap at just one end has relative Weingarten coefficient -1/N.
            pairs = []
            for end, swap in enumerate(swaps, 1):
                for i, f in enumerate(forward):
                    g = backward[i ^ swap]
                    assert f[end] == g[end]
                    pairs.append(((f[0], f[end]), (g[0], g[end])))
            options.append((swaps[0] != swaps[1], pairs))
        if k == 1:
            simple.extend(options[0][1])
        else:
            double.append(options)
    return simple, double


def contract(faces):
    simple, double = matchings(faces)
    ordinary, singular = len(simple) // 2, len(double)
    # Each connected component carries one free color. Contract ordinary
    # links once. Subsequent copies of this forest fit in a small list.
    labels = {}

    def index(corner):
        return labels.setdefault(corner, len(labels))

    def identify(parent, pairs):
        for i, j in pairs:
            while parent[i] != i:
                i = parent[i]
            while parent[j] != j:
                j = parent[j]
            parent[i] = j

    base = list(range(4 * len(faces)))
    identify(base, [(index(a), index(b)) for a, b in simple])
    choices = [[(m, [(index(a), index(b)) for a, b in pairs]) for m, pairs in options]
               for options in double]
    assert len(labels) == len(base)
    powers = Counter()
    for assignment in product(*choices):
        parent = base.copy()
        mismatches = 0
        for mismatch, pairs in assignment:
            identify(parent, pairs)
            mismatches += mismatch
        loops = sum(i == j for i, j in enumerate(parent))
        powers[loops - mismatches] += (-1) ** mismatches
    return ordinary, singular, {k: a for k, a in powers.items() if a}


def check(faces, exponent, denominator):
    ordinary, singular, powers = contract(faces)
    assert prod(factorial(k) for k in Counter(faces).values()) == denominator
    assert singular == 7
    # W = N^(-ordinary) (N²-1)^(-singular) sum_r powers[r] N^r.
    expected = {ordinary - exponent + 2 * k:
                -4 * comb(singular - 1, k) * (-1) ** (singular - 1 - k)
                for k in range(singular)}
    assert powers == expected, powers
    print(f"{len(faces)} copies, {ordinary + singular} links, {singular} double, "
          f"{4**singular} pairings: W = -4 / (N^{exponent} (N² - 1)).")


if __name__ == "__main__":
    binary = SHEET + DISC + CAPS
    assert len({f[:3] for f in binary}) == len(binary) == 38
    check(SHEET + DISC + DISC, 26, 4)
    check(binary, 34, 1)
