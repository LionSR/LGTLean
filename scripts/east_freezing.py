"""Frozen sites of the particle-conserving East model, for docs/conjectures/dynamics_candidates.md.

A particle hops between the sites l and l + 1 if there is a particle on one of the sites
l - r, ..., l - 1. The first part compares, for all configurations of small open chains, the sites
that never change in a sector with those given by the records of the walk that goes up by r at a
particle and down by 1 at a hole. The second part samples long chains.
"""

import itertools
import random
from fractions import Fraction
from math import comb


def sectors(L, N, r):
    seen = set()
    for start in itertools.combinations(range(1, L + 1), N):
        if start in seen:
            continue
        seen.add(start)
        stack, sector = [start], []
        while stack:
            c = stack.pop()
            sector.append(set(c))
            s = set(c)
            for l in range(1, L):
                if (l in s) != (l + 1 in s) and any(l - d in s for d in range(1, r + 1)):
                    t = tuple(sorted(s ^ {l, l + 1}))
                    if t not in seen:
                        seen.add(t)
                        stack.append(t)
        yield sector


def records(s, L, r):
    level = low = 0
    out = set()
    for i in range(1, L + 1):
        level += r if i in s else -1
        if level < low:
            low = level
            out.add(i)
    return out


def predicted(s, L, r):
    """Sites near a record, first particles after a record, and the undetermined end of the chain."""
    rec = records(s, L, r)
    holes = {j for j in range(1, L + 1) if any(i in rec for i in range(j, j + r + 1))}
    first = {j for j in range(1, L + 1) if (j == 1 or j - 1 in rec) and j not in rec}
    full = {j for j in range(1, L + 1) if all(k in s for k in range(j, L + 1))}
    return holes, first, full


def check(L, N, r):
    total = Fraction(0)
    for sector in sectors(L, N, r):
        assert len({frozenset(records(s, L, r)) for s in sector}) == 1
        always = {j for j in range(1, L + 1) if all(j in s for s in sector)}
        never = {j for j in range(1, L + 1) if all(j not in s for s in sector)}
        for s in sector:
            holes, first, full = predicted(s, L, r)
            assert holes <= never and never <= holes | set(range(L - r + 1, L + 1))
            assert first <= always and always <= first | full
        total += len(sector) * (len(always) + len(never))
    return total / comb(L, N) / L


def sample(L, n, r, rng):
    s = set(rng.sample(range(1, L + 1), int(n * L)))
    rec = records(s, L, r)
    holes, last = 0, None
    for i in rec:
        holes += 1 if i - 1 in rec or i == 1 else r + 1
    first = sum(1 for i in rec | {0} if i < L and i + 1 not in rec)
    return (holes + first) / L


if __name__ == "__main__":
    for r in (1, 2, 3):
        for L in range(2, 12):
            for N in range(L + 1):
                check(L, N, r)
    print("the sites that never change agree with the records for r = 1, 2, 3 and L <= 11")
    rng = random.Random(1)
    print("r, density, sampled fraction of frozen sites, 1 - ((r + 1) n)^2")
    for r, n in ((1, 0.2), (1, 0.4), (1, 0.6), (2, 0.1), (2, 0.3), (2, 0.4)):
        print(r, n, round(sample(400000, n, r, rng), 4), round(max(0, 1 - ((r + 1) * n) ** 2), 4))
