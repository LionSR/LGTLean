"""Fragments of the pair-flip model on small graphs, for docs/conjectures/dynamics_candidates.md.

A configuration colours the sites with m colours. A move recolours an edge whose two ends have the
same colour. For each value of the conserved charges (the number of sites of each colour on one
sublattice minus that on the other) the script counts the classes of configurations that are not
frozen.
"""

import itertools
from collections import Counter


def grid(a, b):
    edges = [(x * b + y, (x + 1) * b + y) for x in range(a - 1) for y in range(b)]
    edges += [(x * b + y, x * b + y + 1) for x in range(a) for y in range(b - 1)]
    return a * b, edges, [(x + y) % 2 for x in range(a) for y in range(b)]


def classes(n, edges, side, m):
    seen, count, frozen = set(), Counter(), 0
    for start in itertools.product(range(m), repeat=n):
        if start in seen:
            continue
        if all(start[i] != start[j] for i, j in edges):
            frozen += 1
            continue
        seen.add(start)
        stack = [start]
        while stack:
            s = stack.pop()
            for i, j in edges:
                if s[i] == s[j]:
                    for c in range(m):
                        t = list(s)
                        t[i] = t[j] = c
                        t = tuple(t)
                        if t not in seen:
                            seen.add(t)
                            stack.append(t)
        charge = [0] * m
        for c, e in zip(start, side):
            charge[c] += 1 - 2 * e
        count[tuple(charge)] += 1
    return frozen, len(count), max(count.values())


if __name__ == "__main__":
    print("graph, m, frozen, charge sectors with other configurations, most classes in one of them")
    for a, b, m in ((2, 2, 3), (2, 3, 3), (2, 4, 3), (2, 5, 3), (3, 3, 3), (2, 3, 4), (2, 4, 4),
                    (3, 3, 2), (3, 4, 2)):
        print(f"{a}x{b}", m, *classes(*grid(a, b), m))
    hexagon = [(i, (i + 1) % 6) for i in range(6)]
    for m in (3, 4):
        print("hexagon", m, *classes(6, hexagon, [i % 2 for i in range(6)], m))
