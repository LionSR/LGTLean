"""Fragments of the bilayer dimer model of arXiv:2011.10055, for dynamics_candidates.md.

Two layers of a square lattice on an open cylinder of length X and circumference Y (or an open
rectangle), with one dimer at every site and the flips of pairs of parallel dimers in all
plaquettes. The script counts the connected components and the values of the flux W and of the
chiral subcharges Q_phi of the source. For the shortest cylinder with several components for one
value it prints two frozen states. From such a pair, separated by frozen pieces, it builds 2^n
frozen states with the same values on a cylinder of length 4 n.
"""

import itertools

from collections import Counter, defaultdict

STEPS = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1))


def neighbour(s, d, X, Y, periodic):
    x, y, z = s
    dx, dy, dz = STEPS[d]
    if dz:
        return x, y, 1 - z
    x, y = x + dx, y + dy
    if periodic:
        y %= Y
    return (x, y, z) if 0 <= x < X and 0 <= y < Y else None


def states(X, Y, periodic):
    """All coverings, as the direction of the dimer at every site of the even sublattice."""
    sites = [(x, y, z) for x in range(X) for y in range(Y) for z in range(2)]
    even = [s for s in sites if sum(s) % 2 == 0]
    index = {s: k for k, s in enumerate(even)}
    out = []

    def rec(covered, dirs):
        s = next((s for s in sites if s not in covered), None)
        if s is None:
            out.append(tuple(dirs[e] for e in even))
            return
        for d in range(5):
            t = neighbour(s, d, X, Y, periodic)
            if t is None or t in covered:
                continue
            a, da = (s, d) if s in index else (t, d if d == 4 else d ^ 1)
            rec(covered | {s, t}, {**dirs, a: da})

    rec(frozenset(), {})
    return even, index, out


def label(state, index, X, Y, periodic):
    """The flux and the nonzero chiral subcharges."""
    d = {s[:2]: state[k] for s, k in index.items()}

    def crossing(x, y):
        up = y + 1 if y + 1 < Y else (0 if periodic else None)
        return (d[x, y] == 2) - (up is not None and d[x, up] == 3)

    charges = defaultdict(int)
    for y in range(Y):
        phi = 0
        for x in range(X):
            if d[x, y] == 4:
                charges[phi] += (-1) ** (x + y)
            phi += crossing(x, y)
    flux = sum(crossing(x, 0) for x in range(X))
    return flux, tuple(sorted((k, v) for k, v in charges.items() if v))


def flips(state, even, index, X, Y, periodic):
    for k, a in enumerate(even):
        d = state[k]
        for e in range(5):
            if e == d or (d // 2 == e // 2 and d != 4 and e != 4):
                continue
            t, p = neighbour(a, e, X, Y, periodic), neighbour(a, d, X, Y, periodic)
            if t is None:
                continue
            b = neighbour(p, e, X, Y, periodic)
            if b is None or neighbour(t, d, X, Y, periodic) != b:
                continue
            if neighbour(b, state[index[b]], X, Y, periodic) == t:
                new = list(state)
                new[k], new[index[b]] = e, 4 if e == 4 else e ^ 1
                yield tuple(new)


def family(n):
    """The 2^n states of the cylinder of length 4 n and circumference 4 built from frozen blocks."""
    even, index, S = states(2, 4, True)
    frozen = defaultdict(list)
    for s in S:
        if not any(True for _ in flips(s, even, index, 2, 4, True)):
            frozen[label(s, index, 2, 4, True)].append({e: s[k] for k, e in enumerate(even)})
    pair, wall = frozen[-1, ((-1, 1), (0, -1))], frozen[-2, ()][0]
    X = 4 * n
    big = [(x, y, z) for x in range(X) for y in range(4) for z in range(2) if (x + y + z) % 2 == 0]
    index = {s: k for k, s in enumerate(big)}
    for choice in itertools.product(pair, repeat=n):
        blocks = [b for c in choice for b in (c, wall)]
        d = {(x + 2 * i, y, z): v for i, b in enumerate(blocks) for (x, y, z), v in b.items()}
        yield tuple(d[e] for e in big), big, index, X


def main():
    shown = False
    for X, Y, periodic in ((1, 4, True), (2, 4, True), (3, 4, True), (2, 6, True), (4, 3, False)):
        even, index, S = states(X, Y, periodic)
        seen, components = {}, []
        for s in S:
            if s in seen:
                continue
            seen[s] = len(components)
            stack, members = [s], [s]
            while stack:
                for t in flips(stack.pop(), even, index, X, Y, periodic):
                    if t not in seen:
                        seen[t] = len(components)
                        stack.append(t)
                        members.append(t)
            components.append(members)
        labels = [{label(s, index, X, Y, periodic) for s in c} for c in components]
        assert all(len(v) == 1 for v in labels)
        count = Counter(next(iter(v)) for v in labels)
        print(f"X = {X}, Y = {Y}, {'cylinder' if periodic else 'rectangle'}: states {len(S)}, "
              f"components {len(components)}, labels {len(count)}")
        several = [v for v, n in count.items() if n > 1]
        if several and not shown:
            shown = True
            v = several[0]
            print("  flux and subcharges", v)
            for c, w in zip(components, labels):
                if v in w and len(c) == 1:
                    names = "+x -x +y -y z".split()
                    print("  frozen:", {e: names[c[0][k]] for k, e in enumerate(even)})
    for n in range(1, 6):
        frozen, values = 0, set()
        for state, even, index, X in family(n):
            frozen += not any(True for _ in flips(state, even, index, X, 4, True))
            values.add(label(state, index, X, 4, True))
        print(f"X = {4 * n}, Y = 4: {frozen} frozen states of the family, labels {len(values)}")


if __name__ == "__main__":
    main()
