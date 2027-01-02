#!/usr/bin/env python3
"""Combinatorics of the histories on (Z/L)^d with cubes as cells, d = 3.

Checks for docs/conjectures/large_group_quantum_transition.md, section 3.10.

1. Exact: among all assignments of the types O, D to the links of one cube, and all sets of flat
   faces that are possible for them, the least loss of energy of a cube that is not good.
2. Random histories of links with values in Z_2, Z_3, S_3: the number of the marked cuts is at most
   2 (1 + 3k) S + |E|; the energy inequality with the mixed and the excited plaquettes; and every
   bad cube contains a bad plaquette, which has one of the five reasons of Lemma 3.5.
"""
import itertools
import random
from fractions import Fraction


def cube_loss():
    """Least loss at a = b = 1 (the place of the kink for d = 3), in units of b."""
    corners = list(itertools.product((0, 1), repeat=3))
    links = [(x, m) for x in corners for m in range(3) if x[m] == 0]
    index = {e: i for i, e in enumerate(links)}

    def step(x, m):
        return tuple(x[i] + (i == m) for i in range(3))
    faces = [[index[x, m], index[step(x, m), n], index[step(x, n), m], index[x, n]]
             for x in corners for m in range(3) for n in range(m + 1, 3) if x[m] == x[n] == 0]
    assert len(links) == 12 and len(faces) == 6
    best = {}
    for types in itertools.product((0, 1), repeat=12):  # 1 is the type O
        full = [f for f in faces if all(types[e] for e in f)]
        if sum(types) == 12:
            # five flat faces make the sixth one flat, so at most four are flat in a bad cube
            n_flat, kind = 4, 'all O, not all flat'
        elif sum(types) == 0:
            continue
        else:
            n_flat, kind = len(full), 'both types'
        value = Fraction(n_flat, 2) + Fraction(12 - sum(types), 4)
        loss = 3 - value
        mixed = sum(0 < sum(types[e] for e in f) < 4 for f in faces)
        assert loss >= Fraction(mixed, 8)
        best[kind] = min(best.get(kind, loss), loss)
    return best


def group(name):
    if name.startswith('Z'):
        n = int(name[1:])
        return list(range(n)), lambda a, b: (a + b) % n, lambda a: -a % n, 0
    elements = list(itertools.permutations(range(3)))
    return (elements, lambda a, b: tuple(a[b[i]] for i in range(3)),
            lambda a: tuple(sorted(range(3), key=lambda i: a[i])), (0, 1, 2))


def histories(name, L, slabs, r, rng, rate, bias):
    elements, mul, inv, one = group(name)
    d, k = 3, 4
    sites = list(itertools.product(range(L), repeat=d))
    links = [(x, m) for x in sites for m in range(d)]

    def step(x, m):
        return tuple((x[i] + (i == m)) % L for i in range(d))
    plaqs = [(x, m, n) for x in sites for m in range(d) for n in range(m + 1, d)]
    bd = {p: [(p[0], p[1]), (step(p[0], p[1]), p[2]), (step(p[0], p[2]), p[1]), (p[0], p[2])]
          for p in plaqs}
    at = {e: [] for e in links}
    for p in plaqs:
        for e in bd[p]:
            at[e].append(p)
    assert all(len(v) == k for v in at.values())

    def flat(p, g):
        a, b, c, e = (g[x] for x in bd[p])
        return mul(mul(a, b), mul(inv(c), inv(e))) == one
    g = {e: one if rng.random() < bias else rng.choice(elements) for e in links}
    conf, cuts, special, start = [dict(g)], set(), set(), dict(g)
    for t in range(slabs * r):
        if t % r == 0:
            start = dict(g)
        for e in links:
            if rng.random() < rate:
                if rng.random() < bias:  # a value that makes a plaquette flat
                    p = rng.choice(at[e])
                    for v in elements:
                        g[e] = v
                        if flat(p, g):
                            break
                else:
                    g[e] = rng.choice(elements)
                cuts.add((e, t))
                if g[e] == start[e] or any(flat(p, g) for p in at[e]):
                    special.add((e, t))
        conf.append(dict(g))
    R = slabs * r
    flats = [{p for p in plaqs if flat(p, c)} for c in conf]
    ordered = {}
    for e in links:
        bounds = [0] + [t + 1 for (t) in range(R) if (e, t) in cuts] + [R + 1]
        for lo, hi in zip(bounds, bounds[1:]):
            o = any(p in flats[t] for t in range(lo, hi) for p in at[e])
            for t in range(lo, hi):
                ordered[e, t] = o
    marked = {(e, t) for e, t in cuts if ordered[e, t] or ordered[e, t + 1]}
    assert len(marked) <= 2 * (1 + 3 * k) * len(special) + len(links)
    a = b = 1  # b k / 4 = a
    for t in range(R + 1):
        n_d = sum(not ordered[e, t] for e in links)
        o = {p: sum(ordered[e, t] for e in bd[p]) for p in plaqs}
        mix = sum(0 < v < 4 for v in o.values())
        exc = sum(o[p] == 4 and p not in flats[t] for p in plaqs)
        assert 4 * (b * len(flats[t]) + a * n_d) <= 4 * a * len(links) - b * mix - 4 * b * exc

    def reason(p, n):
        times, es = range(n * r, (n + 1) * r + 1), bd[p]
        slots = range(n * r, (n + 1) * r)
        if all(conf[t][e] == conf[n * r][e] for t in times for e in es) and p in flats[n * r]:
            return 'ordered'
        if all(conf[(n + 1) * r][e] != conf[n * r][e] for e in es) and \
                not any(p in flats[t] for t in times):
            return 'disordered'
        if any((e, t) in marked for e in es for t in slots):
            return 'marked cut'
        o = [ordered[e, n * r + 1] for e in es]
        if any(o) and not all(o):
            return 'both types'
        if all(o):
            assert not any(p in flats[t] for t in times)
            return 'not flat'
        if any(all((e, t) not in cuts for t in slots) for e in es):
            return 'no cut'
        assert any((e, t) in special for e in es for t in slots)
        return 'special cut'
    count = {}
    for n in range(slabs):
        kind = {p: reason(p, n) for p in plaqs}
        for v in kind.values():
            count[v] = count.get(v, 0) + 1
        for x in sites:
            cube = {(y, m, q) for m in range(d) for q in range(m + 1, d)
                    for s in range(d) if s not in (m, q) for y in (x, step(x, s))}
            kinds = {kind[p] for p in cube}
            if kinds <= {'ordered', 'disordered'}:
                assert len(kinds) == 1
                count['good cubes'] = count.get('good cubes', 0) + 1
            else:
                count['bad cubes'] = count.get('bad cubes', 0) + 1
    return count


def main():
    for kind, loss in cube_loss().items():
        print(f'least loss of a cube, {kind}: {loss} b of 3 b')
    rng, total = random.Random(1), {}
    for name in ('Z2', 'Z3', 'S3'):
        for L in (2, 3):
            for _ in range(60):
                rate, bias = rng.choice((0.02, 0.1, 0.4, 0.9)), rng.choice((0, 0.3, 0.9, 1))
                for key, v in histories(name, L, 3, rng.choice((1, 3)), rng, rate, bias).items():
                    total[key] = total.get(key, 0) + v
    print('random histories:', dict(sorted(total.items())))


if __name__ == '__main__':
    main()
