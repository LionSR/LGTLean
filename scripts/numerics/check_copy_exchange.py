"""Exchange of two copies of a history below a surface of good cells.

Test of a step in docs/conjectures/large_group_two_fields.md, section 9 (part A): the history of the
gauge theory in two fields on a torus, for G = S_3, with the events

* renewal of a link, with a uniform new value,
* the event (v, x) of R_v: the links at v are moved by the gauge transformation x at v,
* marks of plaquettes (trivial holonomy) and of links (value one).

A history is valid if the constraint holds at every mark. The weight is a product of one factor for
each event, so a map of pairs of histories that is an involution, keeps the validity and keeps the
number of the events of each kind at each place and time (of the two copies together) preserves the
law. Three copies are drawn at random, with a band of good cells planted that is not flat; the
script computes the surface from the set of the cells that are good in all copies, exchanges two copies of
the same kind below it, line by line, and checks all this. It also runs two
wrong variants, which have to fail: one renewal in a slab instead of one in each half, and no
condition on neighbours. Random tests, not a proof.
In a clean cell each link is renewed in both halves of the slab with a value other than one, as in
LGTLean/Net/SurfaceExchange.lean.
"""
import itertools
import random
import sys

G = list(itertools.permutations(range(3)))
ONE = (0, 1, 2)


def mul(a, b):
    return tuple(a[b[i]] for i in range(3))


def inv(a):
    r = [0] * 3
    for i, x in enumerate(a):
        r[x] = i
    return tuple(r)


L, SLABS, K = 4, 7, 4  # K steps in a slab, K // 2 in each half
V = [(x, y) for x in range(L) for y in range(L)]
E = [(v, d) for v in V for d in (0, 1)]


def up(v, d):
    return ((v[0] + 1) % L, v[1]) if d == 0 else (v[0], (v[1] + 1) % L)


def links(p):
    return [(p, 0), (up(p, 0), 1), (up(p, 1), 0), (p, 1)]


def corners(p):
    return [p, up(p, 0), up(p, 1), up(up(p, 0), 1)]


CELLS_E = {e: [p for p in V if e in links(p)] for e in E}
CELLS_V = {v: [p for p in V if v in corners(p)] for v in V}
NEAR = {p: [((p[0] + i) % L, (p[1] + j) % L) for i in (-1, 0, 1) for j in (-1, 0, 1)] for p in V}


def nbrs(c):
    p, t = c
    return [(r, s) for s in (t - 1, t, t + 1) if 0 <= s < SLABS for r in NEAR[p] if (r, s) != c]


class History:
    """start[e]; at a step T first the events vert[v, T] = x, then new[e, T], then the marks."""

    def __init__(self):
        self.start, self.vert, self.new = {}, {}, {}
        self.mp, self.ml = set(), set()

    def values(self):
        """The values after the vertex events and after the renewals of every step."""
        g = dict(self.start)
        self.mid, self.val = [], []
        for T in range(SLABS * K):
            for v in V:
                x = self.vert.get((v, T))
                if x is not None and x != ONE:
                    for d in (0, 1):
                        g[v, d] = mul(x, g[v, d])
                        w = ((v[0] - 1) % L, v[1]) if d == 0 else (v[0], (v[1] - 1) % L)
                        g[w, d] = mul(g[w, d], inv(x))
            self.mid.append(dict(g))
            for e in E:
                if (e, T) in self.new:
                    g[e] = self.new[e, T]
            self.val.append(dict(g))
        return self

    def flat(self, p, T):
        a, b, c, d = (self.val[T][e] for e in links(p))
        return mul(a, b) == mul(d, c)

    def valid(self):
        return all(self.flat(p, T) for p, T in self.mp) and all(
            self.val[T][e] == ONE for e, T in self.ml)

    def kind(self, c, halves=True):
        p, t = c
        steps = range(t * K, (t + 1) * K)
        begin = self.start if t == 0 else self.val[t * K - 1]
        if all(begin[e] == ONE for e in links(p)) and all(
                self.mid[T][e] == ONE and self.val[T][e] == ONE for T in steps for e in links(p)):
            return "H"
        parts = [steps[:K // 2], steps[K // 2:]] if halves else [steps]
        if any((p, T) in self.mp for T in steps):
            return None
        for e in links(p):
            if any((e, T) in self.ml for T in steps):
                return None
            if not all(any(self.new.get((e, T), ONE) != ONE for T in part) for part in parts):
                return None
        return "C"

    def data(self):
        return (self.start, self.vert, self.new, self.mp, self.ml)


def draw(rng, target, halves=True):
    """A random valid history in which the cells of `target` satisfy the condition of their kind."""
    h = History()
    pv, pe = {}, {}
    for (p, t), k in target.items():
        pv.update({(v, t): k for v in corners(p)})
        pe.update({(e, t): k for e in links(p)})
    h.start = {e: ONE if pe.get((e, 0)) == "H" else rng.choice(G) for e in E}
    for t in range(SLABS):
        for i in range(K):
            T = t * K + i
            for v in V:
                if rng.random() < 0.25:
                    h.vert[v, T] = ONE if pv.get((v, t)) == "H" else rng.choice(G)
            for e in E:
                if pe.get((e, t)) == "H":
                    if rng.random() < 0.3:
                        h.new[e, T] = ONE
                elif i == K - 1 and pe.get((e, t + 1)) == "H":
                    h.new[e, T] = ONE
                elif rng.random() < 0.35:
                    h.new[e, T] = rng.choice(G + [ONE] * 6)
    for (e, t), k in pe.items():
        if k == "C":
            for part in [range(K // 2), range(K // 2, K)] if halves else [range(K)]:
                if all(h.new.get((e, t * K + i), ONE) == ONE for i in part):
                    last = pe.get((e, t + 1)) == "H" and len(part) > 1
                    T = t * K + rng.choice(list(part)[:-1] if last else list(part))
                    h.new[e, T] = rng.choice(G[1:])
    h.values()
    for T in range(SLABS * K):
        t = T // K
        for p in V:
            if h.flat(p, T) and rng.random() < 0.5 and target.get((p, t)) != "C":
                h.mp.add((p, T))
        for e in E:
            if h.val[T][e] == ONE and rng.random() < 0.5 and pe.get((e, t)) != "C":
                h.ml.add((e, T))
    return h


def targets(rng, kind, planted, rest):
    """The kind `kind` in a band, and cells of both kinds elsewhere, next to the band too."""
    target = dict.fromkeys(planted, kind)
    lines = {(v, t): kind for p, t in planted for v in corners(p)}
    for p, t in rng.sample(rest, len(rest)):
        k = rng.choice("HC")
        if rng.random() < 0.4 and all(lines.get((v, t), k) == k for v in corners(p)):
            target[p, t] = k
            lines.update({(v, t): k for v in corners(p)})
    return target


def good_cells(hs, halves=True, pairs=True):
    good, kinds = None, []
    for h in hs:
        k = {(p, t): h.kind((p, t), halves) for p in V for t in range(SLABS)}
        kinds.append(k)
        g = {c for c in k if k[c] and (not pairs or all(
            k[d] is None or k[d] == k[c] for d in nbrs(c)))}
        good = g if good is None else good & g
    return good, kinds


def component(seeds, allowed):
    seen, todo = set(seeds), list(seeds)
    while todo:
        for d in nbrs(todo.pop()):
            if d in allowed and d not in seen:
                seen.add(d)
                todo.append(d)
    return seen


def surface(good):
    """The labels: B below, S the surface, A above; None if no surface separates."""
    cells = {(p, t) for p in V for t in range(SLABS)}
    bottom = {c for c in cells if c[1] == 0}
    top = {c for c in cells if c[1] == SLABS - 1}
    bad = component(bottom, cells - good)
    if bad & top:
        return None
    rest = component(top, cells - bad)
    S = {c for c in rest if any(d in bad for d in nbrs(c))}
    if S & top:
        return None
    return {c: "S" if c in S else "A" if c in rest else "B" for c in cells}


def line(label, cells):
    """For a line in time: for each half slab, if it is exchanged."""
    lab = []
    for t in range(SLABS):
        s = {label[p, t] for p in cells}
        assert not ("A" in s and "B" in s)
        lab.append("B" if "B" in s else "A" if "A" in s else "S")
    flag, t = [], 0
    while t < SLABS:
        if lab[t] != "S":
            flag.append((lab[t] == "B",) * 2)
            t += 1
            continue
        u = t
        while lab[u] == "S":
            u += 1
        lo, hi = lab[t - 1] == "B", lab[u] == "B"
        flag.append((lo, hi))
        flag += [(hi, hi)] * (u - t - 1)
        t = u
    return flag


def exchange(h, k, label):
    """The pair of histories after the exchange."""
    a, b = History(), History()
    fl_v = {v: line(label, CELLS_V[v]) for v in V}
    fl_e = {e: line(label, CELLS_E[e]) for e in E}
    half = lambda T: (T // K, int(T % K >= K // 2))
    for src, same, other in ((h, a, b), (k, b, a)):
        for e in E:
            (other if fl_e[e][0][0] else same).start[e] = src.start[e]
        for (v, T), x in src.vert.items():
            t, i = half(T)
            (other if fl_v[v][t][i] else same).vert[v, T] = x
        for (e, T), x in src.new.items():
            t, i = half(T)
            (other if fl_e[e][t][i] else same).new[e, T] = x
        for e, T in src.ml:
            t, i = half(T)
            (other if fl_e[e][t][i] else same).ml.add((e, T))
        for p, T in src.mp:
            (other if label[p, T // K] == "B" else same).mp.add((p, T))
    return a.values(), b.values()


def places(h):
    return [sorted(h.vert), sorted(h.new), sorted(h.mp), sorted(h.ml)]


def one_test(rng, halves=True, pairs=True):
    """None: no surface or no agreeing pair; else the list of the checks that fail."""
    height = {p: rng.choice((1, 2, 3)) for p in V}
    planted = {(p, t) for p in V for t in range(height[p], max(height[r] for r in NEAR[p]) + 2)}
    rest = [(p, t) for p in V for t in range(1, SLABS) if (p, t) not in planted]
    hs = [draw(rng, targets(rng, rng.choice("HC"), planted, rest), halves) for _ in range(3)]
    assert all(h.valid() for h in hs)
    good, kinds = good_cells(hs, halves, pairs)
    label = surface(good)
    if label is None:
        return None
    S = [c for c in label if label[c] == "S"]
    fails = []
    if component(S[:1], set(S)) != set(S):
        fails.append("surface not connected")
    if any(len({k[c] for c in S}) != 1 for k in kinds):
        return fails + ["two kinds on the surface"]
    kd = [k[S[0]] for k in kinds]
    i, j = next((i, j) for i, j in ((0, 1), (0, 2), (1, 2)) if kd[i] == kd[j])
    a, b = exchange(hs[i], hs[j], label)
    if not (a.valid() and b.valid()):
        fails.append("not valid")
    if [sorted(x + y) for x, y in zip(places(a), places(b))] != [
            sorted(x + y) for x, y in zip(places(hs[i]), places(hs[j]))]:
        fails.append("events not kept")
    new = list(hs)
    new[i], new[j] = a, b
    good2, kinds2 = good_cells(new, halves, pairs)
    if good2 != good:
        fails.append("good cells changed")
    if any(k2[c] != k[c] for k, k2 in zip(kinds, kinds2) for c in S):
        fails.append("kinds on the surface changed")
    c, d = exchange(a, b, label)
    if c.data() != hs[i].data() or d.data() != hs[j].data():
        fails.append("not an involution")
    if a.start != hs[j].start or b.start != hs[i].start:
        fails.append("start not exchanged")
    if a.val[-1] != hs[i].val[-1] or b.val[-1] != hs[j].val[-1]:
        fails.append("end changed")
    steps = len({t for p, t in S})
    return fails, kd[i], steps


def run(n, seed, **kw):
    rng = random.Random(seed)
    count, used, bad, flat = {}, {"H": 0, "C": 0}, 0, 0
    for _ in range(n):
        r = one_test(rng, **kw)
        if r is None:
            continue
        fails, kind, steps = r if isinstance(r, tuple) else (r, None, 0)
        if kind:
            used[kind] += 1
            flat += steps == 1
        bad += bool(fails)
        for f in fails:
            count[f] = count.get(f, 0) + 1
    print(f"{kw or 'as in the note'}: {used} exchanges, {flat} flat surfaces, {bad} with a failure",
          count)
    return bad


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    failures = run(n, 1)
    found = [run(n, 2, halves=False), run(n, 3, pairs=False)]
    if failures:
        print("FAILED: the exchange of the note")
    elif not all(found):
        print("no failure of the exchange; too few samples to see that a wrong variant fails")
    else:
        print("ok")
    sys.exit(failures > 0)
