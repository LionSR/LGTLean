"""Fragment counts for docs/conjectures/dynamics_candidates.md.

*Three-site dipole chain* (arXiv:1910.01137v2, line 153). Spin-1 chain, open, all three-site moves
that conserve charge and dipole moment. With e_i the sum of the first i charges, a move exchanges
the values e_i and e_(i+1), which differ by 1. So the subsequences of the even and of the odd
values are conserved. The script compares the largest fragment with binomial(L-1, (L-1)//2), and
the number of fragments with the numbers of values of three sets of conserved quantities: the two
subsequences with the total charge; the order of every two values that do not differ by 1; and the
quantities of arXiv:1910.06341v2, that is, the signs of the first charge, the last charge and the
defects, and the dipole moments of the regions between the defects.

*Confined PXP chain* (arXiv:2103.09773v1, eq. Heff4). Ring of L sites, no two neighbouring
excitations, hops 0 1 0 0 0 <-> 0 0 0 1 0. The script prints the largest fragment in the sector with
equal numbers of excitations on both sublattices, the sector, and 2^(L/2).
"""

from collections import Counter, defaultdict
from itertools import product
from math import comb


def components(states, moves):
    todo = set(states)
    while todo:
        start = todo.pop()
        stack, part = [start], [start]
        while stack:
            for t in moves(stack.pop()):
                if t in todo:
                    todo.remove(t)
                    stack.append(t)
                    part.append(t)
        yield part


def dipole(L):
    classes = defaultdict(list)
    for a in product((-1, 0, 1), repeat=3):
        classes[sum(a), a[1] + 2 * a[2]].append(a)
    other = {a: [b for b in c if b != a] for c in classes.values() for a in c}

    def moves(s):
        for i in range(L - 2):
            for b in other[s[i:i + 3]]:
                yield s[:i] + b + s[i + 3:]

    def fields(s):
        return [sum(s[:i]) for i in range(L)]

    def sequences(s):
        e = fields(s)
        return (tuple(x for x in e if x % 2 == 0), tuple(x for x in e if x % 2), sum(s))

    def orders(s):
        e = fields(s)
        v = sorted(set(e))
        return sum(s), frozenset(tuple(x for x in e if x in (a, b))
                                 for a in v for b in v if a <= b and b - a != 1)

    def defects(s):
        out, last, moment = [], 0, 0
        for i, q in enumerate(s):
            if q:
                out += [q] if not last else []
                if q == last:
                    out += [moment, q]
                    moment = 0
                moment += (i + 1) * q
                last = q
        return tuple(out + [moment, last])

    parts = list(components(product((-1, 0, 1), repeat=L), moves))
    counts = []
    for label in (sequences, orders, defects):
        values = [{label(s) for s in c} for c in parts]
        assert all(len(x) == 1 for x in values)
        counts.append(len(set().union(*values)))
    return max(map(len, parts)), len(parts), counts


def confined(L):
    def moves(s):
        for i in range(L):
            j = (i + 2) % L
            for a, b in ((i, j), (j, i)):
                t = s ^ 1 << a ^ 1 << b
                if s >> a & 1 and not s >> b & 1 and ok(t):
                    yield t

    def ok(s):
        return not s & (s << 1 | s >> (L - 1))

    even = sum(1 << i for i in range(0, L, 2))
    sector = [s for s in range(1 << L)
              if ok(s) and bin(s & even).count("1") == bin(s & ~even).count("1")]
    sizes = [len(c) for c in components(sector, moves)]
    return max(sizes), len(sector), Counter(sizes)[1]


if __name__ == "__main__":
    for n in range(3, 12):
        big, parts, labels = dipole(n)
        print(f"dipole L = {n}: largest {big}, binomial {comb(n - 1, (n - 1) // 2)}, "
              f"fragments {parts}, labels {labels}")
    for n in range(6, 21, 2):
        big, sec, frozen = confined(n)
        print(f"confined PXP L = {n}: largest {big}, sector {sec}, ratio {big / sec:.4f}, "
              f"2^(L/2) = {2 ** (n // 2)}, frozen {frozen}")
