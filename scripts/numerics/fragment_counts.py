"""Fragment counts for docs/conjectures/dynamics_candidates.md.

*Three-site dipole chain* (arXiv:1910.01137v2, line 153). Spin-1 chain, open, all three-site moves
that conserve charge and dipole moment. With e_i the sum of the first i charges, a move exchanges
the values e_i and e_(i+1), which differ by 1. So the subsequences of the even and of the odd
values are conserved. The script compares the largest fragment with binomial(L-1, (L-1)//2), and
the fragments with the classes of equal subsequences and equal total charge.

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

    def label(s):
        e = [sum(s[:i]) for i in range(1, L)]
        return (tuple(x for x in e if x % 2 == 0), tuple(x for x in e if x % 2), sum(s))

    parts = list(components(product((-1, 0, 1), repeat=L), moves))
    labels = [{label(s) for s in c} for c in parts]
    assert all(len(x) == 1 for x in labels)
    return max(map(len, parts)), len(parts), len(set().union(*labels))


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
    for n in range(3, 11):
        big, parts, labels = dipole(n)
        print(f"dipole L = {n}: largest {big}, binomial {comb(n - 1, (n - 1) // 2)}, "
              f"fragments {parts}, labels {labels}")
    for n in range(6, 21, 2):
        big, sec, frozen = confined(n)
        print(f"confined PXP L = {n}: largest {big}, sector {sec}, ratio {big / sec:.4f}, "
              f"2^(L/2) = {2 ** (n // 2)}, frozen {frozen}")
