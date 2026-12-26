"""Checks of the tree refinement of the planar one-link integral (arXiv:2611.11670,
eq. gww-tree-refinement) in exact arithmetic: the numerators of R_s from the differential recursion
against a count of the description trees of type (2,2) by the statistic nu."""
from fractions import Fraction
from functools import lru_cache
from math import comb

S_MAX = 18


@lru_cache(None)
def forests(n):
    """Nonempty description forests with n vertices: {(sum of root labels, nu): number}."""
    out = {}
    for k in range(1, n + 1):  # vertices of the first tree
        rest = {(0, 0): 1} if k == n else forests(n - k)
        for (label, a), c in trees(k - 1).items():
            for (total, b), d in rest.items():
                key = (total + label, a + b)
                out[key] = out.get(key, 0) + c * d
    return out


@lru_cache(None)
def trees(n):
    """Trees with n vertices below the root: {(label of the root, nu): number}."""
    if n == 0:
        return {(2, 1): 1}
    out = {}
    for (total, a), c in forests(n).items():
        for label in range(2, total + 3):
            key = (label, a + (label == total + 2))
            out[key] = out.get(key, 0) + c
    return out


def tree_row(s):
    """Number of description trees with s edges and nu = n + 2, n = 0, 1, ..."""
    row = [0] * s
    for (_, a), c in forests(s).items():
        row[a - 1] += c  # the root adds one to nu
    return row


def numerator_row(s):
    """Coefficients of B_s(z), R_s(u) = u B_s(-u) / (1 + u)^(3 s + 1)."""
    size = 6 * s + 8
    r = [Fraction(0)] + [Fraction((-1) ** (m + 1)) for m in range(1, size)]
    for n in range(1, s + 1):
        r = [Fraction(0)] + [r[m + 2] * m * (m + 1) * (m + 2) / (n * (n + 1) * (2 * n + 1))
                             for m in range(1, len(r) - 2)]
    num = [sum(r[i] * comb(3 * s + 1, j - i) for i in range(1, j + 1)) for j in range(1, 3 * s + 3)]
    assert not any(num[s:])
    return [c * (-1) ** i for i, c in enumerate(num[:s])]


for s in range(1, S_MAX + 1):
    assert tree_row(s) == numerator_row(s), s
print(f"tree counts and numerators agree for s <= {S_MAX}; row 5: {tree_row(5)}")
