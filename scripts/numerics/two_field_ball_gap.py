#!/usr/bin/env python3
"""The gap of the theory in two fields when a condition allows more than one value.

A ring of three links with values in Z_q and B = {-w, ..., w}, kappa = 2 w + 1:

    H = a sum_e (1 - P_e) + b (1 - 1_B(holonomy)) + J sum_v (1 - R_v) + h sum_e (1 - 1_B(g_e)).

For a link e with the ends v, v' and no value of large probability, the gap is at most about
a <P_e> + J (<R_v> + <R_v'>) in the ground state. In the Higgs regime this is small with kappa / q.
See docs/conjectures/large_group_two_fields.md, section 9, part G. Needs numpy and scipy.
"""
import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh


def run(q, w, a, b, J, h, n=3):
    shape = (q,) * n
    g = np.indices(shape)

    def in_ball(x):
        return np.minimum(x % q, (-x) % q) <= w

    potential = h * sum(1 - in_ball(g[i]) for i in range(n)) + b * (1 - in_ball(g.sum(0)))
    potential = potential + (a + J) * n

    def average(f, v):
        return sum(np.roll(np.roll(f, k, (v - 1) % n), -k, v) for k in range(q)) / q

    def apply(x):
        f = x.reshape(shape)
        out = potential * f
        for i in range(n):
            out = out - a * f.mean(axis=i, keepdims=True) - J * average(f, i)
        return out.ravel()

    size = q ** n
    ev, vec = eigsh(LinearOperator((size, size), matvec=apply, dtype=float), k=3, which="SA",
                    tol=1e-9)
    order = np.argsort(ev)
    ev, f = ev[order], vec[:, order[0]].reshape(shape)
    flux_free = q * (f.mean(axis=0) ** 2).sum()
    charge_free = sum((f * average(f, v)).sum() for v in (0, 1))
    atom = (f ** 2).sum(axis=tuple(range(1, n))).max()
    return ev[1] - ev[0], a * flux_free + J * charge_free, atom


if __name__ == "__main__":
    for h in (0.3, 6.0):
        for q, w in ((15, 0), (15, 1), (25, 1), (25, 2), (45, 2), (45, 4)):
            gap, bound, atom = run(q, w, 1, 1, 1, h)
            print(f"h={h} q={q} kappa/q={(2 * w + 1) / q:.3f} gap={gap:.4f} "
                  f"a<P>+J<R>+J<R'>={bound:.4f} largest probability of a value={atom:.3f}")
