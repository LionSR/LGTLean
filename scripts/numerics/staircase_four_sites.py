#!/usr/bin/env python3
"""The resonance of the Z2 gauge theory of arXiv:2004.07254 on four sites.

Finds, over the field of rational functions of f = J_f / J_a, the vectors and the certificates of
`LGTLean/Models/Z2Staircase/FourSitesMomentumZero.lean` and `FourSitesMomentumPi.lean`, prints them as
Lean code, and compares the law

    violation(s / lam) = 1 - cos(w0 s) cos(wpi s) + O(lam (1 + s))

of `LGT.Z2Staircase.exists_abs_violation_sub_le` with the exact evolution. The certificates are
checked by the Lean kernel, so that nothing in the proofs depends on this script.

Usage: staircase_four_sites.py [--lean | --check]      (needs numpy and sympy)
"""
import itertools
import sys
from math import lcm

import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix

L = 4
f = sp.Symbol("f")
FIELD = sp.QQ.frac_field(f)
# configurations: occupations of the sites, eigenvalues +-1 of tau^x on the links
CONFIGS = [(n, s) for n in itertools.product((0, 1), repeat=L) if sum(n) == 2
           for s in itertools.product((1, -1), repeat=L)]


def flip(s, l):
    return s[:l] + (-s[l],) + s[l + 1:]


def hop(n, l):
    k = (l + 1) % L
    if n[l] == n[k]:
        return None
    m = list(n)
    m[l], m[k] = n[k], n[l]
    return tuple(m)


def collect(pairs):
    r = {}
    for k, x in pairs:
        r[k] = r.get(k, 0) + x
    return r


def hopping(v):
    return collect(((m, flip(s, l)), x) for (n, s), x in v.items() for l in range(L)
                   if (m := hop(n, l)))


def field(v):
    return {(n, s): x * sum(s) for (n, s), x in v.items()}


def error(i, v):
    """The four parts of the error; those of c1 and c2 with a factor 2."""
    r = []
    for (n, s), x in v.items():
        for l in range(L):
            k = (l + 1) % L
            if i < 2 and (m := hop(n, l)):
                sg = (1 if i == 0 else -1) * (1 if n[k] else -1)
                r += [((m, s), x * s[l]), ((m, flip(s, l)), x * sg * s[l])]
            if i == 2 and n[l]:
                r.append(((n, flip(s, l)), x))
            if i == 3 and n[k]:
                r.append(((n, flip(s, l)), -x))
    return collect(r)


def shift(c):
    return tuple(tuple(p[(j - 1) % L] for j in range(L)) for p in c)


def orbits(sg):
    """Orbits of the translation that carry the eigenvalue sg."""
    seen, reps = set(), []
    for c in CONFIGS:
        if c in seen:
            continue
        o = [c]
        while (d := shift(o[-1])) != c:
            o.append(d)
        seen.update(o)
        if sg ** len(o) == 1:
            reps.append(o)
    return reps


def in_field(m):
    return DomainMatrix.from_Matrix(m).convert_to(FIELD)


def polysolve(a, x, rhs, deg):
    """u of degree deg with (a - f x) u = rhs, by comparison of coefficients."""
    m = a.shape[0]
    mat, b = sp.zeros(m * (deg + 2), m * (deg + 1)), sp.zeros(m * (deg + 2), 1)
    for k in range(deg + 1):
        mat[m * k:m * k + m, m * k:m * k + m] = a
        mat[m * (k + 1):m * (k + 2), m * k:m * k + m] = -x
    for k, r in enumerate(rhs):
        b[m * k:m * k + m, 0] = r
    red, piv = DomainMatrix.from_Matrix(mat.row_join(b)).convert_to(sp.QQ).to_sparse().rref()
    red = red.to_Matrix()
    if mat.shape[1] in piv:
        return None
    u = sp.zeros(mat.shape[1], 1)
    for i, q in enumerate(piv):
        u[q] = red[i, mat.shape[1]]
    return [u[m * k:m * k + m, 0] for k in range(deg + 1)]


def coeffs(v, d):
    return [sp.Matrix([sp.Poly(x, f).coeff_monomial(f ** k) for x in v]) for k in range(d + 1)]


def sector(sg):
    reps = orbits(sg)
    basis = [{c: sg ** a for a, c in enumerate(o)} for o in reps]
    comp = lambda v: sp.Matrix([v.get(o[0], 0) for o in reps])
    mat = lambda op: sp.Matrix.hstack(*[comp(op(b)) for b in basis])
    a, x = mat(hopping), mat(field)
    e = [mat(lambda v, i=i: error(i, v)) for i in range(4)]
    norm = sp.diag(*[len(o) for o in reps])
    ker = in_field(a - f * x).nullspace().to_Matrix().T
    gram = in_field((ker.T * norm * ker).applyfunc(sp.cancel)).inv().to_Matrix()
    proj = lambda v: (ker * (gram * (ker.T * norm * v))).applyfunc(sp.cancel)
    # the gauge-invariant state of energy zero, and its translate with the sign sg
    y0 = {}
    for n, s, v in [((1, 1, 0, 0), (1, -1, 1, 1), -1), ((1, 0, 0, 1), (1, 1, -1, 1), 1),
                    ((0, 1, 1, 0), (1, -1, -1, -1), 1), ((0, 0, 1, 1), (1, 1, 1, -1), -1)]:
        y0[n, s] = y0[n, tuple(-t for t in s)] = v
    y0[(0, 1, 0, 1), (1, -1, 1, -1)], y0[(0, 1, 0, 1), (-1, 1, -1, 1)] = -2 * f, 2 * f
    y = comp(collect(itertools.chain(y0.items(), ((shift(c), sg * v) for c, v in y0.items()))))
    return dict(reps=reps, a=a, x=x, e=e, norm=norm, proj=proj, y=y)


def code(c):
    return sum(int(c[1][j] == 1) << j for j in range(L)) + 16 * sum(c[0][j] << j for j in range(L))


def lean():
    for sg, name in ((1, "plus"), (-1, "minus")):
        d = sector(sg)
        z = [d["proj"](e * d["y"]) * sp.Rational(3, 2) for e in d["e"]]
        if sg == 1:
            parts = {"Z3": z[2], "Z4": z[3]}
            comb = [{}, {}, {"Z3": sp.Rational(2, 3)}, {"Z4": sp.Rational(2, 3)}]
        else:
            parts = {"Z": z[3]}
            comb = [{"Z": sp.Rational(4, 3) * f}] * 2 + [{"Z": -sp.Rational(2, 3)},
                                                        {"Z": sp.Rational(2, 3)}]
        vecs = {"Y": d["y"], **parts}
        halves = lambda vs: [[x * sp.Rational(len(o), 4) for x, o in zip(v, d["reps"])] for v in vs]
        poly = lambda p: "![%s]" % ", ".join(str(sp.Poly(p, f).coeff_monomial(f ** k))
                                             for k in range(4))

        def show(nm, vs):
            print(f"def {name}{nm} : Fin 3 → List (ℕ × ℤ) :=\n  ![" + ", ".join(
                "[" + ", ".join(f"({code(o[0])}, {x})" for x, o in zip(v, d["reps"]) if x) + "]"
                for v in vs) + "]\n")

        def certify(i, src, nm, target):
            rhs = d["e"][i] * vecs[src] - sum((c * vecs[k] for k, c in target.items()),
                                              sp.zeros(len(d["y"]), 1))
            for den in (sp.Integer(1), f, 1 + f ** 2, f * (1 + f ** 2)):
                t = (rhs * den).applyfunc(sp.cancel)
                if any(sp.fraction(x)[1].has(f) for x in t):
                    continue
                c = coeffs(t.applyfunc(sp.expand), 5)
                for deg in range(3):
                    if all(q.is_zero_matrix for q in c[deg + 2:]) and (
                            u := polysolve(d["a"], d["x"], c[:deg + 2], deg)):
                        break
                else:
                    continue
                break
            else:
                raise ValueError(nm)
            u = halves(u + [sp.zeros(len(d["y"]), 1)] * (2 - deg))
            (k, e), = target.items() or [("Y", sp.Integer(0))]
            e = sp.cancel(e * den)
            m = lcm(*[int(sp.Rational(x).q) for v in u for x in v],
                    *[int(sp.Rational(x).q) for x in sp.Poly(e, f).all_coeffs()])
            show(nm, [[x * m for x in v] for v in u])
            print(f"theorem isCert_{name}{nm} : IsCert {'1' if sg == 1 else '(-1)'} {i} "
                  f"{poly(den * m)} {name}{src} {poly(e * m)} {name}{k} {name}{nm} := by\n"
                  "  decide +kernel\n")

        for k, v in vecs.items():
            show(k, halves(coeffs(v, 2)))
        for i in range(4):
            certify(i, "Y", f"U{i + 1}", comb[i])
        yy = (d["y"].T * d["norm"] * d["y"])[0]
        for k, v in parts.items():
            for i in range(4):
                w = sp.cancel(((d["e"][i] * v).T * d["norm"] * d["y"])[0] / yy)
                certify(i, k, f"W{k[1:]}{i + 1}", {"Y": w} if w != 0 else {})


def check(ja=1.0, jf=0.54, c=(0.5110421, -0.4953434, 0.7695617, 0.2147396)):
    """The coefficients c are those of the source for chi = 1.84."""
    ix = {k: i for i, k in enumerate(CONFIGS)}

    def dense(op):
        m = np.zeros((len(ix),) * 2)
        for k, i in ix.items():
            for q, x in op({k: 1}).items():
                m[ix[q], i] += float(x)
        return m

    h0 = ja * dense(hopping) - jf * dense(field)
    h1 = sum(a * dense(lambda v, i=i: error(i, v)) for i, a in
             enumerate((c[0] / 2, c[1] / 2, c[2], c[3])))
    # g_j: 1 - (-1)^(j+1) s_{j-1} (-1)^{n_j} s_j, the site j = 0 being the site 1 of the source
    viol = np.array([np.mean([1 + (-1) ** j * s[j - 1] * (-1) ** n[j] * s[j] for j in range(L)])
                     for n, s in CONFIGS])
    psi = np.zeros(len(ix))
    d = 2 * jf / ja
    for (n, s), i in ix.items():
        if viol[i] == 0 and any(n[j] == n[(j + 1) % L] for j in range(L)):
            psi[i] = {(1, 1, 0, 0): -1, (1, 0, 0, 1): 1, (0, 1, 1, 0): 1, (0, 0, 1, 1): -1}[n]
    psi[ix[(0, 1, 0, 1), (1, -1, 1, -1)]], psi[ix[(0, 1, 0, 1), (-1, 1, -1, 1)]] = -d, d
    psi /= np.linalg.norm(psi)
    print("violation at t = 0:", viol @ psi ** 2, "  |H0 psi| =", np.linalg.norm(h0 @ psi))
    den = 3 * (ja ** 2 + jf ** 2)
    w0 = np.sqrt(4 * ja ** 2 * (c[2] ** 2 - c[2] * c[3] + c[3] ** 2) / den)
    wp = 2 * abs((c[0] + c[1]) * jf - (c[2] - c[3]) * ja) / np.sqrt(den)
    print(f"w0 = {w0:.4f}, wpi = {wp:.4f}, s* = pi / (w0 + wpi) = {np.pi / (w0 + wp):.4f}")
    s = np.linspace(0, 20, 401)
    law = 1 - np.cos(w0 * s) * np.cos(wp * s)
    for lam in (0.1, 0.03, 0.01, 0.003):
        e, u = np.linalg.eigh(h0 + lam * h1)
        t = np.array([viol @ abs(u @ (np.exp(-1j * e * q / lam) * (u.T @ psi))) ** 2 for q in s])
        print(f"lam = {lam}: max |violation - law| for s <= 20 is {abs(t - law).max():.4f}, "
              f"max violation {t.max():.4f}")


if __name__ == "__main__":
    lean() if "--lean" in sys.argv else check()
