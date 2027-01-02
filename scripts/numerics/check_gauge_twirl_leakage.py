"""Gauge violation of a Trotter circuit with gauge transformations between its layers.

The 8-qubit circuit V(t/2) exp(-i a.G) V(t/2) of arXiv:2606.20242 (Fig. 3), for every gauge-invariant
product state, as a power series in t over Q(i) up to t^6; no floating-point numbers. Compared are
a = 0 ("naive"), the exact average over all angles a, and the average over the four angle sets of
the source. The columns are the probability of leaving the sector G = 0, and the averages of G_1, G_2.

H_F is a sum of four Pauli strings per link; the source does not say in the text how it is divided
into H_1 and H_2. The option --all runs the three possible divisions, by default only the first,
H_1 = tau^x (S^x S^x + S^y S^y), is run.
"""
from __future__ import annotations

import itertools
import sys
from fractions import Fraction as F

n=4;K=6
def cm(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
# basis: tuple of bits, 0 -> Z=+1. qubits 2i matter, 2i+1 link
def pauli(string,b): # list of (qubit,'X'|'Y'|'Z')
    c=(F(1),F(0)); b=list(b)
    for q,p in string:
        if p=='Z': c=cm(c,(F(-1 if b[q] else 1),F(0)))
        elif p=='X': b[q]^=1
        else: c=cm(c,(F(0),F(-1 if b[q] else 1))); b[q]^=1
    return tuple(b),c
S=lambda i:2*(i%n);T=lambda i:2*(i%n)+1
def strings(i):
    s, t, r = S(i), T(i), S(i + 1)
    return {
        "a": (1, [(t, "X"), (s, "X"), (r, "X")]),
        "b": (1, [(t, "X"), (s, "Y"), (r, "Y")]),
        "c": (1, [(t, "Y"), (s, "X"), (r, "Y")]),
        "d": (-1, [(t, "Y"), (s, "Y"), (r, "X")]),
    }


H3 = [(1, [(T(i), "Z")]) for i in range(n)] + [((-1) ** (i + 1), [(S(i), "Z")]) for i in range(n)]


def layers(division):
    """The order of Fig. 3: H_1 odd, H_1 even, H_2 odd, H_2 even, H_3."""
    out = [[strings(i)[x] for i in links for x in part]
           for part in division for links in ((0, 2), (1, 3))]
    return out + [H3]


L = layers(("ab", "cd"))


def add(d,b,c):
    x=d.get(b,(0,0)); x=(x[0]+c[0],x[1]+c[1])
    if x==(0,0): d.pop(b,None)
    else: d[b]=x
def app(H,v):
    o={}
    for b,c in v.items():
        for k,s in H:
            b2,c2=pauli(s,b); z=cm(c,c2); add(o,b2,(z[0]*k,z[1]*k))
    return o
def expapply(H,ser,h): # exp(-i h t H)
    out=[{} for _ in range(K+1)]
    cur=[dict(v) for v in ser]
    fac=(F(1),F(0))
    for j in range(K+1):
        for d in range(K+1-j):
            for b,c in cur[d].items(): add(out[d+j],b,cm(c,fac))
        cur=[app(H,v) for v in cur]; fac=cm(fac,(F(0),-h/(j+1)))
    return out
def layer(ser,h=F(1,2)):
    for H in L: ser=expapply(H,ser,h)
    return ser
def sec(b):
    z=lambda q:-1 if b[q] else 1
    return tuple((z(T(i-1))-z(T(i))+z(S(i))+(-1)**(i+1))//2 for i in range(n))
def split(ser):
    o={}
    for d,v in enumerate(ser):
        for b,c in v.items(): o.setdefault(sec(b),[{} for _ in range(K+1)])[d][b]=c
    return o
def prob(ser): # sector -> poly
    p={}
    for d in range(K+1):
        for e in range(K+1-d):
            for b,c in ser[d].items():
                x=ser[e].get(b)
                if x: p.setdefault(sec(b),[F(0)]*(K+1))[d+e]+=c[0]*x[0]+c[1]*x[1]
    return p
def summ(p):
    leak=[sum((v[k] for s,v in p.items() if any(s)),F(0)) for k in range(K+1)]
    g=[[sum((v[k]*s[i] for s,v in p.items()),F(0)) for k in range(K+1)] for i in range(n)]
    return leak,g
sh=lambda P:' + '.join(f"{c} t^{k}" for k,c in enumerate(P) if c) or '0'
I4=[(1,0),(0,-1),(-1,0),(0,1)]
def add_prob(p, q, c=1):
    for s, v in q.items():
        w = p.setdefault(s, [F(0)] * (K + 1))
        p[s] = [x + c * y for x, y in zip(w, v)]


def run(b):
    start = [{b: (F(1), F(0))}] + [{} for _ in range(K)]
    first = layer(start)
    naive = prob(layer(first))
    exact, average, circuits = {}, {}, []
    for part in split(first).values():
        add_prob(exact, prob(layer(part)))
    for shift in range(4):
        angles = [1 + 2 * ((i + shift) % 4) for i in range(4)]  # in units of pi/4
        turned = [{x: cm(c, I4[(sum(p * q for p, q in zip(sec(x), angles)) // 2) % 4])
                   for x, c in v.items()} for v in first]
        circuits.append(prob(layer(turned)))
        add_prob(average, circuits[-1], F(1, 4))
    nonzero = [{s: v for s, v in p.items() if any(v)} for p in circuits]
    print("".join(map(str, b)), "| the four circuits agree:", all(p == nonzero[0] for p in nonzero))
    for name, p in (("naive", naive), ("exact average", exact), ("four angle sets", average)):
        leak, g = summ(p)
        print(f"  {name:16}| leak {sh(leak)} | G1 {sh(g[0])} | G2 {sh(g[1])}")


if __name__ == "__main__":
    divisions = [("ab", "cd")] + ([("ac", "bd"), ("ad", "bc")] if "--all" in sys.argv else [])
    for division in divisions:
        L = layers(division)
        print("H_1, H_2 =", division)
        for b in itertools.product((0, 1), repeat=8):
            if not any(sec(b)):
                run(b)
