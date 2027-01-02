#!/usr/bin/env python3
"""Exact resonances of second order in the quantum link model under the noncompliant protection.

The model is that of arXiv:2104.07040v1 with a = 1, J = 1, link spin S, on a ring of L sites. In second
order in the error a particle hops by two sites without the electric field. The script diagonalizes H0
on the states that satisfy Gauss's law and on the gauge sectors that this hop reaches, and prints the
sum of the squared matrix elements of the hop between eigenvectors with equal energies ("resonant
weight"), and the smallest energy difference with a nonzero matrix element. It needs numpy.

    python3 scripts/numerics/noncompliant_resonances.py
"""

import itertools

import numpy as np


def run(L,S2,mu,g2):
    S=S2/2; nrm=np.sqrt(S*(S+1)); up=lambda m:np.sqrt(S*(S+1)-m*(m+1)) if m<S-1e-9 else 0
    q=lambda c:tuple(round(c[1][j-1]+c[1][j]+c[0][j]) for j in range(L))
    def h0(c):
        n,m=c;o={c:mu*sum(n)+g2/2*sum(x*x for x in m)}
        for j in range(L):
            k=(j+1)%L
            if n[j]==n[k]:
                d=1 if n[j] else -1; a=up(m[j]) if d>0 else up(m[j]-1)
                if a>0:
                    n2=list(n);m2=list(m);n2[j]=n2[k]=1-n[j];m2[j]+=d;o[(tuple(n2),tuple(m2))]=-a/2/nrm
        return o
    def hop(c):   # commutator of neighbouring pair creations: moves a particle by two sites, sign sigma^z between
        n,m=c;o={}
        for j in range(L):
            for a,b in ((j,(j+2)%L),((j+2)%L,j)):
                if n[a] and not n[b]:
                    n2=list(n);n2[a]=0;n2[b]=1;e=(tuple(n2),m);o[e]=o.get(e,0)+(1 if n[(j+1)%L] else -1)
        return {k:v for k,v in o.items() if v}
    def orb(s):
        B=[s];ix={s:0}
        for c in B:
            for d in h0(c):
                if d not in ix: ix[d]=len(B);B.append(d)
        H=np.zeros((len(B),)*2)
        for c in B:
            for d,v in h0(c).items(): H[ix[d],ix[c]]=v
        return B,ix,H
    # all gauge-invariant configurations
    P=[]
    for m0 in np.arange(-S,S+1):
        for n in itertools.product((0,1),repeat=L):
            m=[m0]
            for j in range(1,L): m.append(-n[j]-m[-1])
            if abs(m[-1]+m[0]+n[0])<1e-9 and all(abs(x)<=S for x in m): P.append((n,tuple(m)))
    seen=set();res=0;emin=9
    for s in P:
        if s in seen: continue
        B,ix,H=orb(s);seen|=set(B);E,U=np.linalg.eigh(H);done=set()
        for c in B:
            for d in hop(c):
                if any(q(d)) and d not in done:
                    B1,i1,H1=orb(d);done|=set(B1);E1,U1=np.linalg.eigh(H1);W=np.zeros((len(B1),len(B)))
                    for x in B:
                        for y,v in hop(x).items():
                            if y in i1: W[i1[y],ix[x]]=v
                    X=U1.T@W@U;D=abs(E1[:,None]-E[None]);res+=(np.where(D<1e-9,X,0)**2).sum()
                    if (abs(X)>1e-9).any(): emin=min(emin,D[abs(X)>1e-9].min())
    print('S',S,'L',L,'mu',mu,'g^2a',g2,'dim g=0',len(P),'resonant weight',round(res,6),'min detuning %.1e'%emin,flush=True)


def main():
    for L, S2, mu, g2 in [(4, 1, 0.37, 0), (6, 1, 0, 0), (6, 1, 0.37, 0), (8, 1, 0, 0), (8, 1, 0.37, 0),
                          (10, 1, 0, 0), (10, 1, 0.37, 0), (6, 2, 0.37, 0), (6, 2, 0.37, 0.5),
                          (6, 3, 0.37, 0), (6, 3, 0.37, 0.5)]:
        run(L, S2, mu, g2)


if __name__ == "__main__":
    main()
