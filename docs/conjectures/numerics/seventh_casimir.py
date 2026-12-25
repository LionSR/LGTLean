#!/usr/bin/env python3
"""Spectrum of C_T = (T_A T_B)^dagger T_A T_B (arXiv:2407.19181) in the sectors
1 <= p_I, q_I <= M of a trivalent SU(3) vertex.

The matrix of C_T in the naive loop-string-hadron basis is computed in exact rational
arithmetic; eigenvalues and eigenvectors are then floating point.

Method: gauge-invariant functions with sum(p) - sum(q) = 3k >= 0 are det(a)^k F(N) with
N_IJ = a_I . b_J.  Harmonic extension solves Delta_I h = 0 order by order in the diagonal
entries of N, T_A T_B acts as det^{-k} Omega det^{k+1} Omega (Omega the Cayley operator),
and its adjoint is multiplication by det N modulo the diagonal entries.

usage: seventh_casimir.py [M]      (M = 6 takes a few seconds; needs numpy)
"""
from fractions import Fraction as Q
from collections import defaultdict
import itertools, sys
I3=range(3)
def add(d,m,c):
    if c:
        v=d.get(m,0)+c
        if v: d[m]=v
        else: d.pop(m,None)
def sector(p,q):
    k=sum(p)-sum(q)
    assert k>=0 and k%3==0; k//=3
    r=[x-k for x in p]
    if min(r)<0: return k,None
    # monomials: 3x3 matrices with row sums r, col sums q
    L=[]
    for a in range(min(r[0],q[0])+1):
        for b in range(min(r[0]-a,q[1])+1):
            c=r[0]-a-b
            if c>q[2]: continue
            for d in range(min(r[1],q[0]-a)+1):
                for e in range(min(r[1]-d,q[1]-b)+1):
                    f=r[1]-d-e
                    if f>q[2]-c: continue
                    g,h,i=q[0]-a-d,q[1]-b-e,q[2]-c-f
                    if min(g,h,i)<0: continue
                    L.append((a,b,c,d,e,f,g,h,i))
    return k,L
D=lambda I,J:3*I+J
def harm(f,k,L):
    """harmonic extension of f, which has no diagonal entries"""
    h={}
    for l in sorted(L,key=lambda m:(m[0]+m[4]+m[8])):
        if l[0]==l[4]==l[8]==0:
            if l in f: h[l]=f[l]
            continue
        I=0 if l[0] else 1 if l[4] else 2
        off=sum(l[D(I,x)]+l[D(x,I)] for x in I3 if x!=I); n=l[D(I,I)]-1
        t=Q(0)
        for J in I3:
            if J==I: continue
            for K in I3:
                if K==I or l[D(J,K)]==0: continue
                m=list(l); m[D(I,I)]-=1; m[D(J,K)]-=1; m[D(J,I)]+=1; m[D(I,K)]+=1
                c=h.get(tuple(m))
                if c: t+=c*m[D(J,I)]*m[D(I,K)]
        if t: h[l]=-t/((n+1)*(k+3+off+n))
    return h
P=[(s,(-1)**sum(s[i]>s[j] for i in I3 for j in range(i+1,3))) for s in itertools.permutations(I3)]
def Om(h):
    o={}
    for m,c in h.items():
        for s,sg in P:
            l=list(m); cc=c*sg
            for i in I3: cc*=l[D(i,s[i])]; l[D(i,s[i])]-=1
            if cc: add(o,tuple(l),cc)
    return o
def dt(h):
    o={}
    for m,c in h.items():
        for s,sg in P:
            l=list(m)
            for i in I3: l[D(i,s[i])]+=1
            add(o,tuple(l),c*sg)
    return o
def comm(G,k):
    """det^{-k} Omega det^{k+1} G, as the column-ordered Capelli determinant of
    E_ij + (3 - j + k) delta_ij, j = 1, 2, 3, with E_ij = sum_a N_ai d/dN_aj."""
    s=k+1
    def E(i,j,g,shift):
        o={}
        for m,c in g.items():
            for a in I3:
                if m[D(a,j)]:
                    l=list(m); cc=c*l[D(a,j)]; l[D(a,j)]-=1; l[D(a,i)]+=1; add(o,tuple(l),cc)
            if i==j and shift: add(o,m,c*shift)
        return o
    tot={}
    for sgm,sg in P:
        # coldet: sum sgn prod_{col j=0..2} X_{sgm(j), j}, X_jj shift (n-1-j)+s
        g=G
        for j in reversed(I3):
            g=E(sgm[j],j,g,(2-j)+s)
        for m,c in g.items(): add(tot,m,c*sg)
    return tot
def rest(h): return {m:c for m,c in h.items() if m[0]==m[4]==m[8]==0}
def CT(p,q):
    if sum(p)<sum(q): p,q=q,p
    k,L=sector(p,q)
    if L is None: return []
    B=sorted([m for m in L if m[0]==m[4]==m[8]==0]); n=len(B); ix={m:i for i,m in enumerate(B)}
    C=[[Q(0)]*n for _ in range(n)]
    for j,m in enumerate(B):
        h=harm({m:Q(1)},k,L)
        g=rest(comm(Om(h),k))
        g2=dt(g)
        for mm,c in rest(g2).items(): C[ix[mm]][j]+=c
    return C


import numpy as np
from multiprocessing import Pool
def one(s):
    p,q=s; C=CT(p,q); n=len(C)
    if n<3: return (n,1.,True,p,q)
    w,V=np.linalg.eig(np.array(C,float)); o=np.argsort(w.real); e=w.real[o]
    sc=[]
    for i in o:
        v=V[:,i].real; v=v/abs(v).max(); v=[x for x in v if abs(x)>1e-8]; sc.append(sum(a*b<0 for a,b in zip(v,v[1:])))
    return (n,min(np.diff(e))/e[-1],sc==list(range(n-1,-1,-1)),p,q)
if __name__=="__main__":
    M=int(sys.argv[1]) if len(sys.argv)>1 else 6; S=set()
    R=list(itertools.product(range(1,M+1),repeat=2))
    for t in itertools.combinations_with_replacement(R,3):
        d=sum(x[0]-x[1] for x in t)
        if d>=0 and d%3==0: S.add(t)
    S=[(tuple(x[0] for x in t),tuple(x[1] for x in t)) for t in S]
    with Pool() as P_: R=list(P_.imap_unordered(one,S,chunksize=50))
    R=[r for r in R if r[0]>=1]
    print('M',M,'nonzero sectors',len(R),'dim>=2',sum(r[0]>1 for r in R),'dim>=3',sum(r[0]>2 for r in R),'maxdim',max(r[0] for r in R),'sign pattern fails',[r for r in R if not r[2]][:5],'min gap/top',min(R,key=lambda r:r[1]))
