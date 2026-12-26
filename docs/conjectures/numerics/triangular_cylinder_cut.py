#!/usr/bin/env python3
"""2x1 triangular cylinder of arXiv:2601.15377: ring edges 1, columns joined by horizontal edges (weights alternate wt,1, wt first) and diagonals (1).
Half cylinder of n columns, boundary probabilities at the cut (cut edges have weight c, diag 1)."""
from fractions import Fraction as Q
from functools import lru_cache
from multiprocessing import Pool
def rowm(L,h=1):
    @lru_cache(None)
    def m(fr):
        if fr==0: return 1
        i=(fr&-fr).bit_length()-1; r=0
        for j in ((i+1)%L,(i-1)%L):
            if fr>>j&1: r+=h*m(fr&~(1<<i)&~(1<<j))
        return r
    return m
def conn(L,h,d):
    """C[A] = {B: weight of matchings A->B by x->x (h), x->x+1 (d)}"""
    C={}
    for A in range(1<<L):
        cur={0:1}
        for x in range(L):
            if A>>x&1:
                nx={}
                for B,w in cur.items():
                    for y,ww in ((x,h),((x+1)%L,d)):
                        if ww and not B>>y&1: nx[B|1<<y]=nx.get(B|1<<y,0)+w*ww
                cur=nx
        C[A]=cur
    return C
def half(L,n,ws,d,m):
    full=(1<<L)-1; f=[m(full&~B) for B in range(1<<L)]
    for k in range(n-1):
        C=conn(L,ws[k],d); con=[0]*(1<<L)
        for A in range(1<<L):
            if f[A]:
                for B,w in C[A].items(): con[B]+=w*f[A]
        g=[0]*(1<<L)
        for B in range(1<<L):
            r=full&~B; s=r
            while True:
                if con[s]:
                    q=m(r&~s)
                    if q: g[B]+=q*con[s]
                if s==0: break
                s=(s-1)&r
        f=g
    return f
def job(a):
    L,n,wt,d=a; wt=Q(wt); m=rowm(L); ws=[wt if k%2==0 else 1 for k in range(n)]
    f=half(L,n,ws,d,m)
    c=1 if n%2==0 else wt           # weight of the horizontal edges at the cut
    C=conn(L,c,d); rev=lambda S:sum(1<<((-x)%L) for x in range(L) if S>>x&1)
    if not f[0]: return a,None
    r1=max(f[1:])/f[0]
    r2=max(f[S]*sum(w*f[rev(T)] for T,w in C[S].items()) for S in range(1,1<<L))/f[0]**2
    return a,float(r1),float(r2)
if __name__=="__main__":
    J=[(L,n,wt,d) for d in (1,) for L in (4,6) for n in (2,3,4,5,6) for wt in ('1/4','1/2','1','2','3','4','5')]+[(8,n,wt,1) for n in (2,3,4) for wt in ('1/4','1','3','5')]
    with Pool(4) as P:
        R=P.map(job,J,chunksize=1)
    print('L n wt | max Z(S)/Z(0) | max p_S/p_0 by boundary sites'); 
    for r in R: print(r[0][:3],[round(x,4) for x in r[1:]] if r[1] is not None else None, '<<<' if r[1] is not None and max(r[1:])>1 else '')
