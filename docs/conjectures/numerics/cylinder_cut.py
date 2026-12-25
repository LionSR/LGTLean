#!/usr/bin/env python3
"""Half cylinder of n rows, circumference L: Z_n(S) = weighted dimer coverings with the vertices S of the last row removed.
Is Z_n(S) <= Z_n(empty)?  lattice: square / triangular (diagonals between rows (x)->(x+1)); h = in-row weight, v = vertical, d = diagonal"""
import sys, itertools
from fractions import Fraction as Q
from functools import lru_cache
def rowmatch(L,h):
    # m[free set]: weighted perfect matchings of the cycle restricted to 'free'
    @lru_cache(None)
    def m(fr):
        if fr==0: return 1
        i=(fr&-fr).bit_length()-1; r=0
        for j in {(i+1)%L,(i-1)%L}-{i}:
            if fr>>j&1: r+=h*(2 if L==2 else 1)*m(fr&~(1<<i)&~(1<<j))
        return r
    return m
def step(L,f,h,v,d):
    """f[A] = Z of previous rows with A removed from last row; new g[B]: new row with B removed"""
    m=rowmatch(L,h); full=(1<<L)-1
    # c[A->U]: dimers from set A (prev row) to set U (new row)
    ways={0:{0:1}}
    g=[0]*(1<<L)
    con=[0]*(1<<L)   # con[U] = sum_A f[A]*#matchings A<->U
    def rec(x,U,A,w,):
        if x==L: con[U]+=w*f[A]; return
        rec(x+1,U,A,w)
        if not A>>x&1: rec(x+1,U|1<<x,A|1<<x,w*v)
        y=(x-1)%L
        if d and not A>>y&1: rec(x+1,U|1<<x,A|1<<y,w*d)
    rec(0,0,0,1)
    for B in range(1<<L):
        r=full&~B; s=r
        while True:
            if con[s]: 
                mm=m(r&~s)
                if mm: g[B]+=mm*con[s]
            if s==0: break
            s=(s-1)&r
    return g
for name,h,v,d in [('square',1,1,0),('triangular',1,1,1),('tri h=2',2,1,1),('tri h=3',3,1,1),('tri h=5',5,1,1),('square h=1/3',Q(1,3),1,0),('tri h=1/3',Q(1,3),1,1),('tri v=3',1,3,1)]:
    for L in (range(2,8)):
        m=rowmatch(L,h); f=[m(((1<<L)-1)&~B) for B in range(1<<L)]
        out=[]
        for n in range(1,7 if L<7 else 5):
            if n>1: f=step(L,f,h,v,d)
            M=max(f); out.append('ok' if f[0]==M else ('zero' if f[0]==0 else f'FAIL {bin(f.index(M))} {float(M/f[0]):.3f}'))
        print(name,'L',L,out)
