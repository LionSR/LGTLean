"""Second moments of circuits of Pauli rotations with independent uniform angles, by the random walk on Pauli strings.
E (d_k C)^2 = sum_j h_j^2 Pr[the walk from the j-th term anticommutes with the k-th generator when it passes it, and
ends in the stabilizer of the initial state]. Monte Carlo over walks; the size of the lattice hardly matters."""
import random,sys
from z2_gi_circuit_variance import lattice
def setup(P,which):
    V,B,pl,col=lattice('ladder',P);E=len(B);n=V+E
    X=lambda q:1<<q
    Z=lambda q:1<<(n+q)
    hop=[];Hh=[]
    for l,(a,c) in enumerate(B):
        zz=sum(Z(k) for k in range(a+1,c));o=(c-a)%2;b=X(a)|X(c)|Z(V+l)|zz
        hop.append((b|Z(c),b|Z(a)));Hh+=[(.5,b|Z(c)),(.5,b|Z(a))] if o else [(.5,b),(.5,b|Z(a)|Z(c))]
    plq=[sum(Z(V+l) for l in p) for p in pl]
    H=Hh+[(1.,p) for p in plq]+[(.5,Z(v)) for v in range(V)]+[(1.,X(V+l)) for l in range(E)]
    if which=='GI': G=[g for h in hop for g in h]+plq+[Z(v) for v in range(V)]+[X(V+l) for l in range(E)]
    else: G=[X(q) for q in range(n)]+[X(v)|Z(v) for v in range(V)]+[Z(v) for v in range(V)]+[Z(a)|Z(c)|Z(V+l) for l,(a,c) in enumerate(B)]+plq
    k=G.index(plq[P//2]); bad=((1<<V)-1)|(((1<<E)-1)<<(n+V))   # not in the stabilizer: X on a site or Z on a link
    return n,H,G,k,bad
def run(P,which,L,ns,rng):
    n,H,G,k,bad=setup(P,which);m=(1<<n)-1
    # local windows: index generators by qubit
    supp={}
    for i,g in enumerate(G):
        s=(g|(g>>n))&m
        while s:
            b=s&-s;supp.setdefault(b.bit_length()-1,set()).add(i);s^=b
    W=[((g>>n)|((g&m)<<n)) for g in G]
    w2=[h*h for h,_ in H];tot=sum(w2);C=dC=0
    for _ in range(ns):
        Q=rng.choices(H,w2)[0][1];hit=False
        for l in range(L):
            s=(Q|(Q>>n))&m;todo=None
            for i in range(len(G)-1,-1,-1):
                if (Q&W[i]).bit_count()&1:
                    if l==0 and i==k:hit=True
                    if rng.random()<.5:Q^=G[i]
        if not Q&bad: C+=1;dC+=hit
    return tot*C/ns,tot*dC/ns,(tot**2*(dC/ns)/ns)**.5
if __name__=='__main__':
    rng=random.Random(3)
    for which in('GI','ZZ'):
        for L in(3,6,9,12):
            print(which,'L',L,{P:'%.4f/%.4f(%.4f)'%run(P,which,L,ns,rng) for P,ns in((1,200000),(2,200000),(3,200000),(8,60000),(20,40000))},flush=True)
