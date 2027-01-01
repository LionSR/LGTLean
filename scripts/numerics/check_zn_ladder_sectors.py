"""Pure Z_N gauge theory on a ladder and on a torus, by enumeration (claims of arXiv:2208.04182).

Ladder: number of states of least electric energy in every superselection sector n.
Torus: number of gauge-invariant states, and the images of the clock configurations in one sector.
"""
import itertools, numpy as np
from collections import Counter
# (1) ladder: strong coupling electric energy, true gauge theory, exact counting of minimisers per sector
def ladder(N,L):
    c=np.cos(2*np.pi*np.arange(N)/N); best={}
    # up[i],dn[i],rung[i] exponents; G_up: up_i-up_{i-1}-r_i=0 ; G_dn: dn_i+r_i-dn_{i-1}=0
    for up in itertools.product(range(N),repeat=L):
        for d0 in range(N):
            r=[(up[i]-up[i-1])%N for i in range(L)]
            dn=[d0]
            for i in range(1,L): dn.append((dn[-1]-r[i])%N)
            assert (dn[0]+r[0]-dn[-1])%N==0
            n=(up[0]+dn[0])%N; e=round(-2*sum(c[a]+c[b]+c[k] for a,b,k in zip(up,dn,r)),9)
            best.setdefault(n,Counter())[e]+=1
    return {n:(sum(b.values()),b[min(b)]) for n,b in sorted(best.items())}
for N,L in ((2,3),(3,3),(4,3),(5,3),(6,3),(7,3),(5,4),(7,4)): print("N",N,"L",L,"sector: (dim, #minimisers)",ladder(N,L))
# (2) torus: number of gauge invariant states of pure Z_N theory and image of the clock map
def torus(N,Lx,Ly):
    V=Lx*Ly; idx=lambda x,y,d:2*((x%Lx)+Lx*(y%Ly))+d
    phys=0
    for e in itertools.product(range(N),repeat=2*V):
        if all((e[idx(x,y,0)]-e[idx(x-1,y,0)]+e[idx(x,y,1)]-e[idx(x,y-1,1)])%N==0 for x in range(Lx) for y in range(Ly)): phys+=1
    im=Counter()
    for s in itertools.product(range(N),repeat=V):
        e=[0]*(2*V)
        for y in range(Ly):
            for x in range(Lx):
                k=s[x+Lx*y]; e[idx(x,y,0)]+=k;e[idx(x+1,y,1)]+=k;e[idx(x,y+1,0)]-=k;e[idx(x,y,1)]-=k
        im[tuple(a%N for a in e)]+=1
    return phys,N**V,len(im),set(im.values())
print("torus N,Lx,Ly: physical states, N^V, distinct images of clock states in one sector, multiplicity")
for a in ((2,2,2),(3,2,2),(2,3,2)): print(a,torus(*a))
