"""Reflection positivity of the distribution of the occupation numbers: free fermions on tori.

One colour, H = sum_e t_e (c_x^+ c_y + h.c.) + m sum_x (-1)^x n_x with the real amplitudes
t(x, mu) = (-1)^(x_1 + ... + x_(mu-1)), times bc[mu] for the links that wind around the torus.
P(n) is the Gibbs distribution at the inverse temperature b. For each plane of reflection the
matrix P(left half = s, right half = the image of s'), with n -> 1 - n under the reflection, is
positive semidefinite if and only if E(f * theta f) >= 0 for all functions f of the left half.
Printed: its smallest eigenvalue and its deviation from a symmetric matrix, for all planes.
"""
import itertools

import numpy as np


def run(L,bc,flux=True,m=0.,b=1.3):
    V=[(x,y) for x in range(L[0]) for y in range(L[1])]; ix={v:i for i,v in enumerate(V)}
    n=len(V); h=np.zeros((n,n))
    for (x,y) in V:
        for mu in (0,1):
            if L[mu]==1: continue
            w=[x,y]; w[mu]=(w[mu]+1)%L[mu]
            s=1.
            if mu==1 and flux: s=(-1.)**x
            if [x,y][mu]==L[mu]-1: s*=bc[mu]
            h[ix[x,y],ix[tuple(w)]]+=s; h[ix[tuple(w)],ix[x,y]]+=s
        h[ix[x,y],ix[x,y]]+=m*(-1)**(x+y)
    e,u=np.linalg.eigh(h); Lm=(u*np.exp(-b*e))@u.T; Z=np.linalg.det(np.eye(n)+Lm)
    P=np.zeros(1<<n)
    for k in range(n+1):
        if k==0: P[0]=1/Z; continue
        S=np.array(list(itertools.combinations(range(n),k)),dtype=int).reshape(-1,k)
        d=np.linalg.det(Lm[S[:,:,None],S[:,None,:]]); P[(1<<S).sum(1)]=d/Z
    out={}
    for mu in (0,1):
        if L[mu]==1: continue
        for c in range(L[mu]//2):
            left=[v for v in V if (v[mu]-c-1)%L[mu]<L[mu]//2]
            def r(v):
                w=list(v); w[mu]=(2*c+1-v[mu])%L[mu]; return tuple(w)
            assert all(r(v) not in left for v in left)
            k=len(left); cfg=np.arange(1<<k); a=np.zeros(1<<k,int); a2=np.zeros(1<<k,int)
            for j,v in enumerate(left):
                o=(cfg>>j)&1; a+=o<<ix[v]; a2+=(1-o)<<ix[r(v)]
            M=P[a[:,None]+a2[None,:]]
            out[mu,c]=(np.linalg.eigvalsh((M+M.T)/2)[0],abs(M-M.T).max())
    return P.sum(),out
CASES = [
    ((4, 1), (-1, 1), True, 0.0), ((4, 1), (1, 1), True, 0.0),
    ((6, 1), (1, 1), True, 0.0), ((6, 1), (-1, 1), True, 0.0),
    ((4, 4), (-1, -1), True, 0.0), ((4, 4), (-1, -1), True, 0.7),
    ((4, 4), (1, 1), True, 0.0), ((4, 4), (-1, 1), True, 0.0),
    ((4, 4), (-1, -1), False, 0.0),
]
for L, bc, f, m in CASES:
    s, o = run(L, bc, f, m)
    print(L, bc, "flux pi" if f else "flux 0", "m =", m, "sum P =", round(s, 9))
    for (mu, c), v in o.items():
        print(f"  direction {mu + 1}, plane {c}|{c + 1}: {v[0]:.1e}  asymmetry {v[1]:.0e}")
