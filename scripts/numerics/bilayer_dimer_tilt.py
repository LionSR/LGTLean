"""Numbers of states of the bilayer dimer model with a given flux, for section 10 of
docs/conjectures/bilayer_dimer_flux_free.md.

Transfer matrix in floating point, resolved in the flux W. For W = w X it prints log(N_X(W) / N_X) / X,
the tilt lambda at which W has the largest weight N_X(W) e^{lambda W}, the part of this weight in the
sum over all W, and whether N_X(W) is log-concave in W.
"""

import numpy as np
from bilayer_dimer_words import columns
from math import exp, log
def reach(Y):
    d={0};t=[0]
    for m in t:
        for c in columns(m,Y):
            if c[0] not in d: d.add(c[0]);t.append(c[0])
    return sorted(d)
for Y in (4,6):
    M=reach(Y);I={m:i for i,m in enumerate(M)};n=len(M)
    # T[parity][d]: flux change counted at height 0
    T={p:{d:np.zeros((n,n)) for d in(-1,0,1)} for p in(0,1)}
    for m in M:
        for (a,b0,b1,h) in columns(m,Y):
            d=(b0&1)-(b1&1)
            for p in(0,1): T[p][d*(-1 if p else 1)][I[m],I[a]]+=1
    Xmax=161 if Y==4 else 81
    v=np.zeros((2*Xmax+1,n)); v[Xmax,0]=1; ls=0
    for x in range(1,Xmax):
        w=np.zeros_like(v)
        for d in(-1,0,1): w+=np.roll(v,d,axis=0)@T[(x-1)%2][d]
        s=w.sum(); v=w/s; ls+=log(s)
        if x in ((20,40,80,160) if Y==4 else (20,40,80)):
            N=v[:,0]; W=np.arange(-Xmax,Xmax+1)
            for w0 in (0.4,0.8):
                k=round(w0*x)
                g=lambda j: log(N[Xmax+j])
                lam=(g(k-1)-g(k+1))/2
                Z=sum(N[Xmax+j]*exp(lam*(j-k)) for j in range(-x,x+1) if N[Xmax+j]>0)
                conc=all(2*g(j)>=g(j-1)+g(j+1)-1e-9 for j in range(-x+1,x) if min(N[Xmax+j-1],N[Xmax+j+1],N[Xmax+j])>0)
                print(f"Y={Y} X={x} W={k}: log N(W)/N per X {log(N[Xmax+k]/N.sum())/x:.4f}, lambda {lam:.3f}, tilted share {N[Xmax+k]/Z:.4f}, log-concave {conc}")
