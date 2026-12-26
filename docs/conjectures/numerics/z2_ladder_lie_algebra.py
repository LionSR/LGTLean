"""Number of Pauli strings in the Lie algebras of the GI and ZZ circuits of arXiv:2507.19203 on the ladder with one and
two plaquettes (exact, by closure under commutators with the generators)."""
import numpy as np
def run(kind,P,which):
    from z2_gi_circuit_variance import lattice
    V,B,pl,col=lattice(kind,P);E=len(B);n=V+E   # sites 0..V-1, links V..
    X=lambda q:1<<q
    Z=lambda q:1<<(n+q)
    G=[]
    for l,(a,c) in enumerate(B):
        zz=sum(Z(k) for k in range(a+1,c))
        if which=='GI': G+=[X(a)|X(c)|Z(c)|Z(V+l)|zz, X(a)|Z(a)|X(c)|Z(V+l)|zz]
        else: G+=[Z(a)|Z(c)|Z(V+l)]
        G.append(X(V+l))
    for p in pl: G.append(sum(Z(V+l) for l in p))
    for v in range(V):
        G.append(Z(v))
        if which=='ZZ':G+=[X(v),X(v)|Z(v)]
    seen=np.zeros(1<<(2*n),bool);fr=np.array(sorted(set(G)));seen[fr]=True;mask=(1<<n)-1
    while len(fr):
        new=[]
        for g in G:
            w=(g>>n)|((g&mask)<<n)
            t=fr[(np.bitwise_count(fr&w)&1).astype(bool)]^g
            t=t[~seen[t]];seen[t]=True;new.append(t)
        fr=np.concatenate(new)
    d=int(seen.sum()); print(kind,P,which,'n',n,'dim',d, 'sectors 2^%d x su(2^%d) = %d'%(V,n-V,2**V*(4**(n-V)-1)),'su(2^n) =',4**n-1,flush=True)
for P in(1,2):
    run('ladder',P,'GI');run('ladder',P,'ZZ')
