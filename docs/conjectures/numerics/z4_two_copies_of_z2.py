"""Spectra of the pure Z_4 and Z_2 gauge theories of arXiv:2503.20566 on small open rectangles and on the 2 x 2 torus, by exact
diagonalization on the fluxes that satisfy the Gauss law. On a rectangle the Z_4 spectrum consists of the means of two Z_2
eigenvalues; on the torus only the lowest eigenvalues agree."""
import itertools,numpy as np
def spectrum(N,m,n,torus,h,g):
    if torus:
        V=[(a,b) for a in range(m) for b in range(n)]; L=[(a,b,d) for a,b in V for d in (0,1)]
        src=lambda e:(e[0],e[1]); dst=lambda e:((e[0]+1)%m,e[1]) if e[2]==0 else (e[0],(e[1]+1)%n)
        P=[[((a,b,0),1),(((a+1)%m,b,1),1),((a,(b+1)%n,0),-1),((a,b,1),-1)] for a,b in V]
    else:
        V=[(a,b) for a in range(m+1) for b in range(n+1)]
        L=[(a,b,0) for a in range(m) for b in range(n+1)]+[(a,b,1) for a in range(m+1) for b in range(n)]
        src=lambda e:(e[0],e[1]); dst=lambda e:(e[0]+1,e[1]) if e[2]==0 else (e[0],e[1]+1)
        P=[[((a,b,0),1),((a+1,b,1),1),((a,b+1,0),-1),((a,b,1),-1)] for a in range(m) for b in range(n)]
    ix={e:i for i,e in enumerate(L)}
    # closed fluxes: brute force over the links
    F=[]
    for l in itertools.product(range(N),repeat=len(L)):
        d=dict.fromkeys(V,0)
        for e,x in zip(L,l): d[src(e)]+=x; d[dst(e)]-=x
        if all(v%N==0 for v in d.values()): F.append(l)
    fx={l:i for i,l in enumerate(F)}; H=np.zeros((len(F),)*2)
    for l,i in fx.items():
        H[i,i]=g*sum(2-2*np.cos(2*np.pi*x/N) for x in l)
        for p in P:
            for s in (1,-1):
                k=list(l)
                for e,c in p: k[ix[e]]=(k[ix[e]]+s*c)%N
                H[fx[tuple(k)],i]-=h
    return np.linalg.eigvalsh(H)
if __name__=='__main__':
    for (m,n,T) in [(1,1,0),(1,2,0),(2,2,1)]:
        for h,g in [(1.,.33),(.7,1.9)]:
            a=spectrum(4,m,n,T,h,g); b=spectrum(2,m,n,T,h,g); c=np.sort(((b[:,None]+b[None])/2).ravel())
            same=len(a)==len(c) and abs(a-c).max()
            print('torus' if T else 'open',m,n,'h',h,'g',g,'dim',len(a),len(c),'difference',same,'lowest',a[0]-b[0],flush=True)
