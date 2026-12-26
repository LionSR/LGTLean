"""Spin-1/2 U(1) quantum link model with matter on small tori (arXiv:2512.14833, 2602.22332).

Spectra in a Gauss-law sector for hard-core bosons and for fermions. In the sectors (2,-2) and (-1,1)
they agree without the plaquette term J, and the fermions at J agree with the bosons at -J. Needs numpy.
"""
import numpy as np, itertools, sys
def lattice(Lx,Ly,px,py):
    s=lambda x,y:(x%Lx)+Lx*(y%Ly); links=[];pl=[]
    ix={}
    for y in range(Ly):
        for x in range(Lx):
            if x+1<Lx or px: ix[(x,y,0)]=len(links); links.append((s(x,y),s(x+1,y)))
            if y+1<Ly or py: ix[(x,y,1)]=len(links); links.append((s(x,y),s(x,y+1)))
    for y in range(Ly):
        for x in range(Lx):
            try: pl.append((ix[(x,y,0)],ix[((x+1)%Lx if px else x+1,y,1)],ix[(x,(y+1)%Ly if py else y+1,0)],ix[(x,y,1)]))
            except KeyError: pass
    par=[(x+y)%2 for y in range(Ly) for x in range(Lx)]
    return links,pl,par
def spectra(Lx,Ly,px,py,sector,V=.3,J=0.,D=1.,t=1.,ref=None):
    links,pl,par=lattice(Lx,Ly,px,py); N=Lx*Ly
    # states: enumerate links, matter fixed by Gauss: n = g + (1-(-1)^x)/2 + div E ; open links: target set by ref shift
    out=[]
    for bits in itertools.product((0,1),repeat=len(links)):
        div=[0]*N
        for b,(a,c) in zip(bits,links): e=b-.5; div[a]+=e; div[c]-=e
        n=[]
        for x in range(N):
            v=sector[par[x]]+par[x]+div[x]
            if ref is not None: v+=ref[x]
            if v not in (0,1): break
            n.append(int(v))
        else: out.append((tuple(n),bits))
    idx={s:i for i,s in enumerate(out)}
    res=[]
    for ferm in (0,1):
        H=np.zeros((len(out),)*2)
        for (n,b),i in idx.items():
            for l,(a,c) in enumerate(links):
                H[i,i]+=t*D*(b[l]-.5)*(n[c]-n[a])+(V-t)*(n[a]-.5)*(n[c]-.5)
                # psi^+_a U psi_c, U raises E
                if n[c]==1 and n[a]==0 and b[l]==0:
                    m=list(n);m[c]=0;m[a]=1;q=list(b);q[l]=1
                    lo,hi=sorted((a,c)); sg=(-1)**sum(n[lo+1:hi]) if ferm else 1
                    j=idx[(tuple(m),tuple(q))]; H[j,i]-=t*sg;H[i,j]-=t*sg
            for p in pl:
                w=[b[k] for k in p]
                if w==[0,0,1,1]:
                    q=list(b)
                    for k in p:q[k]^=1
                    j=idx[(n,tuple(q))];H[j,i]-=J;H[i,j]-=J
        res.append(np.linalg.eigvalsh(H) if len(out) else np.array([]))
    return len(out),res
if __name__=="__main__":
    for size in ((2,2),(4,2)):
        for sec in ((2,-2),(-1,1),(0,0)):
            n,(b,f)=spectra(*size,True,True,sec)
            _,(bp,fp)=spectra(*size,True,True,sec,J=.7)
            _,(bm,_)=spectra(*size,True,True,sec,J=-.7)
            d=lambda x,y:"%.1e"%np.abs(x-y).max()
            print(size,sec,"dim",n,"J=0: F-B",d(f,b),"| J=.7: F-B",d(fp,bp),"F(J)-B(-J)",d(fp,bm),flush=True)
