import numpy as np, itertools
Lx,Ly=4,2
S=[(x,y) for x in range(Lx) for y in range(Ly)]; si={s:i for i,s in enumerate(S)}
links=[((x,y),((x+1)%Lx,y)) for x in range(Lx) for y in range(Ly)]+[((x,0),(x,1)) for x in range(Lx)]
li={l:i for i,l in enumerate(links)}
inc=[[i for i,l in enumerate(links) if s in l] for s in S]
def basis():
    B=[]
    for e in range(2**len(links)):
        n=tuple((sum(e>>i&1 for i in inc[k])+sum(S[k]))%2 for k in range(len(S))); B.append((n,e))
    return B
# Gauss: the matter is fixed by the flux
B=basis(); ix={b:i for i,b in enumerate(B)}; D=len(B); print("dim",D)
plaq=[[li[((x,0),((x+1)%Lx,0))],li[((x,1),((x+1)%Lx,1))],Lx*Ly+x,Lx*Ly+(x+1)%Lx] for x in range(Lx)]
def H(a,tau,b,stag,bc=1,m=0.):
    H=np.zeros((D,D),complex)
    for j,(n,e) in enumerate(B):
        H[j,j]+=a*bin(e).count("1")+m*sum((-1)**sum(S[k])*n[k] for k in range(len(S)))
        for p in plaq:
            f=e
            for l in p: f^=1<<l
            H[ix[(n,f)],j]+=2*b
        for l,(s,t) in enumerate(links):
            u,v=si[s],si[t]
            if n[v]==1 and n[u]==0:
                sg=(-1)**sum(n[:v]); k=list(n);k[v]=0; sg*=(-1)**sum(k[:u]);k[u]=1
                if l<Lx*Ly: c=1j*tau*(bc if s[0]==Lx-1 else 1)
                else: c=1j*tau*((-1)**s[0] if stag else 1)
                i=ix[(tuple(k),e^(1<<l))]
                H[i,j]+=c*sg; H[j,i]+=np.conj(c*sg)
    return H
left=[si[(x,y)] for x in (0,1) for y in (0,1)]; right=[si[(3-x,y)] for x in (0,1) for y in (0,1)]
L_l=[li[((0,y),(1,y))] for y in (0,1)]+[Lx*Ly+x for x in (0,1)]
L_r=[li[((2,y),(3,y))] for y in (0,1)]+[Lx*Ly+3-x for x in (0,1)]
def rp(h,beta):
    w,v=np.linalg.eigh(h); d=(np.abs(v)**2@np.exp(-beta*(w-w[0])))
    M=np.zeros((256,256))
    for (n,e),p in zip(B,d):
        i=0
        for k in left:i=2*i+n[k]
        for l in L_l:i=2*i+(e>>l&1)
        j=0
        for k in right:j=2*j+1-n[k]
        for l in L_r:j=2*j+(e>>l&1)
        M[i,j]+=p
    M/=d.sum(); return np.abs(M-M.T).max(), np.linalg.eigvalsh((M+M.T)/2).min()
import sys
for (stag,b,m) in ((1,-.5,0),(1,.5,0),(0,-.5,0),(0,.5,0),(1,-.5,.6)):
    print("Z2 ladder stag",stag,"b",b,"mass",m,"asym %.1e min %.3e"%rp(H(.7,1.,b,stag,m=m),1.0),flush=True)
