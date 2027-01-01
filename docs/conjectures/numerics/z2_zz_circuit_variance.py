"""The ZZ circuit on the ladder, full Hilbert space, diagonal gates combined."""
import numpy as np,sys
from z2_gi_circuit_variance import lattice
def main(P,Ls,ns,bs):
    V,B,pl,col=lattice('ladder',P);E=len(B);n=V+E;D=1<<n;b=np.arange(D);rng=np.random.default_rng(2)
    z=[(1-2*((b>>q)&1)).astype(np.int8) for q in range(n)]
    def Zs(qs):
        t=np.ones(D,np.int8)
        for q in qs:t=t*z[q]
        return t
    diag=[z[v] for v in range(V)]+[Zs([a,c,V+l]) for l,(a,c) in enumerate(B)]+[Zs([V+l for l in p]) for p in pl]
    DG=np.array(diag,np.float32)
    H=[]
    for l,(a,c) in enumerate(B):
        ph=np.ones(D,complex)
        for k in range(a+1,c): ph=ph*z[k]
        f=(1<<a)|(1<<c)|(1<<(V+l))
        # acts with Z on link: use Z basis for links -> no flip
        f=(1<<a)|(1<<c); ph=ph*z[V+l]
        if (c-a)%2: p2=ph*(-1j*z[c])-ph*(-1j*z[a])
        else: p2=ph+ph*(-1j*z[a])*(-1j*z[c])
        H.append((f,.5*p2))
    dH=sum(.5*(1-2*col[v])*z[v] for v in range(V)).astype(float)
    for p in pl: dH=dH-Zs([V+l for l in p])
    H.append((0,dH.astype(complex)))
    for l in range(E): H.append((1<<(V+l),-np.ones(D,complex)))
    def cost(psi): return sum(np.einsum('ij,ij->i',psi.conj(),ph*(psi[:,b^f])).real for f,ph in H)
    def rx(psi,q,t,y=False):
        A=psi.reshape(len(psi),-1,2,1<<q);c=np.cos(t/2)[:,None,None];s=np.sin(t/2)[:,None,None]
        a0=A[:,:,0].copy();a1=A[:,:,1]
        if y: A[:,:,0],A[:,:,1]=c*a0-s*a1,s*a0+c*a1
        else: A[:,:,0],A[:,:,1]=c*a0-1j*s*a1,-1j*s*a0+c*a1
    c=1.5*E+P+V/4
    print('ZZ P',P,'n',n,'Haar Var C %.2e'%(c/(D+1)),flush=True)
    for L in Ls:
        C=[];G=[]
        for _ in range(ns//bs):
            psi=np.zeros((bs,D),np.complex64);psi[:,(b&((1<<V)-1))==0]=2**(-E/2)
            for l in range(L):
                for q in range(n): rx(psi,q,rng.uniform(0,2*np.pi,bs).astype(np.float32))
                for v in range(V): rx(psi,v,rng.uniform(0,2*np.pi,bs).astype(np.float32),True)
                th=rng.uniform(0,2*np.pi,(bs,len(diag))).astype(np.float32)
                psi*=np.exp(-.5j*(th@DG)).astype(np.complex64)
            C+=list(cost(psi)); e=np.exp(-.25j*np.pi*DG[-1]).astype(np.complex64)
            G+=list((cost(psi*e)-cost(psi*e.conj()))/2)
        print('   L=%3d Var C=%.2e  d(plaq)=%.2e'%(L,np.var(C),np.var(G)),flush=True)
main(1,(3,6,9,12,24,48),500,50);main(2,(3,6,9,12,24,48),200,20)
main(3,(3,12),40,4)
