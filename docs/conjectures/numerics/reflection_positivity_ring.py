import numpy as np, itertools
from numpy.linalg import eigh
def ops(L):
    a=np.array([[0,1],[0,0]],complex); z=np.diag([1.,-1]); I=np.eye(2)
    r=[]
    for x in range(L):
        m=np.eye(1)
        for y in range(L): m=np.kron(m, z if y<x else a if y==x else I)
        r.append(m)
    return r
def test(L,bc,beta=1.3,m=0.0,V=0.7):
    c=ops(L); D=2**L; H=np.zeros((D,D),complex)
    for x in range(L):
        t=1j*(1 if x<L-1 else bc)
        h=t*c[x].conj().T@c[(x+1)%L]; H+=h+h.conj().T
        n=lambda y:c[y].conj().T@c[y]-.5*np.eye(D)
        H+=m*(-1)**x*n(x)
    w,v=eigh(H); rho=(v*np.exp(-beta*w))@v.conj().T
    h=L//2; # left sites 0..h-1, reflection x->2h-1-x, i.e. L-1-x
    gens=[]
    for x in range(h):
        gens.append((c[x],c[L-1-x].conj().T)); 
        gens.append((c[x].conj().T,c[L-1-x]))
    A=[];T=[]
    for w_ in itertools.product([0,1],repeat=2*h):
        if sum(w_)%2: continue
        a=np.eye(D,dtype=complex);b=np.eye(D,dtype=complex)
        for k,(g,tg) in zip(w_,gens):
            if k: a=a@g; b=b@tg
        A.append(a);T.append(b)
    M=np.array([[np.trace(rho@a@b) for b in T] for a in A])/np.trace(rho)
    # sesquilinear: antilinear theta => M hermitian PSD
    return np.abs(M-M.conj().T).max(), np.linalg.eigvalsh((M+M.conj().T)/2).min()
for L in (4,6):
  for bc in (1,-1):
    for m in (0,.8): print("ring L",L,"i-form bc",bc,"mass",m,"nonherm %.1e min eig %.3e"%test(L,bc,m=m))
