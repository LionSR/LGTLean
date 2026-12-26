# Z2 gauge theory on a ring of N sites, Gauss law g_n = (-1)^n solved for the links (basis: X eigenstates of the links);
# invariant subspace of H_hop, H_m generated from the initial state, and the dimension of the Lie algebra they generate on it
import numpy as np,sys
def ops(N):
    D=1<<N;x=np.array([[1-2*((s>>n)&1) for n in range(N)] for s in range(D)])  # x[s][n] = X on link (n,n+1)
    g=[(-1)**n for n in range(N)]
    Hm=sum((-1)**n*g[n]*x[:,n-1]*x[:,n] for n in range(N)).astype(float)
    def hop(v):
        w=np.zeros_like(v)
        for n in range(N):
            c=0.5*(1-g[n]*g[(n+1)%N]*x[:,n-1]*x[:,(n+1)%N])
            # Z on link n flips x_n ; diagonal factor does not contain x_n
            w[np.arange(D)^(1<<n)]+=c*v
        return w
    return D,hop,Hm
def gs(v,B):
    for _ in range(2):
        for b in B: v=v-(b@v)*b
    return v
for N in (4,6,8,10,12,14):
    D,hop,Hm=ops(N)
    # initial state: (|++..>+|-->)/sqrt2 : all x=+1 plus all x=-1
    v=np.zeros(D);v[0]=v[-1]=2**-.5
    B=[v];i=0
    while i<len(B):
        for w in (hop(B[i]),Hm*B[i]):
            w=gs(w,B)
            if np.linalg.norm(w)>1e-7:B.append(w/np.linalg.norm(w))
        i+=1
    Q=np.array(B);d=len(B)
    A=np.array([[a@hop(b) for b in B] for a in B]);M=Q@(Hm[:,None]*Q.T)
    # Lie closure of iA, iM (real dimension); work with complex antihermitian matrices as real vectors
    gen=[1j*A,1j*M];L=[];V=[]
    def add(X):
        n0=np.linalg.norm(X)
        if n0<1e-9:return False
        u=np.concatenate([X.real.ravel(),X.imag.ravel()])/n0;w=gs(u,V)
        if np.linalg.norm(w)<1e-6:return False
        w/=np.linalg.norm(w);V.append(w);m=d*d;L.append((w[:m]+1j*w[m:]).reshape(d,d));return True
    for X in gen:add(X)
    i=0
    while i<len(L):
        for X in gen: add(L[i]@X-X@L[i])
        i+=1
    print("N",N,"dim of subspace",d,"dim of Lie algebra",len(L),"3*ceil(N/4) =",3*((N+3)//4),"predicted subspace",3**(N//4)*(2 if N%4 else 1),flush=True)
