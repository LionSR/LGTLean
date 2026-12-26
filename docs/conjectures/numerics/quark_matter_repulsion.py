"""Fourth-order repulsion of two empty vertices next to one filled vertex, by exact diagonalisation.

Prints E2/(-N t^2/D) for one link and (E(both) - 2 E(one))/(2 N t^4/D^3), D = 2M + s; see
docs/conjectures/quark_matter_onset.md. Both ratios tend to one for t -> 0."""
# sites: B (full at t=0), A1.. (empty). link state 0 (no flux) or (a,b) fundamental; U_ab|0>=|ab>/sqrt N
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
def jw(n,i):
    Z=sp.diags([1.,-1.]);c=sp.csr_matrix([[0,1.],[0,0]]);I=sp.identity(2)
    r=sp.identity(1)
    for k in range(n): r=sp.kron(r,Z if k<i else (c if k==i else I),format='csr')
    return r
def energy(N,nA,t,M,s):
    nf=N*(1+nA); F=[jw(nf,i) for i in range(nf)]; dl=1+N*N
    If=sp.identity(2**nf); 
    def link(op,l):
        r=sp.identity(1)
        for k in range(nA): r=sp.kron(r,op if k==l else sp.identity(dl),format='csr')
        return r
    El=sp.diags([0.]+[s]*(N*N))
    H=sp.csr_matrix((2**nf*dl**nA,)*2)
    num=lambda i:F[i].T@F[i]
    H=H+sp.kron(-M*sum(num(b) for b in range(N))+M*N*If+M*sum((num(i) for i in range(N,nf)),0*If),sp.identity(dl**nA))
    for l in range(nA):
        H=H+sp.kron(If,link(El,l))
        for a in range(N):
            for b in range(N):
                U=sp.lil_matrix((dl,dl));U[1+a*N+b,0]=1/np.sqrt(N)
                X=t*sp.kron(F[N+l*N+a].T@F[b],link(U.tocsr(),l),format='csr'); H=H+X+X.T
    H=H.tocsr(); v0=None
    # connected component of the product state only
    idx=int('1'*N+'0'*(N*nA),2)*dl**nA
    seen={idx};fr=[idx]
    while fr:
        nx=[]
        for i in fr:
            for j in H.indices[H.indptr[i]:H.indptr[i+1]]:
                if j not in seen: seen.add(j);nx.append(j)
        fr=nx
    ii=np.array(sorted(seen));h=H[ii][:,ii]
    return (np.linalg.eigvalsh(h.toarray())[0] if len(ii)<1500 else sl.eigsh(h,k=1,which='SA',tol=1e-14)[0][0])
M,s=1.,.7;D=2*M+s
for N in (2,3):
  for t in (.05,.1):
    e1=energy(N,1,t,M,s);e2=energy(N,2,t,M,s)
    print(N,t,'E2 ratio',e1/(-N*t*t/D),'W ratio',(e2-2*e1)/(2*N*t**4/D**3))
