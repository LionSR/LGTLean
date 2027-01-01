"""Total positivity of T_A^dagger T_B^dagger between eigenbases of the cubic operator X (see seventh_casimir.md).

D maps the sector with n kets into the sector with n+1 kets, D e_k = f_k + f_(k+1) in the naive kets. Its matrix between the
eigenvectors of X, ordered by the eigenvalue and with suitable signs, is tested for strict total positivity by the
criterion of Gasca and Pena (all minors with consecutive rows and columns that contain the first row or the first
column are positive). Needs only the three-term action of X. Floating point with 120 digits."""
import mpmath as mp,random,sys
from multiprocessing import Pool
mp.mp.dps=120
def dg(x1,x2,x3,y1,y2,y3,t):
    return 2*((x1+y3-x2-y1)*(x2*y3-t)-(2*x1+y2+y3+t+1)*x1*(x1+y2+y3+t+2)+(2*y1+x2+x3+t+1)*y1*(y1+x2+x3+t+2)-(x3+y1-x1-y2)*x3*y2+(x3+y1)*(x2+y1+t)-(x1+y3+t)*(x1+y2)-y1*y3*(x2+1)+x1*x3*(y2+1)+x1*x2*(y3+1)-y1*y2*(x3+1))
def X(a,b,t,n):
    m=mp.zeros(n+1)
    for k in range(n+1):
        x=[v+k for v in a];y=[v+n-k for v in b];m[k,k]=dg(*x,*y,t)
        if k:m[k-1,k]=-4*x[0]*x[1]*x[2]
        if k<n:m[k+1,k]=4*y[0]*y[1]*y[2]
    return m
def eigs(M):
    w,V=mp.eig(M);n=len(w);o=sorted(range(n),key=lambda i:mp.re(w[i]))
    return [mp.re(w[i]) for i in o],mp.matrix([[mp.re(V[r,i]) for i in o] for r in range(n)])
def test(s):
    a,b,t,n=s
    x,V=eigs(X(a,b,t,n));y,W=eigs(X(a,b,t,n-1));Vi=mp.inverse(V)
    M=mp.matrix(n+1,n)
    for i in range(n+1):
        for j in range(n):M[i,j]=mp.fsum((Vi[i,k]+Vi[i,k+1])*W[k,j] for k in range(n))
    for j in range(n):
        if M[0,j]<0:
            for i in range(n+1):M[i,j]=-M[i,j]
    for i in range(1,n+1):
        if M[i,0]<0:
            for j in range(n):M[i,j]=-M[i,j]
    worst=mp.inf
    for sz in range(1,n+1):
        for i0,j0 in [(0,j) for j in range(n-sz+1)]+[(i,0) for i in range(1,n+2-sz)]:
            sub=mp.matrix([[M[i0+i,j0+j] for j in range(sz)] for i in range(sz)])
            d=mp.det(sub)
            # error estimate: product of row norms
            e=mp.mpf(1)
            for u in range(sz):e*=mp.norm(sub[u,:])
            if d<=0:return s,False,mp.nstr(d/e,3)
            worst=min(worst,d/e)
    return s,True,mp.nstr(worst,3)
if __name__=='__main__':
    random.seed(7);S=[((0,0,0),(0,0,0),t,n) for n in range(2,13) for t in(0,1,7)]
    for _ in range(int(sys.argv[1]) if len(sys.argv)>1 else 2000):
        R=random.choice([3,10,60]);a=[random.randint(0,R) for _ in range(3)];b=[random.randint(0,R) for _ in range(3)]
        a[random.randrange(3)]=0;b[random.randrange(3)]=0
        S.append((tuple(a),tuple(b),random.choice([0,0,random.randint(0,R)]),random.randint(1,8)))
    with Pool() as p:R=p.map(test,S,chunksize=8)
    bad=[r for r in R if not r[1]];print('sectors',len(R),'failures',len(bad),bad[:5]);print('smallest normalized minor',min((r for r in R if r[1]),key=lambda r:mp.mpf(r[2])))
