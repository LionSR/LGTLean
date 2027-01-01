#!/usr/bin/env python3
"""The cubic operator X of docs/conjectures/seventh_casimir.md on ket products modulo (N_11,N_22,N_33), exact, against the closed three-term formula."""
import itertools, sys
import sympy as sp
from sympy import ring, ZZ
names=[f'{r}{I}{c}' for r in 'ab' for I in range(3) for c in range(3)]
R,*g=ring(names,ZZ); a=[[g[3*I+c] for c in range(3)] for I in range(3)]; b=[[g[9+3*I+c] for c in range(3)] for I in range(3)]
def E(I,i,j,p): return a[I][i]*p.diff(a[I][j])-b[I][j]*p.diff(b[I][i])
def tr(A,B,C,p):
    o=R.zero
    for k,i in itertools.product(range(3),repeat=2):
        q=E(C,k,i,p)
        for j in range(3): o+=E(A,i,j,E(B,j,k,q))
    return o
X=lambda p: tr(0,0,1,p)+tr(1,0,0,p)-tr(0,1,1,p)-tr(1,1,0,p)
N=lambda I,J: sum(a[I][c]*b[J][c] for c in range(3))
det=lambda m: m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0])
def ket(x,y,s,t):
    if min(x+y)<0: return R.zero
    p=R.one
    for (I,J),n in zip([(0,1),(1,2),(2,0),(1,0),(2,1),(0,2)],x+y): p*=N(I,J)**n
    return p*det(a if s==0 else b)**t
def diag(x,y,s,t):
    x1,x2,x3=x; y1,y2,y3=y; sg=1
    if s: x1,x2,x3,y1,y2,y3=y1,y3,y2,x1,x3,x2; sg=-1   # conjugation exchanges N_IJ and N_JI
    p1,p2,q1,q2=x1+y3+t,x2+y1+t,x3+y1,x1+y2
    return sg*2*((p1-p2)*(x2*y3-t)-(p1+q2+1)*x1*(p1+q2-x1+2)+(q1+p2+1)*y1*(p2+q1-y1+2)-(q1-q2)*x3*y2+q1*p2-p1*q2
      -y1*y3*(x2+1)+x1*x3*(y2+1)+x1*x2*(y3+1)-y1*y2*(x3+1))
# points with N_II=0: a_I random, b_I = a_I x c_I ; mod-J equality tested by evaluation there
import random
random.seed(1)
def pts(n):
    for _ in range(n):
        A=[[random.randint(-9,9) for _ in range(3)] for _ in range(3)]; B=[]
        for v in A:
            w=[random.randint(-9,9) for _ in range(3)]
            B.append([v[1]*w[2]-v[2]*w[1],v[2]*w[0]-v[0]*w[2],v[0]*w[1]-v[1]*w[0]])
        yield [z for r in A+B for z in r]
def test(k):
    x,y,s,t=k; pr=x[0]*x[1]*x[2]; pq=y[0]*y[1]*y[2]
    x=tuple(x);y=tuple(y)
    q=X(ket(x,y,s,t))-diag(x,y,s,t)*ket(x,y,s,t)
    if pr: q+=4*pr*ket(tuple(i-1 for i in x),tuple(i+1 for i in y),s,t)
    if pq: q-=4*pq*ket(tuple(i+1 for i in x),tuple(i-1 for i in y),s,t)
    return k,all(q.evaluate(list(zip(R.gens,P)))==0 for P in pts(6))
if __name__=="__main__":
    from multiprocessing import Pool
    random.seed(5); K=[((1,1,1),(1,1,1),s,t) for s in (0,1) for t in (0,)]
    while len(K)<60:
        x=tuple(random.choice([0,0,1,1,2]) for _ in range(3)); y=tuple(random.choice([0,0,1,1,2]) for _ in range(3)); s=random.randint(0,1);t=random.choice([0,1,1,2])
        if sum(x)*2+sum(y)*2+3*t<=10: K.append((x,y,s,t))
    with Pool(4) as P: r=list(P.imap_unordered(test,K,chunksize=1))
    print(len(r),'fail:',[k for k,o in r if not o])
    M=sp.zeros(4)
    for i in range(4):
        x,y=(i,)*3,(3-i,)*3; M[i,i]=diag(x,y,0,0)
        if i: M[i-1,i]=-4*i**3
        if i<3: M[i+1,i]=4*(3-i)**3
    print(M,[sp.N(e,8) for e in M.eigenvals()])
