"""Scars of the highest spin on 4-regular maps on the torus, and the smoothing of a vertex.

A map has edges, vertices and faces with |V| = |F| = n + 1. A solution is a function on the n-subsets of the edges with
S+ p = 0 and sum_{K in cell, |K| = j} p(D + K) = 0 for the star of every vertex and the boundary of every face. The dimension of
the space of solutions is computed modulo the prime 2^31 - 19, for random maps obtained from small tori by smoothings.
Printed: |V|, the dimension, the dimensions of the subspaces killed by the smoothing of a random vertex of the first kind, of
the second kind and of both, and the smallest cut of a set W of vertices with 2 <= |W| <= |V| - 2; then the number of cases.
"""
import itertools, random
from collections import Counter
P=2**31-19
# 4-regular map on torus given by edges (u,v,f,g): ends and sides, plus rotation at vertices: list of (edge) cyclic with face between consecutive
class Map:
    def __init__(s,E,rot,V,F): s.E=E;s.rot=rot;s.V=V;s.F=F  # E[e]=(u,v,f,g); rot[v]=[(e, face after e)]*4
def torus(a,b,s):
    # Z^2/<(a,0),(s,b)>
    def r(x,y):
        k=y//b;return ((x-k*s)%a,y-k*b)
    V=[(x,y) for x in range(a) for y in range(b)]
    E={}
    for (x,y) in V:
        E[('h',x,y)]=((x,y),r(x+1,y),('f',)+(x,y),('f',)+r(x,y-1))
        E[('v',x,y)]=((x,y),r(x,y+1),('f',)+(x,y),('f',)+r(x-1,y))
    rot={}
    for (x,y) in V:
        l=r(x-1,y);d=r(x,y-1);dl=r(x-1,y-1)
        rot[(x,y)]=[(('h',x,y),('f',x,y)),(('v',x,y),('f',)+l),(('h',)+l,('f',)+dl),(('v',)+d,('f',)+d)]
    return Map(E,rot,V,[('f',)+v for v in V])
def smooth(m,v,k):
    # join rot[k],rot[k+1] and rot[k+2],rot[k+3]
    R=m.rot[v][k:]+m.rot[v][:k]
    (a,f1),(b,f2),(c,f3),(d,f4)=R
    if len({a,b,c,d})<4 or f2==f4: return None
    al=('J',a,b);be=('J',c,d)
    ren=lambda f:f2 if f==f4 else f
    oth=lambda e:m.E[e][1] if m.E[e][0]==v else m.E[e][0]
    E={e:(x[0],x[1],ren(x[2]),ren(x[3])) for e,x in m.E.items() if e not in (a,b,c,d)}
    E[al]=(oth(a),oth(b),ren(f1),f2);E[be]=(oth(c),oth(d),ren(f3),f2)
    mp={a:al,b:al,c:be,d:be}
    rot={w:[(mp.get(e,e),ren(f)) for e,f in L] for w,L in m.rot.items() if w!=v}
    return Map(E,rot,[w for w in m.V if w!=v],[f for f in m.F if f!=f4])
def sparse(V,ends):
    n=len(V)
    for k in range(2,n-1):
        for W in itertools.combinations(V,k):
            W=set(W)
            if sum(u in W and w in W for u,w in ends)>=2*(k-1): return False
    return True
def issp(m): 
    if any(x[0]==x[1] or x[2]==x[3] for x in m.E.values()): return False
    return sparse(m.V,[x[:2] for x in m.E.values()]),sparse(m.F,[x[2:] for x in m.E.values()])
def tree(ed,verts):
    p={v:v for v in verts}
    def f(x):
        while p[x]!=x:x=p[x]
        return x
    for u,w in ed:
        u=f(u);w=f(w)
        if u==w:return False
        p[u]=w
    return True
def sol(m):
    # full cell conditions on degree n multilinear: unknown = all n-subsets that hit every cell; equations sum over K in star of size j
    n=len(m.V)-1;L=list(m.E);ix={e:i for i,e in enumerate(L)}
    cells=[[e for e in L if v in m.E[e][:2]] for v in m.V]+[[e for e in L if f in m.E[e][2:]] for f in m.F]
    if any(len(m.E[e])<4 for e in L):return None
    unk={}
    for D in itertools.combinations(range(len(L)),n):
        if tree([m.E[L[i]][:2] for i in D],m.V) and tree([m.E[L[i]][2:] for i in D],m.F): unk[frozenset(D)]=len(unk)
    rows={}
    for D,i in unk.items():
        for e in D: rows.setdefault(D-{e},{})[i]=1
    # elimination mod P
    piv={}
    for r in rows.values():
        r=dict(r)
        while r:
            k=max(r)
            if k in piv:
                c=r[k]
                for j,x in piv[k].items():
                    y=(r.get(j,0)-c*x)%P
                    if y:r[j]=y
                    else:r.pop(j,None)
            else:
                iv=pow(r[k],P-2,P);piv[k]={j:x*iv%P for j,x in r.items()};break
    return len(unk)-len(piv),len(unk)
def rank(rows):
    piv={}
    for r in rows:
        r={k:v%P for k,v in r.items() if v%P}
        while r:
            k=max(r)
            if k in piv:
                c=r[k]
                for j,x in piv[k].items():
                    y=(r.get(j,0)-c*x)%P
                    if y:r[j]=y
                    else:r.pop(j,None)
            else:
                iv=pow(r[k],P-2,P);piv[k]={j:x*iv%P for j,x in r.items()};break
    return len(piv)
def full(m,d=None):
    n=len(m.V)-1 if d is None else d
    L=list(m.E);N=len(L)
    cells=[]
    for v in m.V: cells.append(frozenset(i for i,e in enumerate(L) if v in m.E[e][:2]))
    for f in m.F: cells.append(frozenset(i for i,e in enumerate(L) if f in m.E[e][2:]))
    unk={}
    for D in itertools.combinations(range(N),n):
        D=frozenset(D)
        if all(D&c for c in cells) and not any(c<=D for c in cells): unk[D]=len(unk)
    rows={}
    for D,i in unk.items():
        for e in D: rows.setdefault(('s',D-{e}),{})[i]=1
        for k,c in enumerate(cells): rows.setdefault((k,D-c,len(D&c)),{})[i]=1
    return len(unk)-rank(rows.values())
def cutdata(V,ends):
    n=len(V);r=[]
    for k in range(1,n):
        best=99
        for W in itertools.combinations(V,k):
            W=set(W);best=min(best,sum((u in W)!=(w in W) for u,w in ends))
        r.append(best)
    return tuple(r)
def step(m,v,k):
    R=m.rot[v][k:]+m.rot[v][:k]
    if len({x[0] for x in R})<4 or R[1][1]==R[3][1]: return None
    return smooth(m,v,k)
def ker(m,vs):
    """dim of solutions killed by the smoothings in vs=[(v,k)]"""
    n=len(m.V)-1;L=list(m.E);N=len(L);pos={e:i for i,e in enumerate(L)}
    cells=[frozenset(i for i,e in enumerate(L) if v in m.E[e][:2]) for v in m.V]+[frozenset(i for i,e in enumerate(L) if f in m.E[e][2:]) for f in m.F]
    unk={}
    for D in itertools.combinations(range(N),n):
        D=frozenset(D)
        if all(D&c for c in cells) and not any(c<=D for c in cells): unk[D]=len(unk)
    rows={}
    for D,i in unk.items():
        for e in D: rows.setdefault(('s',D-{e}),{})[i]=1
        for k,c in enumerate(cells): rows.setdefault((k,D-c,len(D&c)),{})[i]=1
        for j,(v,k) in enumerate(vs):
            R=m.rot[v][k:]+m.rot[v][:k];p=[pos[x[0]] for x in R]
            st=frozenset(p);A=len(D&{p[0],p[1]});B=len(D&{p[2],p[3]})
            rows.setdefault(('k',j,D-st,A,B),{})[i]=1
    return len(unk)-rank(rows.values())
if __name__=="__main__":
    random.seed(5);T=Counter()
    for t in range(150):
        m=torus(*random.choice([(5,1,2),(6,1,2),(7,1,2),(7,1,3),(3,2,0),(3,2,1),(4,2,1),(2,2,0),(2,2,1),(4,1,2)]))
        while m and len(m.V)>=3:
            if len(m.V)<=6 and all(x[0]!=x[1] and x[2]!=x[3] for x in m.E.values()):
                v=random.choice(m.V)
                c=cutdata(m.V,[x[:2] for x in m.E.values()]);cd=cutdata(m.F,[x[2:] for x in m.E.values()])
                T[(len(m.V),full(m),'k0',ker(m,[(v,0)]),'k1',ker(m,[(v,1)]),'both',ker(m,[(v,0),(v,1)]),min(c[1:-1]or(9,)),)]+=1
            m=step(m,random.choice(m.V),random.choice((0,1)))
    for k,c in sorted(T.items(),key=str):print(k,c)
