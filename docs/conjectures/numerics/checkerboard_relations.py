"""Relations between the valence bond states of the checkerboard lattice on tori and of other 4-regular graphs.

The spins are the edges of a 4-regular graph, and each vertex (crossed plaquette) has the singlet of its two incoming
edges in an Eulerian orientation. The program compares the number of relations, modulo a prime, with V + 2.
"""
import networkx as nx,random,itertools,sys
import numpy as np
P=2147483629
def euler(n,E):
    inc=[[] for _ in range(n)]
    for e,(a,b) in enumerate(E): inc[a].append((e,0)); inc[b].append((e,1))
    out=[];s=[0]*len(E);ind=[0]*n;od=[0]*n
    def go(e):
        if e==len(E): out.append(tuple(s));return
        a,b=E[e]
        for k,(t,h) in enumerate(((a,b),(b,a))):
            if ind[h]<2 and od[t]<2:
                s[e]=h;ind[h]+=1;od[t]+=1;go(e+1);ind[h]-=1;od[t]-=1
    go(0);return out
def rank(n,E,seed=0):
    S=euler(n,E);M=len(S);R=np.random.default_rng(seed)
    pairs=[]
    for s in S:
        q=[[] for _ in range(n)]
        for e,h in enumerate(s): q[h].append(e)
        pairs.append(q)
    A=np.array(pairs) # M,n,2
    K=M+3;rows=np.empty((K,M),dtype=np.int64)
    for k in range(K):
        y=R.integers(0,P,size=(len(E),2),dtype=np.int64)
        a=y[A[:,:,0]];b=y[A[:,:,1]]
        br=((a[...,0]*b[...,1])%P-(a[...,1]*b[...,0])%P)%P
        z=np.ones(M,dtype=np.int64)
        for v in range(n): z=z*br[:,v]%P
        rows[k]=z
    r=0
    for c in range(M):
        nz=np.nonzero(rows[r:,c])[0]
        if len(nz)==0: continue
        i=r+nz[0]; rows[[r,i]]=rows[[i,r]]
        rows[r]=rows[r]*pow(int(rows[r,c]),P-2,P)%P
        f=rows[r+1:,c].copy(); rows[r+1:]=(rows[r+1:]-f[:,None]*rows[r][None,:]%P)%P
        r+=1
        if r==K: break
    return M,r
def sgn(p):
    s=1;p=list(p)
    for i in range(len(p)):
        while p[i]!=i:
            j=p[i];p[i],p[j]=p[j],p[i];s=-s
    return s
def modrank(R):
    R=[list(r) for r in R];r=0
    for c in range(len(R[0])):
        i=next((i for i in range(r,len(R)) if R[i][c]%P),None)
        if i is None: continue
        R[r],R[i]=R[i],R[r];iv=pow(R[r][c],P-2,P);R[r]=[x*iv%P for x in R[r]]
        for k in range(r+1,len(R)):
            f=R[k][c]
            if f:R[k]=[(x-f*y)%P for x,y in zip(R[k],R[r])]
        r+=1
        if r==len(R):break
    return r
def test(name,n,E):
    S=euler(n,E);m=len(E);eps=[]
    for s in S:
        q=[[] for _ in range(n)]
        for e,h in enumerate(s): q[h].append(e)
        x=sgn([e for v in q for e in v])
        for e,h in enumerate(s): x*= 1 if h==E[e][1] else -1
        eps.append((x,q))
    vecs=[[x for x,_ in eps]]+[[x*(1 if s[e]==E[e][1] else -1) for (x,_),s in zip(eps,S)] for e in range(m)]
    ok=True;R=random.Random(3)
    for _ in range(6):
        y=[(R.randrange(P),R.randrange(P)) for _ in range(m)];val=[]
        for _,q in eps:
            z=1
            for a,b in q: z=z*(y[a][0]*y[b][1]-y[a][1]*y[b][0])%P
            val.append(z)
        ok&=all(sum(c*z for c,z in zip(v,val))%P==0 for v in vecs)
    M,r=rank(n,E);print(name,"relations hold",ok,"their rank",modrank(vecs),"all relations",M-r,"V+2 =",n+2,flush=True)
def torus(a,b): return a*b,[(y*a+x,y*a+(x+1)%a) for y in range(b) for x in range(a)]+[(y*a+x,(y+1)%b*a+x) for y in range(b) for x in range(a)]
test("K5",5,list(nx.complete_graph(5).edges));test("octahedron",6,list(nx.octahedral_graph().edges));test("K44",8,list(nx.complete_bipartite_graph(4,4).edges))
for a,b in((2,2),(2,3),(3,3),(2,4),(3,4)):test(f"torus {a}x{b}",*torus(a,b))


# a graph with a cut of two edges: more than V + 2 relations
cut_graph = [(o + a, o + b) for o in (0, 5) for a in range(5) for b in range(a + 1, 5) if (a, b) != (0, 1)]
test("two K5 without an edge", 10, cut_graph + [(0, 5), (1, 6)])
