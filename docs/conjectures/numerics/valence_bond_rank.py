"""Rank of the valence bond states of the dimer coverings of the connected cubic graphs.

Usage: python3 valence_bond_rank.py 4 6 8 10
"""
import itertools
import random
import sys

import networkx as nx

P=(1<<61)-1
def matchings(n,adj):
    out=[]
    def go(free,m):
        if not free: out.append(tuple(m)); return
        v=min(free)
        for w in adj[v]:
            if w in free: go(free-{v,w},m+[(v,w)])
    go(frozenset(range(n)),[]); return out
def rank(n,adj,seed=1):
    M=matchings(n,adj); R=random.Random(seed); rows=[]
    if not M: return 0,0
    piv={}
    r=0
    for _ in range(len(M)+3):
        y=[(R.randrange(P),R.randrange(P)) for _ in range(n)]
        row=[]
        for m in M:
            x=1
            for a,b in m: x=x*(y[a][0]*y[b][1]-y[a][1]*y[b][0])%P
            row.append(x)
        for c,pr in piv.items():
            f=row[c]
            if f: row=[(s-f*t)%P for s,t in zip(row,pr)]
        c=next((i for i,x in enumerate(row) if x),None)
        if c is not None:
            iv=pow(row[c],P-2,P); piv[c]=[x*iv%P for x in row]
    return len(M),len(piv)

# connected cubic graphs up to isomorphism, by exhaustive search
def cubic(n):
    seen={};out=[]
    def go(adj):
        v=next((i for i in range(n) if len(adj[i])<3),None)
        if v is None:
            G=nx.Graph([(i,j) for i in range(n) for j in adj[i] if i<j])
            if nx.is_connected(G):
                h=nx.weisfeiler_lehman_graph_hash(G,iterations=4)+str(sorted(nx.triangles(G).values()))+str(round(sum(x**6 for x in nx.adjacency_spectrum(G)).real))+str(sorted(sum(1 for _ in nx.simple_cycles(G,5)) for _ in[0]))
                if not any(nx.is_isomorphic(G,H) for H in seen.get(h,[])): seen.setdefault(h,[]).append(G);out.append(G)
            return
        # used vertices first, then the lowest fresh ones
        need=3-len(adj[v]); used=[w for w in range(v+1,n) if len(adj[w])<3 and adj[w] and w not in adj[v]]
        fresh=[w for w in range(v+1,n) if not adj[w]]
        for k in range(min(need,len(used))+1):
            if need-k>len(fresh): continue
            for c in itertools.combinations(used,k):
                a=[set(x) for x in adj]
                for w in list(c)+fresh[:need-k]: a[v].add(w);a[w].add(v)
                go(a)
    go([set() for _ in range(n)]); return out
if __name__=="__main__":
    for n in map(int,sys.argv[1:]):
        L=cubic(n);bad=[]
        for G in L:
            m,r=rank(n,[set(G[i]) for i in range(n)])
            if r<m: bad.append((G,m,r))
        print(n,"cubic",len(L),"deficient",len(bad),flush=True)
        for G,m,r in bad: print('  coverings',m,'rank',r,'edges',sorted(G.edges))
