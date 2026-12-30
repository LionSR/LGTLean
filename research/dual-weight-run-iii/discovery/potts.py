import sys
from pathlib import Path
sys.path.append(str(Path(__file__).resolve().parents[3] / 'scripts'))
from check_cubical_weights import *
def potts_graph(x,arms):
    fixed = [(i,i) for i in range(8)]
    for i in range(8):
        for j in (1,2,4):
            if i & j == 0 and (x >> i) & 1 == 0 and (x >> (i+j)) & 1 == 0:
                fixed.append((i,i+j))
    bridges=[]
    for arm in arms:
        k = 1 << (abs(arm)-1)
        u, v = [i for i in range(8) if bool(i & k)==(arm<0) and (x >> i) & 1==0]
        bridges.append((u,v))
    return fixed,bridges

def free_edges(fixed,bridges,b):
    edges=fixed+[e for j,e in enumerate(bridges) if b & (1 << j)==0]
    return len(set(components(edges).values()))

def check():
    entries=0
    for x in range(256):
        a,arms,first,ps=star(x)
        fixed,bridges=potts_graph(x,arms)
        free=free_edges(fixed,bridges,0)
        for b,p in ps.items():
            entries+=1
            q=Counter()
            for t in masks(b):
                q[first + 2*(free_edges(fixed,bridges,t)-free)] += (-1)**(b.bit_count()-t.bit_count())
            q={k:z for k,z in q.items() if z}
            assert p==q,(x,b,p,q)
    print('all cleared',entries)
if __name__=='__main__':check()
