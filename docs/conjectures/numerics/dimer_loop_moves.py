"""Components of the plaquette moves in the flux sectors of the dimer-loop model.

Usage: python3 dimer_loop_moves.py a b M
"""
# dimer-loop configurations m: edges -> {0..M}, sum M at each site, on an a x b torus (a,b even); components of the unit plaquette moves in the flux sectors
import sys,collections
def run(a,b,M=2):
    N=a*b;H=lambda x,y:2*((y%b)*a+x%a);Ve=lambda x,y:H(x,y)+1
    order=[];ends=[]
    for y in range(b):
        for x in range(a):
            ends.append(((y*a+x),(y*a+(x+1)%a)));ends.append(((y*a+x),(((y+1)%b)*a+x)))
    E=len(ends);last=[max(e for e in range(E) if v in ends[e]) for v in range(N)]
    conf=[];m=[0]*E;s=[0]*N
    sys.setrecursionlimit(10000)
    def go(e):
        if e==E: conf.append(tuple(m));return
        u,v=ends[e]
        for k in range(M+1):
            if s[u]+k>M or s[v]+k>M:break
            s[u]+=k;s[v]+=k;m[e]=k
            if (last[u]!=e or s[u]==M) and (last[v]!=e or s[v]==M): go(e+1)
            s[u]-=k;s[v]-=k
        m[e]=0
    go(0)
    ix={c:i for i,c in enumerate(conf)};p=list(range(len(conf)))
    def f(i):
        while p[i]!=i:p[i]=p[p[i]];i=p[i]
        return i
    pl=[(H(x,y),Ve(x+1,y),H(x,y+1),Ve(x,y)) for x in range(a) for y in range(b)]
    for c,i in ix.items():
        for q in pl:
            if c[q[0]]>0 and c[q[2]]>0 and c[q[1]]<M and c[q[3]]<M:
                d=list(c);d[q[0]]-=1;d[q[2]]-=1;d[q[1]]+=1;d[q[3]]+=1
                j=ix.get(tuple(d))
                if j is not None:p[f(i)]=f(j)
    def flux(c):
        wx=sum((-1)**(y)*c[H(0,y)] for y in range(b)); wy=sum((-1)**(x)*c[Ve(x,0)] for x in range(a)); return wx,wy
    comp=collections.defaultdict(set);cnt=collections.Counter()
    for c,i in ix.items(): comp[flux(c)].add(f(i));cnt[flux(c)]+=1
    print(f"{a}x{b} M={M} configurations {len(conf)}")
    for k in sorted(comp):
        if k>=(0,0) : print("  flux",k,"configurations",cnt[k],"components",len(comp[k]))
a,b,M=map(int,sys.argv[1:]);run(a,b,M)
