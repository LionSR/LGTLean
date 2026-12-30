from star import *
def heights():
    def gen(h):
        a=len(h)
        if a==8:
            yield tuple(h)
            return
        nb=[h[a^(1<<i)] for i in range(3) if bit(a,i)]
        for b in range(max(nb)-1,min(nb)+2):
            yield from gen(h+[b])
    yield from gen([0])
def code(h):return sum((z%2)<<i for i,z in enumerate(h))
def pairing(h,i,rule):
    a=[j for j in dirs if i%3!=j%3]
    def v(j,k):return sum(1<<(l%3) for l in [i,j,k] if l>=3)
    u,w,y,z=[h[v(a[t],a[(t+1)%4])] for t in range(4)]
    if u!=y:return 0,2
    if w!=z:return 1,2
    assert abs(u-w)==1
    return rule(u,w),1-rule(u,w)
def loops(x,p):
    edges={}
    for i in dirs:
        a=adjacent(x,i)
        if len(a)==2:pairs=[a]
        elif len(a)==4:pairs=[[a[:2],a[2:]],[(a[0],a[3]),a[1:3]],[(a[0],a[2]),(a[1],a[3])]][p[i]]
        else:assert not a; continue
        for j,k in pairs:
            edges[(i,j)]=(k,i)
            edges[(i,k)]=(j,i)
    z=0
    while edges:
        key=next(iter(edges)); y=key
        while True:
            k,i=edges.pop(y)
            edges.pop((i,k)); y=(k,i)
            if y==key:break
        z+=1
    return z
@functools.lru_cache(None)
def local(x,pairs):
    ls=tuple(i for i in dirs if len(adjacent(x,i))==4)
    a=np.array([loops(x,dict(zip(ls,p))) for p in it.product(*pairs)],dtype=int)
    return a.reshape((2,)*len(ls))
def val(h,rule,N=3):
    x=code(h)
    ls=tuple(i for i in dirs if len(adjacent(x,i))==4)
    pairs=tuple(pairing(h,i,rule) for i in ls)
    a=N**local(x,pairs)
    for j,i in enumerate(ls):a=on_axis(a,np.array([[1,0],[-1,N]]),j)
    return a,ls,pairs
if __name__=='__main__':
    for rule in [lambda u,w:u%2,lambda u,w:1-u%2,lambda u,w:int(u>w),lambda u,w:int(u<w)]:
        print('rule',rule(0,1),rule(1,2))
        for N in [2,3,4,8]:
            negatives=[]
            for h in heights():
                a,ls,pairs=val(h,rule,N)
                if np.min(a)<0:negatives.append((h,ls,pairs,a.ravel().tolist()))
            print(N,len(negatives),Counter(len(z[1]) for z in negatives))
            if negatives and N==3:print(negatives[0],min(negatives,key=lambda z:len(z[1])))
