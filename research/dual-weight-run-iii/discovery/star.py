"""Explore SU(2) Haar weights from stars of occupied plaquettes on a three-torus."""
import numpy as np, itertools as it, functools, sys, random, math
from collections import Counter
import opt_einsum as oe
dirs = range(6) # 0..2 positive, 3..5 negative
J = np.array([[0,1],[-1,0]],dtype=int)
I = np.eye(2,dtype=int)
grams = np.array([[2,1],[1,2]],dtype=int) # inverse up to 1/6
root = 0.5*np.array([[math.sqrt(3)+1,math.sqrt(3)-1],[math.sqrt(3)-1,math.sqrt(3)+1]])
def bit(x,a):return (x>>a)&1
def occ(x,i,j):
    """Dual edge between two cubes opposite the common face with edges i,j."""
    a=(1<<(i%3) if i>=3 else 0) | (1<<(j%3) if j>=3 else 0)
    return bit(x,a)^bit(x,a^(1<<(3-i%3-j%3)))
def adjacent(x,i):return [j for j in dirs if j%3!=i%3 and occ(x,i,j)]
def eps(i,j):return I if ((i%3<j%3)==(j<3)) else J
def contraction(x,p):
    edges={}
    for i in dirs:
        a=adjacent(x,i)
        if len(a)==2:pairs=[a]
        elif len(a)==4:pairs=[a[:2],a[2:]] if not p[i] else [(a[0],a[3]),a[1:3]]
        else:assert not a;continue
        for j,k in pairs:
            t=eps(i,j) @ J @ eps(i,k).T
            edges[(i,j)]=((k,i),t)
            edges[(i,k)]=((j,i),t.T)
    z=1
    while edges:
        key=next(iter(edges)); y=key; t=I
        while True:
            (k,i),A=edges.pop(y)
            edges.pop((i,k))
            t=t@A;y=(k,i)
            if y==key:break
        v=int(np.trace(t))
        assert v
        z*=v
    return z
@functools.lru_cache(None)
def star(x):
    ls=tuple(i for i in dirs if len(adjacent(x,i))==4)
    ns=sum(len(adjacent(x,i))==2 for i in dirs)
    a=np.array([contraction(x,dict(zip(ls,p))) for p in it.product(range(2),repeat=len(ls))],dtype=int).reshape((2,)*len(ls))
    return ls,a,ns
def on_axis(a,m,i):return np.moveaxis(np.tensordot(m,a,axes=(1,i)),0,i)
@functools.lru_cache(None)
def star_scaled(x,sym=False):
    ls,a,ns=star(x)
    for j,i in enumerate(ls):
        if sym:a=on_axis(a,root,j)
        elif i>=3:a=on_axis(a,grams,j)
    return ls,a,ns
def net(L,cubes,tw=(0,0,0),sym=False):
    def x(v):return int(cubes[tuple(i%L for i in v)])^(sum(t*(i//L) for t,i in zip(tw,v))%2)
    arrays=[];labels=[];n2=n4=0
    for a in it.product(range(L),repeat=3):
        h=sum(x(tuple(ai-bit(i,j) for j,ai in enumerate(a)))<<i for i in range(8))
        ls,q,b=star_scaled(h,sym);n2+=b;n4+=len(ls)
        ids=[]
        for i in ls:
            v=list(a)
            if i>=3:v[i-3]=(v[i-3]-1)%L
            ids.append((tuple(v),i%3))
        arrays.append(q);labels.append(ids)
    assert n2%2==n4%2==0
    return arrays,labels,n2//2,n4//2
def calc(L,cubes,tw=(0,0,0),sym=False,ret=False):
    arrays,labels,n2,n4=net(L,cubes,tw,sym)
    args=[]
    for q,ids in zip(arrays,labels):args.extend([q.astype(float),ids])
    if ret:return args,n2,n4
    return float(oe.contract(*args,[],optimize='greedy'))/2**n2/6**n4
if __name__=='__main__':
    counts=Counter()
    for x in range(128):
        l,a,b=star(x)
        l,d,b=star_scaled(x,True)
        counts[(len(l),b)]+=1
        if l and counts[(len(l),b)]<=2:
            print(f'{x:08b}',l,b, a.ravel(),np.around(d.ravel(),3))
    print(counts)
    for ds in [[(0,0,0)],[(0,0,0),(1,1,0),(1,0,1)],list(it.islice((v for v in it.product(range(4),repeat=3) if sum(v)%2==0),32))]:
        L=5;x=np.zeros((L,L,L),dtype=int)
        for v in ds:x[v]=1
        z=calc(L,x)
        print('case',len(ds),z,np.log2(abs(z)))
