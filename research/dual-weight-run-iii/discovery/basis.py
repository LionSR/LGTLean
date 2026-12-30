from star import *
def order(x,i):
    a=[j for j in dirs if i%3!=j%3]
    v=sum(1<<(j%3) for j in [i]+a[:2] if j>=3)
    return bit(x,v)
def basis(x,i):
    t=order(x,i)
    r=np.array([[.5,0],[-.5/math.sqrt(3),1/math.sqrt(3)]])
    return r[:,[t,1-t]]@np.diag([1.,-1.])
def norm(x):
    l,a,b=star(x)
    for j,i in enumerate(l):a=on_axis(a,basis(x,i),j)
    return l,a,b
if __name__=='__main__':
    counts=Counter()
    for x in range(256):
        l,a,b=norm(x);r=np.round(a.ravel(),5)
        z=(len(l),tuple(sorted(r)));counts[z]+=1
        if l and counts[z]==1:print(f'{x:08b}',l,b,r)
def suN(x,n=3):
    ls=tuple(i for i in dirs if len(adjacent(x,i))==4)
    ns=sum(len(adjacent(x,i))==2 for i in dirs)
    z=[]
    for p in it.product(range(2),repeat=len(ls)):
        sg=(-1)**sum(p)
        c=contraction(x,dict(zip(ls,p)))
        z.append(n**int(round(math.log2(abs(c)))))
    a=np.array(z,dtype=float).reshape((2,)*len(ls))
    for j,i in enumerate(ls):
        t=order(x,i)
        r=np.array([[1,0],[-1/math.sqrt(n*n-1),n/math.sqrt(n*n-1)]])/n
        a=on_axis(a,r[:,[t,1-t]],j)
    return ls,a,ns
