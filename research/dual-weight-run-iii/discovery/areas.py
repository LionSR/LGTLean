from heights import *
from fractions import Fraction as Q
from collections import Counter
def raw(x,n):
    ls,a,ns=star(x)
    A=ns+len(ls)*2
    sm={}
    for p in it.product(range(2),repeat=len(ls)):
        b=dict(zip(ls,p))
        def sides(i,j):return sum(1<<(l%3) for l in (i,j[0],j[1]) if l>=3)
        s={}
        for i in ls:
            f=adjacent(x,i)
            s[i]=1-bit(x,sides(i,f)) ^ b[i]
        sm[p]=loops(x,s)
    amps={}
    for p in sm:
        amps[p]=sum((-1)**(sum(p)-sum(t))*n**(sum(t)+k) for t,k in sm.items() if all(x<=y for x,y in zip(t,p)))
    M2=0 #z*z,(n*n-1)**sum(p)) for p,z in amps.items())
    return A,ls,sm[(0,)*len(ls)],M2,amps
if __name__=='__main__':
 for n in (2,3,4,5,10):
    regs={}
    for x in range(256):
        A,l,k,M2,amps=raw(x,n)
        f=raw(255-x,n)[2]
        assert all(a>=0 for a in amps.values())
        assert 2*k+x.bit_count()>=A and 3*(k+f)>=A
        assert M2**6<=n**(5*A)
        assert M2**3<=(2*n**2)**A
        z=2-2*math.log(M2,n)/A if A else 2
        regs.setdefault((A,len(l),k,f,M2,z),x)
    print(n,min((z,x) for (*_,z),x in regs.items()))
    if n==2:
        for a,x in regs.items():print('{:08b}'.format(x),a)
