from basis import *
from heights import loops
vecs=[tuple(t*(k==j) for k in range(3)) for t in [1,-1] for j in range(3)]
def add(v,w):return tuple(a+b for a,b in zip(v,w))
def bitcoords(j):return tuple(bit(j,i) for i in range(3))
@functools.cache
def local(x,i):
 ls=tuple(j for j in dirs if len(adjacent(x,j))==4)
 if len(ls)!=1:return 0
 assert i in ls and order(x,i) in (0,1)
 return loops(x,{i:order(x,i)})-loops(x,{i:1-order(x,i)})
def case(z):
 S=set(z)
 area=sum(add(p,w) not in S for p in S for w in vecs)
 stars=Counter()
 for p in S:
  for k in range(8):
   stars[add(p,bitcoords(k))]+=1<<k
 hits={}
 for v,x in stars.items():
  for i in range(3):
   if len(adjacent(x,i))==4:
    y=stars[add(v,vecs[i])]
    hits[v,i]=(local(x,i),local(y,i+3))
 return area,hits
if __name__=='__main__':
 for k in range(2,9):
  for z in it.combinations(it.product(range(2),repeat=3),k):
   a,h=case(z)
   if len(h)==1 and -1 in (v*w for v,w in h.values()): print(k,a,sorted(z),h);break
