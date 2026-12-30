from makeglues import *
def cap(d,k):
 v,a,b,s=d; assert not s and a==0 and b==1
 fs=[(v+3**k,a,b,False),(v,a,k,False),(v+3**b,a,k,True),
     (v,b,k,True),(v+3**a,b,k,False)]
 assert Counter((e,t) for f in fs+[d[:-1]+(True,)]for e,t in path(f))==Counter((e,not t) for f in fs+[d[:-1]+(True,)]for e,t in path(f))
 return fs
def cert(fs,d):
 from random import Random
 r=Random(147)
 wds={f:path(f) for f in fs}
 for i in range(1000):
  st=r.choice(fs)
  w=wds[st]
  rest=[f for f in fs if f!=st];L=[]
  while rest:
   h,x=r.choice([(f,z) for z in w for f in rest if (z[0],not z[1]) in wds[f]])
   L.append((h,x));rest.remove(h)
   w=reduce(cut(w,x)+cut(wds[h],(x[0],not x[1])))
  if w==path(d):
   return F(st)+'\n['+',\n    '.join('('+F(g)+', '+X(k)+')' for g,k in L)+"]"
 raise Exception('no certificate')
if __name__=='__main__':
 for d,k in ((d1,2),(d2,3)):
  print(cert(cap(d,k),d))
