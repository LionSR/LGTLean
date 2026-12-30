from collections import Counter
from itertools import product
from random import Random
def shift(v,i):return v+3**i
def faces(ds):
 cubes=set(ds);p=[]
 for v in sorted(cubes):
  for k in range(3):
   a,b=[i for i in range(3) if i!=k]
   if v-3**k not in cubes:p.append((v,a,b,k==1))
   if v+3**k not in cubes:p.append((v+3**k,a,b,k!=1))
 return p
def sides(f):
 v,a,b,p=f
 return [(v,a),(shift(v,a),b),(shift(v,b),a),(v,b)]
def word(f,sels):
 ss=sides(f)
 order=[0,1,2,3] if f[-1] else [3,2,1,0]
 return [((e,e in sels and i<2),i<2) for i,j in enumerate(order) for e in [ss[j]]]
def cut(w,x):
 i=w.index(x)
 return w[i+1:]+w[:i]
def reduce(w):
 z=[]
 for a,b in w:
  if z and z[-1]==(a,not b):z.pop()
  else:z.append((a,b))
 return z
def des(x):
 (e,f),s=x
 return f"(.{'inr' if f else 'inl'} ({e[0]}, {e[1]}), {str(s).lower()})"
def face(f):
 v,a,b,s=f
 return f"(({v}, ⟨({a}, {b}), by decide⟩), {str(s).lower()})"
def cert(ds,do_print=False):
 fs=faces(ds)
 ns=Counter(e for f in fs for e in sides(f))
 assert set(ns.values())<={2,4}
 sels={e for e,v in ns.items() if v==4}
 if do_print:print('cubes',ds,'faces',len(fs),'occupied links',len(ns),'singular',sels)
 assert len(sels)==1
 sel=next(iter(sels));target=[((sel,True),True),((sel,False),False)]*2
 words={f:word(f,sels) for f in fs}
 assert Counter(e for w in words.values() for e,b in w if b and e[0]!=sel)==Counter(e for w in words.values() for e,b in w if not b and e[0]!=sel)
 r=Random(1977)
 def choices(w,rest):
  return [(h,x) for x in w if x[0][0]!=sel for h in rest if (x[0],not x[1]) in words[h]]
 for rep in range(1000):
  q=fs[0] if rep==0 else r.choice(fs)
  rest=fs.copy();rest.remove(q)
  w=words[q]
  gl=[]
  while rest:
   c=choices(w,rest)
   if not c:break
   h,x=c[0] if rep==0 else r.choice(c)
   gl.append((h,x));rest.remove(h)
   w=reduce(cut(w,x)+cut(words[h],(x[0],not x[1])))
  if not rest and w==target:
   if do_print:
    print('certificate',rep)
    print(face(q))
    print('[',',\n    '.join('('+face(h)+', '+des(x)+')' for h,x in gl),']')
   return q,gl
 raise ValueError(w)
if __name__=='__main__':
 cert([0,9,3,10,4],True)
