from pinch import *
from collections import defaultdict
import re
from itertools import product,permutations,combinations
from pathlib import Path
src=(Path(__file__).resolve().parents[3] / 'LGTLean/DualWeights/NegativeWeight.lean').open().read().split('def firstFace')[1].split('def surface')[0]
surf=[(int(v),int(a),int(b),s=='true') for v,a,b,s in re.findall(r'\((\d+), ⟨\((\d), (\d)\), by decide⟩, (true|false)\)',src)]
assert len(surf)==34
def stretch(fs):
 for v,a,b,s in fs:
  if a==0:
   yield (v,a,b,s)
   yield (v+1,a,b,s)
  else:yield (v+v%3,a,b,s)
extended=list(stretch(surf))
d1,d2=(39,0,1,False),(40,0,1,False)
def path(f):
 return [(x,b) for (x,_),b in word(f,set())]
def glue(fs,start=None,randomized=False,discs=(d1,d2)):
 ns=Counter(e for f in fs for e in sides(f))
 target=Counter(e for f in discs for e in sides(f))
 seam={e for e in target if target[e]==2}
 assert len(seam)==1 and not (seam&set(ns))
 shared=set(target)
 assert set(ns.values())=={2} and all(ns[e]==2 for e in shared-seam)
 words={f:path(f) for f in fs}
 q=fs[0] if start is None else start
 rest=fs.copy();rest.remove(q)
 w=words[q];gl=[]
 while rest:
  choices=[(h,x)for x in w if x[0] not in shared for h in rest if (x[0],not x[1]) in words[h]]
  if not choices:break
  h,x=(randomized.choice(choices) if randomized else choices[0])
  gl.append((h,x));rest.remove(h)
  w=reduce(cut(w,x)+cut(words[h],(x[0],not x[1])))
 return q,gl,w,rest
def show(fs,discs=(d1,d2)):
 ns=Counter(e for f in fs for e in sides(f))
 print('area',len(fs),'links',len(ns),'box',[sorted({v//(3**i)%3 for v,j in ns})for i in range(4)])
 q,gl,w,rest=glue(fs,discs=discs)
 print('word',w,'rest',len(rest))
 assert w[:6]==w[6:] or (len(w)%2==0 and len(w)>=12)
 assert Counter((e,b) for f in fs+list(discs)*2 for e,b in path(f))==Counter((e,not b)for f in fs+list(discs)*2 for e,b in path(f))
 for f in discs:
  v,a,b,_=f
  for k in set(range(4))-{a,b}:
   for i in (1,-1):
    cap=set((x+(0 if i==1 else -3**k),k) for x in (v,v+3**a,v+3**b,v+3**a+3**b))|{(x+i*3**k,j) for x,j in sides(f)}
    print(f,k,i,'intersect',len(cap&set(ns)),cap&set(ns))
if __name__=='__main__':show(extended)
