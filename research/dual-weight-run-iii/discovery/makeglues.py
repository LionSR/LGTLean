from disc import *
from ast import literal_eval
S=literal_eval(next(l[8:]for l in open(Path(__file__).with_name('first-solution.txt')) if l.startswith('surface')))
p=[((42,0),False),((39,1),False),((39,0),True)]
q=[((40,0),True),((41,1),True),((43,0),False)]
c=p+q
def F(f):
 v,a,b,s=f
 return f"({v}, ⟨({a}, {b}), by decide⟩, {str(s).lower()})"
def X(x):
 (v,a),s=x
 return f"(({v}, {a}), {str(s).lower()})"
def certificate(S,discs=(d1,d2)):
 r=Random(1980)
 for i in range(20000):
  start,L,w,rest=glue(S,r.choice(S),r,discs)
  if w==c*2:
   assert not rest
   return F(start),"["+ ",\n    ".join('('+F(g)+', '+X(k)+')' for g,k in L)+"]"
 raise Exception('no certificate')
if __name__=='__main__':
 a,b=certificate(S)
 print(a,'\n',b,sep='')
