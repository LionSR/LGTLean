from disc import *
import scipy.optimize as so
import scipy.sparse as sp
import numpy as np,sys,os,warnings
warnings.filterwarnings('ignore',message='Unrecognized options')
def trial(discs,caps,cutoff=20,mode='binary'):
 target=Counter(e for f in discs for e in sides(f)); seam={e for e in target if target[e]==2}
 assert len(seam)==1
 occ={e: not sign for f in discs for e,sign in path(f)if e not in seam}
 avoid=seam.copy()
 for f,(k,i) in zip(discs,caps):
  v,a,b,_=f
  if i==0:continue
  if not (0<=v//(3**k)%3+i<3):return
  cap=set((x+(0 if i==1 else -3**k),k) for x in (v,v+3**a,v+3**b,v+3**a+3**b))|{(x+i*3**k,j) for x,j in sides(f)}
  if cap&avoid or cap&set(occ):return
  avoid.update(cap)
 fs=[]
 for v in range(81):
  for a,b in combinations(range(4),2):
   if v//3**a%3==2 or v//3**b%3==2:continue
   for s in (True,False):
    f=(v,a,b,s)
    if not (avoid&set(sides(f))) and all(e not in occ or occ[e]==u for e,u in path(f)):
     fs.append(f)
 pos=defaultdict(list);neg=defaultdict(list)
 for j,f in enumerate(fs):
  for e,u in path(f):(pos if u else neg)[e].append(j)
 A=[];low=[];up=[]
 def row(pos,neg,lo,hi):
  A.append({**{i:1 for i in pos},**{j:-1 for j in neg}});low.append(lo);up.append(hi)
 for e in set(pos)|set(neg)|set(occ):
  if e in occ:row(pos[e]+neg[e],[],2,2)
  else:
   row(pos[e],neg[e],0,0)
   row(pos[e],[],0,1)
 both=defaultdict(list)
 for j,f in enumerate(fs):both[f[:3]].append(j)
 for js in both.values():
  if len(js)>1:row(js,[],0,1)
 l=len(fs)
 cost=np.ones(l)
 for k in range(110):
  a=sp.lil_matrix((len(A),l))
  for i,values in enumerate(A):
   for j,v in values.items():a[i,j]=v
  res=so.milp(cost,integrality=1,bounds=so.Bounds(0,1),constraints=so.LinearConstraint(a.tocsr(),low,up),options={'time_limit':cutoff,'threads':1,'mip_rel_gap':0.05})
  if res.x is None:return
  used=[i for i in range(l) if res.x[i]>0.5]
  S=[fs[i]for i in used]
  q,gl,w,rest=glue(S,discs=discs)
  while len(w)>2 and w[0]==(w[-1][0],not w[-1][1]):w=w[1:-1]
  if not rest and len(w)==12 and w[:6]==w[6:]:
   print('found',len(S),caps,discs,round(res.fun),round(res.mip_dual_bound,2),k,flush=True)
   print('surface',repr(S),flush=True);return S
  # Cut off any independent disc or disconnected components.
  c=[i for i in used if fs[i]not in rest]
  def nocut(c):
   if not c:return
   row(c,[],0,len(c)-1)
  nocut(c);nocut([i for i in used if fs[i]in rest])
 return
if __name__=='__main__':
 for v in (39,36,12,9,30,27,3,0):
  discs=((v,0,1,False),(v+1,0,1,False))
  for caps in (((2,1),(3,1)),((2,1),(2,-1)),((2,1),(3,-1)),((2,-1),(3,-1)),((2,0),(3,0))):
   print('trial',v,caps,flush=True)
   trial(discs,caps,6)
