from heights import *
from collections import Counter
def available(h,n=3):
    x=code(h)
    ls=tuple(i for i in dirs if len(adjacent(x,i))==4)
    pairs=tuple(pairing(h,i,lambda a,b:0) for i in ls)
    mats=n**local(x,pairs)
    good=[]
    for flips in it.product((0,1),repeat=len(ls)):
        v=mats
        for j,p in enumerate(flips):v=on_axis(v,np.array([[1,0],[-1,n]])[:,[p,1-p]],j)
        if np.min(v)>=0:good.append(flips)
    return ls,pairs,good
if __name__=='__main__':
 types=Counter()
 for h in heights():
    ls,pairs,good=available(h)
    if len(ls)<3:continue
    key=(len(ls),sum(p[1]==2 for p in pairs),len(good))
    if types[key]==0:
     print(key,h,ls,pairs,','.join(''.join(map(str,g))for g in good))
    types[key]+=1
 print(types)
