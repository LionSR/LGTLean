from heights import *
def rotated(h,N,rule,rot):
    x=code(h)
    ls=tuple(i for i in dirs if len(adjacent(x,i))==4)
    pairs=tuple(pairing(h,i,rule) for i in ls)
    a=N**local(x,pairs)
    for j,i in enumerate(ls):
        v=min(h[k] for k in range(8) if bit(k,i%3)==(i>=3))
        if pairs[j][1]==2:m=rot[1+v%2] if len(rot)>=3 else rot[1]
        else:m=rot[0]
        a=on_axis(a,m,j)
    return a,ls,pairs
def rotmatrix(N,angle,flip=1):
    A=np.array([[1.,0],[-1/math.sqrt(N*N-1),N/math.sqrt(N*N-1)]])
    B=np.array([[math.cos(angle),math.sin(angle)],[-math.sin(angle),math.cos(angle)]])
    return np.diag([1,flip])@B@A
if __name__=='__main__':
 for N in [2,3,4]:
    a=math.acos(1/N)
    for flip in [1,-1]:
     for r in [0,a/2,a,(a-math.pi)/2]:
        neg=[]
        for h in heights():
            b,ls,pairs=rotated(h,N,lambda u,w:u%2,[rotmatrix(N,0),rotmatrix(N,r,flip)])
            if b.min()<-.0001:neg.append((h,ls,pairs,np.round(b.ravel()/b.max(),4).tolist()))
        print(N,flip,round(r,2),len(neg),Counter(len(z[1]) for z in neg),Counter(sum(y[1]==2 for y in z[2]) for z in neg))
        if neg and r==a/2:print(min(neg,key=lambda z:len(z[1])))
