"""The operator D^dagger D = T_A T_B (T_A T_B)^dagger on a sector of a trivalent SU(3) vertex, for symbolic quanta, and the
nondegeneracy of C_T = D D^dagger in all sectors of dimension three and four (docs/conjectures/seventh_casimir.md).

A ket has the quanta a_i = l_12, l_23, l_31 and b_i = l_21, l_32, l_13 and t >= 0. In the naive kets D^dagger D has nine diagonals; the
entry from the ket (a, b) to the ket (a + j, b - j) is a polynomial over a common denominator. Exact computation in Z[a, b, t]:
  * the entries for |j| <= 2 are products of falling factorials and a polynomial without negative coefficients;
  * on sectors with three kets all 2 x 2 minors have no negative coefficients and a positive constant term.
The formula is compared with the matrices of seventh_casimir.py. Needs python-flint; about four minutes."""
import itertools,random,time
from fractions import Fraction as Q
from flint import fmpz_mpoly_ctx,Ordering
import seventh_casimir as s7
ctx=fmpz_mpoly_ctx.get(['a1','a2','a3','b1','b2','b3','t'],Ordering.degrevlex)
class F:
    __slots__=('n','d')
    def __init__(s,n,d=None):s.n=n;s.d=d if d is not None else ctx.constant(1)
    def red(s):
        g=s.n.gcd(s.d);return F(s.n//g,s.d//g)
    @staticmethod
    def c(x):return x if isinstance(x,F) else F(ctx.constant(int(x)))
    def __add__(s,o):
        o=F.c(o)
        if s.d==o.d:return F(s.n+o.n,s.d).red()
        g=s.d.gcd(o.d);p=o.d//g;q=s.d//g
        return F(s.n*p+o.n*q,s.d*p).red()
    __radd__=__add__
    def __mul__(s,o):o=F.c(o);return F(s.n*o.n,s.d*o.d).red()
    __rmul__=__mul__
    def __neg__(s):return F(-s.n,s.d)
    def __truediv__(s,o):o=F.c(o);return F(s.n*o.d,s.d*o.n).red()
    def __bool__(s):return s.n!=0
class K: zero=F.c(0); one=F.c(1)
a1,a2,a3,b1,b2,b3,t=[F(x) for x in ctx.gens()]
I3=range(3);D=lambda I,J:3*I+J
P=[(s,(-1)**sum(s[i]>s[j] for i in I3 for j in range(i+1,3))) for s in itertools.permutations(I3)]
def run(base,f,maxdeg=6):
    # base: 9 entries (field), f: dict shift->coef with zero diagonal shift
    val=lambda m,p: base[p]+m[p]
    def add(d,m,c):
        if c:
            v=d.get(m,K.zero)+c
            if v:d[m]=v
            else:d.pop(m,None)
    # harmonic extension : solve order by order
    h=dict(f);layer=dict(f)
    allh={0:dict(f)}
    H=dict(f)
    for deg in range(1,maxdeg+1):
        new={}
        # candidates: from monomials m of degree deg-1: l with l[II]+1, l[JK]+1,l[JI]-1,l[IK]-1
        cand=set()
        for m in allh[deg-1]:
            for I in I3:
                for J in I3:
                    if J==I:continue
                    for Kk in I3:
                        if Kk==I:continue
                        l=list(m);l[D(I,I)]+=1;l[D(J,Kk)]+=1;l[D(J,I)]-=1;l[D(I,Kk)]-=1
                        if min(l[0],l[4],l[8])>=0:cand.add(tuple(l))
        # also JK diagonal J=Kk raises degree by 2
        if deg>=2:
            for m in allh[deg-2]:
                for I in I3:
                    for J in I3:
                        if J==I:continue
                        l=list(m);l[D(I,I)]+=1;l[D(J,J)]+=1;l[D(J,I)]-=1;l[D(I,J)]-=1
                        cand.add(tuple(l))
        for l in cand:
            if l[0]+l[4]+l[8]!=deg:continue
            I=0 if l[0] else 1 if l[4] else 2
            off=sum(val(l,D(I,x))+val(l,D(x,I)) for x in I3 if x!=I);n=l[D(I,I)]-1
            tt=K.zero
            for J in I3:
                if J==I:continue
                for Kk in I3:
                    if Kk==I:continue
                    m=list(l);m[D(I,I)]-=1;m[D(J,Kk)]-=1;m[D(J,I)]+=1;m[D(I,Kk)]+=1
                    if J==Kk and l[D(J,J)]==0:continue
                    c=H.get(tuple(m))
                    if c:tt+=c*val(m,D(J,I))*val(m,D(I,Kk))
            if tt:new[l]=-tt/((n+1)*(t+3+off+n))
        allh[deg]=new;H.update(new)
    o={}
    for m,c in H.items():
        for s,sg in P:
            l=list(m);cc=c*sg
            for i in I3:
                p=D(i,s[i]);cc=cc*val(l,p);l[p]-=1
            if cc:add(o,tuple(l),cc)
    o={m:c for m,c in o.items() if m[0]+m[4]+m[8]<=3}
    s=t+1
    def E(i,j,g,sh):
        r={}
        for m,c in g.items():
            for a in I3:
                p=D(a,j);v=val(m,p)
                if v:
                    l=list(m);l[p]-=1;l[D(a,i)]+=1;add(r,tuple(l),c*v)
            if i==j:add(r,m,c*sh)
        return r
    tot={}
    for sgm,sg in P:
        g=o
        for j in reversed(I3):g=E(sgm[j],j,g,(2-j)+s)
        for m,c in g.items():add(tot,m,c*sg)
    return {m:c for m,c in tot.items() if m[0]==m[4]==m[8]==0}
# order: a: l12 (0,1), l23 (1,2), l31 (2,0); b: l21 (1,0), l32 (2,1), l13 (0,2)
def vec(k,m):
    v=[0]*9
    v[1]=v[5]=v[6]=k;v[3]=v[7]=v[2]=m;return tuple(v)
Z=K.zero
base=[Z,a1,b3,b1,Z,a2,a3,b2,Z]

def exact(a,b,t,n):
    """D^dagger D on the sector with n+1 kets, from the matrix C of C_T one level higher and C D = D M"""
    N=n+2; x=a; y=[v+N-1 for v in b]
    p=(x[0]+y[2]+t,x[1]+y[0]+t,x[2]+y[1]+t); q=(x[2]+y[0],x[0]+y[1],x[1]+y[2])
    C=s7.CT(p,q); k,L=s7.sector(p,q); B=sorted(m for m in L if m[0]==m[4]==m[8]==0); ix={m[1]-a[0]:i for i,m in enumerate(B)}
    c=lambda i,j: C[ix[i]][ix[j]]
    M=[[Q(0)]*(n+1) for _ in range(n+1)]
    for j in range(n+1):
        prev=Q(0)
        for i in range(n+1): prev=M[i][j]=c(i,j)+c(i,j+1)-prev
    return M
if __name__=='__main__':
    t0=time.time(); r=run(base,{vec(1,0):K.one,vec(0,1):K.one}); E={}
    for j in range(-4,5): c=r[(0,j,-j,-j,0,j,j,-j,0)]; E[j]=c
    assert len(r)==9
    den=E[0].d; assert all(E[j].d==den or E[j].d==-den for j in E)
    num={j:E[j].n if E[j].d==den else -E[j].n for j in E}; g=ctx.gens()
    print('denominator',den.factor(),round(time.time()-t0,1),'s')
    for j in range(-4,5):
        n=num[j]
        for i in range(abs(j)):
            for v in (g[3:6] if j>0 else g[0:3]): n,rem=divmod(n,v-i); assert rem==0
        print('j =',j,'terms',len(n),'negative',sum(int(c)<0 for c in n.coeffs()),'value at 0',int(n(*[0]*7)),flush=True)
    random.seed(3)
    for _ in range(12):
        a=[random.randint(0,4) for _ in I3]; a[random.randrange(3)]=0; b=[random.randint(0,4) for _ in I3]; b[random.randrange(3)]=0
        T=random.randint(0,4); n=random.randint(1,4); M=exact(a,b,T,n)
        for i in range(n+1):
            for k in range(n+1):
                v=[x+k for x in a]+[x+n-k for x in b]+[T]
                assert M[i][k]==(Q(int(num[i-k](*v)),int(den(*v))) if abs(i-k)<=4 else 0)
    print('agrees with seventh_casimir.py in 12 sectors')
    ent=lambda i,k: num[i-k].compose(*[g[x]+k for x in I3],*[g[3+x]+(2-k) for x in I3],g[6],ctx=ctx)
    M=[[ent(i,k) for k in I3] for i in I3]
    for I in itertools.combinations(I3,2):
        for J in itertools.combinations(I3,2):
            m=M[I[0]][J[0]]*M[I[1]][J[1]]-M[I[0]][J[1]]*M[I[1]][J[0]]
            print('minor',I,J,'terms',len(m),'negative',sum(int(c)<0 for c in m.coeffs()),'value at 0',int(m(*[0]*7)),flush=True)
