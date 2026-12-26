"""Variance of the cost and of its derivatives for the GI circuit of arXiv:2507.19203, simulated in the Gauss sector.
Basis: configurations of the links in the X basis; the matter is fixed by the Gauss law. Angles uniform in [0, 2pi]."""
import numpy as np, sys
def lattice(kind,P):
    if kind=='ladder':
        V=2*P+2; B=[]
        for x in range(P+1):
            B.append((2*x,2*x+1))
            if x<P: B+= [(2*x,2*x+2),(2*x+1,2*x+3)]
        ix={b:i for i,b in enumerate(B)}
        pl=[[ix[(2*x,2*x+1)],ix[(2*x,2*x+2)],ix[(2*x+1,2*x+3)],ix[(2*x+2,2*x+3)]] for x in range(P)]
    else:
        V=P; B=[(i,i+1) for i in range(V-1)]; pl=[]
    col=[(s//2+s%2)%2 if kind=='ladder' else s%2 for s in range(V)]
    return V,B,pl,col
class M:
    def __init__(s,kind,P):
        V,B,pl,col=lattice(kind,P); E=len(B); D=1<<E; s.D=D; b=np.arange(D)
        bit=lambda l:(b>>l)&1
        xl=[1-2*bit(l) for l in range(E)]
        z=[]
        for v in range(V):
            t=np.full(D,1-2*col[v])          # staggered zero-charge sector
            for l,(a,c) in enumerate(B):
                if v in(a,c): t=t*xl[l]
            z.append(t)
        # operators as (flipmask, phase): (O psi)[i]=ph[i]*psi[i^mask]
        ops=[];s.H=[];s.names=[]
        J=m=mu=1.
        def hop(l,kindp):
            a,c=B[l]; ph=np.ones(D,complex)
            for k in range(a+1,c): ph*=z[k]
            y=c if kindp[1]=='Y' else a
            for q,w in((a,kindp[0]),(c,kindp[1])):
                if w=='Y': ph=ph*(-1j*z[q])*1  # <n|Y|1-n> = -i z(n)
            return (1<<l,ph)
        for l,(a,c) in enumerate(B):
            for w in('XY','YX'): ops.append(hop(l,w));s.names.append('hop')
            odd=(c-a)%2
            for w,sg in ((('XY',1),('YX',-1)) if odd else (('XX',1),('YY',1))): s.H.append((.5*J*sg,hop(l,w)))
        for p in pl:
            o=(sum(1<<l for l in p),np.ones(D,complex)); ops.append(o);s.names.append('plaq');s.H.append((-1.,o))
        for v in range(V):
            o=(0,z[v].astype(complex)); ops.append(o);s.names.append('Z');s.H.append((.5*m*(1-2*col[v]),o))
        for l in range(E):
            o=(0,xl[l].astype(complex)); ops.append(o);s.names.append('X');s.H.append((-mu,o))
        s.ops=ops;s.b=b
    def ap(s,o,psi): return o[1]*(psi[:,s.b^o[0]] if o[0] else psi)
    def rot(s,o,psi,t): return np.cos(t/2)[:,None]*psi-1j*np.sin(t/2)[:,None]*s.ap(o,psi)
    def cost(s,psi):
        h=sum(c*s.ap(o,psi) for c,o in s.H); return np.einsum('ij,ij->i',psi.conj(),h).real
    def init(s,n): p=np.zeros((n,s.D),complex); p[:,0]=1; return p
    def trO2(s):
        # exact tr H0^2/D and tr (i/2[P,H])^2/D for all P via strings merged by (mask) 
        def norm(T):
            d={}
            for c,(f,ph) in T: d[f]=d.get(f,0)+c*ph
            tot=sum(np.vdot(v,v).real for v in d.values())/s.D; t0=(d[0].sum()/s.D if 0 in d else 0); return tot-abs(t0)**2
        def mul(o,q): return (o[0]^q[0],o[1]*q[1][s.b^o[0]])
        c0=norm(s.H); g=[]
        for p in s.ops: g.append(norm([(.5j*c,mul(p,o)) for c,o in s.H]+[(-.5j*c,mul(o,p)) for c,o in s.H]))
        return c0,g
if __name__=='__main__':
    kind=sys.argv[1];Ps=eval(sys.argv[2]);Ls=eval(sys.argv[3]);ns=int(sys.argv[4]);rng=np.random.default_rng(1)
    for P in Ps:
        m=M(kind,P);c0,g=m.trO2();K=len(m.ops)
        first={k:max(i for i,x in enumerate(m.names) if x==k) for k in set(m.names)}
        print(f'{kind} {P} D={m.D} Haar: Var C={c0/(m.D+1):.3e} dC:',{k:f'{g[i]/(m.D+1):.2e}' for k,i in first.items()},flush=True)
        for L in Ls:
            C=[];G={k:[] for k in first};bs=min(50,ns);
            for _ in range(ns//bs):
                psi=m.init(bs);th=rng.uniform(0,2*np.pi,(L,K,bs))
                for l in range(L-1):
                    for k in range(K): psi=m.rot(m.ops[k],psi,th[l,k])
                def last(psi,sh=None,d=0):
                    for k in range(K): psi=m.rot(m.ops[k],psi,th[L-1,k]+(d if k==sh else 0))
                    return m.cost(psi)
                C+=list(last(psi))
                for k,i in first.items(): G[k]+=list((last(psi,i,np.pi/2)-last(psi,i,-np.pi/2))/2)
            print(f'   L={L:3d} Var C={np.var(C):.3e} dC:',{k:f'{np.var(v):.2e}' for k,v in G.items()},flush=True)
