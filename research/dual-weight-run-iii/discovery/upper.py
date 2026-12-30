from areas import *
import sympy as sp
V=sp.symbols('v');n=V+2;D=n*n-1
cnt=Counter()
for x in [0,1,3,6,7,22,23,24,25,30,61,105,107,111]:
    A,l,k,M2,amps=raw(x,n)
    M=sum(z*z*D**(len(l)-sum(t)) for t,z in amps.items())
    u=(2**(A//6))*n**(2*(A//3))*D**len(l)
    print(x,A,len(l),sp.factor(M),min(sp.Poly(u-M,V).all_coeffs()))
