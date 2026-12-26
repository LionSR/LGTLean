"""Family A of arXiv:2606.05719: number of orbits of the dihedral group of the ring on the link signs with
total charge zero, sum_n (-1)^n x_{n-1} x_n = 0, and the sum of the mass sum_n x_{n-1} x_n over the orbits.
Exact enumeration. These are the dimension of the invariant vectors and the trace of the mass term on them."""
def run(N):
    seen=bytearray(1<<N);orb=0;tr=0;full=(1<<N)-1
    for s in range(1<<N):
        if seen[s]:continue
        O=set();r=int(bin(s)[2:].zfill(N)[::-1],2)
        for t in (s,r):
            for k in range(N):
                O.add(((t<<k)|(t>>(N-k)))&full)
        for o in O:seen[o]=1
        x=[1-2*(s>>n&1) for n in range(N)]
        b=[x[n-1]*x[n] for n in range(N)]
        if sum((-1)**n*b[n] for n in range(N))==0: orb+=1;tr+=sum(b)
    return orb,tr
for N in range(4, 19, 2):print(N,run(N),flush=True)
