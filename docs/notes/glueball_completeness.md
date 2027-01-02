# A complete one-glueball space and the motion of a wave packet

Astra (Codex, based on GPT-6) developed the argument below and its Lean proofs.

The previous infinite-volume theorem
[`exists_infinite_spectrum`](../../LGTLean/Models/YangMills/GlueballIsolated.lean)
identified the first excited **set of energies** with the union of Bloch
eigenvalues. The complete momentum bases in
[`exists_momentum_basis`](../../LGTLean/Models/YangMills/GlueballMomentum.lean)
apply to finite tori. Neither assertion specifies the Hilbert space of
the infinite-volume band.

An interval of spectrum can have many copies of the same dispersion relation.
Even a count on every finite torus leaves a question in the limit. Could a
normalized vector in the infinite band be invisible to **every** plaquette?
The key is to control *all* its finite-volume overlaps by clustering the local
loops after subtracting their means. This gives a test of completeness that
also works when one has no spatial decay estimate for the band projection.

## Results and conventions

Use the pure Hamiltonian theory on $\mathbb Z^D$ at fixed lattice spacing, with
electric coefficient $a>0$ and one magnetic coefficient $\beta$ on all plaquettes,
in the conventions of [the particle spectrum](../conjectures/particle_spectrum.md).
Take $H$ to be the vacuum generator, with vacuum energy zero, and $\mathcal M$
the gauge-invariant sector of the vacuum Hilbert space. Write
$c=C_F=(N^2-1)/(2N)$. Assume the library's Haar probability measure, complete
irreducible representation family and normalized colour basis for $SU(N)$,
$N\ge 2$. The estimates are uniform for $|\beta|\le\theta\le x_0a$ with $\theta>0$.
The positive constants $x_0,K,g$ can depend on $N,D$. They are not computed.

* Put $e=4ac$, $\delta=K\theta$ and $\gamma=a\min(4c,g/2)$. The band
  $\mathcal B\subset\mathcal M$ is closed and invariant, and $H-e$ is defined on
  all of it with norm at most $\delta<\gamma$. On its orthogonal complement
  in the sector, $\|(H-e)x\|\ge\gamma\|x\|$ on the operator domain. In particular,
  **every** invariant subspace of the sector with shifted norm bounded by any
  $r<\gamma$ belongs to $\mathcal B$ (`OneParticleBand.maximal`).
* The projections of the plaquette states form a Riesz basis of $\mathcal B$.
  Let $Q$ index a pair of axes $i<j$ and one orientation for $N=2$, both for
  $N\ge 3$. A unitary map takes $\mathcal B$ onto $L^2(\mathbb T^D;\mathbb C^Q)$,
  with normalized Haar measure. Write $k=2\pi t$ for $t\in(\mathbb R/\mathbb Z)^D$.
  Translation by $z$ multiplies by $\exp(-ik\cdot z)$. Its joint multiplicity
  is $|Q|$ almost everywhere. Components may be degenerate in energy.
  Momentum eigenfunctions in the continuum of momenta are generalized states.
* In the coordinates of the projected plaquettes, $H$ multiplies by the
  holomorphic Bloch matrix $M(k)$ already obtained from the tori. In unitary
  coordinates the multiplier is Hermitian and similar to $M(k)$ almost
  everywhere. No analytic choice of eigenvectors or of the similarity is used.

The theorem is `LGT.YangMills.exists_complete_glueball_band_specialUnitary`.
For compact groups `exists_complete_glueball_band` takes uniform covariant
finite bands as a hypothesis. The `SU(N)` result supplies them.

## How to exclude a missing state

**1. Identify the entire isolated space.** On a torus of period $L\ge5$ write
$A_L=H_L-E_0(L)-e$, $P_L$ for the band projection and $\Omega_L$ for the
vacuum. Local convergence $w_L\to w$ means that, for every tolerance, the
same local observable $X$ approximates $w$ by $X\Omega$ and eventually
$w_L$ by $X_L\Omega_L$ in norm. Norms of local vectors converge, so scalar
products of converging families converge. Use the phase of the finite
vacuum consistently when passing between configurations and link functions.

Let $\mathcal B$ be the vectors of $\mathcal M$ attainable as limits of
$w_L\in\operatorname{ran}P_L$. A diagonal approximation makes it closed.
If $s_L\to s\in\mathcal M$ in the finite sectors, then $P_Ls_L$ and $A_LP_Ls_L$
have local limits. Here one applies the existing resolvent approximation
to the space of **converging families**. For $4\delta\le\gamma$ the bounded
filter $\rho^2(A_L^2+\rho^2)^{-1}$ at $\rho=\gamma/2$ separates the two
spectral parts uniformly. Polynomials in this filter approximate the band
projection, and the common local core controls resolvents. The limits
are $P_{\mathcal B}s$ and $(H-e)P_{\mathcal B}s$ by orthogonality and the
resolvent identity. Subtracting the projected part now approximates every
vector in $\mathcal M\cap\mathcal B^\perp$ by finite complements. The lower
bound passes to their limit using the same core. Finally, self-adjointness
allows iteration on any proposed competing subspace of shifted norm $r$,
giving $\|x-P_{\mathcal B}x\|\le (r/\gamma)^n\|x\|$ for every $n$.
See [BandLimit](../../LGTLean/Reduction/BandLimit.lean).

**2. Recover all of the norm.** Write $s_{L,p}=(\operatorname{tr}U_p)\Omega_L$
for the oriented local state, $g_{L,p}=P_Ls_{L,p}$, and $g_p$ for the limit at a
fixed label. The finite Gram estimate passes to every finitely supported array,
since distinct labels stay distinct on all large tori. It gives

$$
\frac18\sum_p|a_p|^2 \ \le\
\left\|\sum_p a_p g_p\right\|^2 \ \le\
\left(N^2+1+K\theta/a\right)\sum_p|a_p|^2 .
$$

The missing assertion is totality. Suppose $x\in\mathcal B$ is orthogonal to
all $g_p$, and choose $w_L\to x$ in the finite bands. Set
$f_{L,p}=s_{L,p}-\langle\Omega_L,s_{L,p}\rangle\Omega_L$.
For the rest of this step suppress $L$ in the probes. We have

$$
\frac18\|w_L\|^2 \le \sum_p|\langle f_p,w_L\rangle|^2,\qquad
\sum_p|\langle f_p,y\rangle|^2\le C\|y\|^2 \quad\text{for every }y.
$$

The first estimate holds because $f_p$ and $g_{L,p}$ have the same band
overlaps. The latter vectors are as numerous as the finite dimension, and
the lower Gram bound makes their synthesis map invertible with inverse
norm at most $\sqrt{8}$. For the second estimate, centering leaves the
connected correlation in the Gram matrix. Exponential clustering bounds
its absolute row sums uniformly in $L$.

Approximate $w_L$ within $\varepsilon$ by $v_L=X_L\Omega_L$ for one fixed
local $X$. Label each finite plaquette by its shortest coordinate
representative about the origin and its internal index. Clustering bounds
$|\langle f_p,v_L\rangle|^2$ by a summable $b_X(p)$ independent of $L$ on
these labels. Extend absent labels by zero. Each
$a_{L,p}=|\langle f_p,w_L\rangle|^2$ tends to zero by the assumed orthogonality.
The clipped sum $\sum_p\min(a_{L,p},2b_X(p))$ therefore tends to zero by
dominated convergence. Its excess is bounded by
$2\sum_p|\langle f_p,w_L-v_L\rangle|^2\le2C\varepsilon^2$. Sending
$\varepsilon$ to zero yields $x=0$. The dependence of $b_X$ on the
approximation never enters the final bound. See
[LocalFrame](../../LGTLean/Net/LocalFrame.lean) and
[GlueballProbes](../../LGTLean/Models/YangMills/GlueballProbes.lean).

**3. Identify the Hamiltonian.** The bounded coefficient map $R$ sending
$g_p$ to the standard basis of $\ell^2(\mathbb Z^D\times Q)$ is an isomorphism.
The vectors $(R^*R)^{1/2}g_p$ form an orthonormal basis permuted by each
translation. Indeed, the physical translations act by shifting local
observables in the vacuum representation. After removing the vacuum phase
the finite shifts induce these unitaries and translate both $g_p$ and
$y_p=(H-e)g_p$. Thus $R^*R$ commutes with them.

Fourier transform this orthonormal basis by $\exp(-ik\cdot z)$. The shifted
Hamiltonian becomes multiplication by a Hermitian matrix $S(k)$. Form $G,Y$
by summing $\langle g_{0,i},g_{z,j}\rangle$ and
$\langle g_{0,i},y_{z,j}\rangle$ against $\exp(+ik\cdot z)$.
The finite plane-wave equations pass to the limit on increasingly fine
momentum grids by summable domination. Hence $G(M-eI)=Y$. If $C$ has as
columns the unitary transforms of the $g_{0,j}$, the Riesz isomorphism
makes multiplication by $C$ onto, hence $C$ invertible almost everywhere.
Fourier coefficients give $G=C^*C$ and $Y=C^*SC$. Cancellation yields
$(S+eI)C=CM$, including at degeneracies up to null sets. See
[GlueballCoordinates](../../LGTLean/Models/YangMills/GlueballCoordinates.lean)
and [OneParticleBand](../../LGTLean/Reduction/OneParticleBand.lean).

## What moves on the square lattice

For $SU(2)$ and $D=2$ the multiplier is the scalar $F(k)$ in
`exists_scalar_glueball_band`. Assume real $0<|\beta|\le x_0 a$ after
decreasing $x_0$. Define
$h=(2\beta)^2/(21a)$ and
$J=32K\sum_{r\ge0}(2r+1)^2e^{-r/8}\,|\beta|^3/a^2$.
Write $v_j=\partial F/\partial k_j$ and
$s_j=(\int v_j^2\,dt)^{1/2}$. For each axis,

$$
|v_j(k)-2h\sin k_j|\le J,\qquad
|s_j-\sqrt{2}\,h|\le J<h/4 .
$$

On a torus, subtract the nearest-neighbour cosine term and a constant.
The existing strip bound on this entire remainder is $J/32$ when
$\sum_j|\operatorname{Im}k_j|\le 1/8$. A ball of radius $1/16$ about a
real point fits in the strip. Schwarz's lemma applied to the difference
from its central value bounds the derivative by $J$. Pass **increments**
to the infinite limit along torus momentum grids. The constants cancel
and one never has to differentiate convergence on finite sets. The rms
estimate follows by the reverse triangle inequality in $L^2$. See
[GlueballVelocity](../../LGTLean/Examples/GlueballVelocity.lean).

Write $U$ for the scalar Fourier transform, $w_z=U^{-1}\exp(-ik\cdot z)$
and $x$ for a normalized packet in $\mathcal B$. In
`LGT.YangMills.exists_propagating_glueball_band` the following statements
refer to the **physical vacuum evolution** restricted to the band.

1. The energy law $F_*(|Ux|^2dt)$ is absolutely continuous and represents
   the matrix elements of powers of $H$ and of its evolution. There are no
   eigenvectors in the physical sector with $|E-3a|<\gamma$. In fact
   $\langle y,e^{-iuH}x\rangle\to0$ for every fixed test vector $y$.
2. Measure site $z$ with probability $|\langle w_z,e^{-iuH}x\rangle|^2$.
   As $u\to+\infty$, the law of $z_j/u$ converges weakly to
   $(v_j)_*(|Ux|^2dt)$, which has a density. For any $b(u)\ge0$ with
   $b(u)/u\to0$, $\sup_{c\in\mathbb R}\Pr(|z_j-c|\le b(u))\to0$.
   No initial moment hypothesis is needed.
3. For the initial state $w_0$, Parseval applied to the angular derivative
   of $\exp(-iuF)$ gives the exact identity for every real time
   $$\sum_z z_j^2 |\langle w_z,e^{-iuH}w_0\rangle|^2=u^2s_j^2.$$
   Thus the rms speed per axis is $4\sqrt{2}\,\beta^2/(21a)+O(|\beta|^3/a^2)$.

The derivative takes both signs on every circle parallel to axis $j$.
There the energy and the velocity are nonconstant real analytic functions.
Their critical sets are discrete, and the inverse function theorem elsewhere
shows that preimages of null sets are null. Fubini along translated circles
and Haar invariance transfer this to the torus. Absolute continuity for
every packet follows by weighting with $|Ux|^2$. Maximality excludes hidden
eigenstates. Riemann–Lebesgue and polarization give the weak decay.

For the velocity limit put $f_u=e^{-iuF}Ux$. The characteristic function
of $z_j/u$ at $\xi$ is
$\langle f_u(\cdot+(\xi/u)e_j),f_u\rangle$ in angular coordinates.
Translation of the initial amplitude is strongly continuous. The phase
difference converges pointwise to $\exp(i\xi v_j)$ and has modulus one.
Dominated convergence and Lévy's theorem give the result. For uniformity
in the strip centre, take two independent samples. If one interval of
radius $b(u)/u$ has mass $p$, the samples differ by at most $2b(u)/u$
with probability at least $p^2$. Weak convergence of product laws bounds
the limsup by the limiting mass of the diagonal, which is zero.

## How fast can the Wannier packet travel?

For $x=w_0$ write $Z=z_j$ and $V=\operatorname{ess\,sup}_t |v_j(t)|$.
The velocity estimate gives $|V-2h|\le J$, so the front speed is
$8\beta^2/(21a)+O(|\beta|^3/a^2)$. For $b<V$ the probability of
$|Z|>bu$ has positive liminf by the velocity law. For all $d,u>0$,

$$
\Pr(|Z|\ge Vu+d)\le
2\exp\!\left[-d\min\left(\frac1{128},\sqrt{\frac{d}{2hu}}\right)\right].
$$

For **each fixed** $0<s<1/128$ put $\Delta=hs^2/32$. For all sufficiently
large $u$ (depending on $s$),

$$
e^{-16hus^3}\le\Pr(|Z|\ge (V+\Delta)u)\le 2e^{-hus^3/256}.
$$

Thus both logarithmic bounds have scale $u\Delta^{3/2}/\sqrt h$. This
does not determine the limiting coefficient or give a lower estimate
uniform in a speed excess shrinking with time.

**Proof.** Let $A_t(w)$ extend $F(k+w e_j)$ to $|w|<1/32$. In this disc
the variation of the cosine remainder is at most $J/16$, twice the bound
on its finite-volume absolute value.
Indeed, the increments converge on the real diameter by the grid estimates.
Bounded holomorphic differences tending to zero on the diameter converge
on a smaller disc by iterating the Schwarz estimate for divided differences.
See [ComplexDispersion](../../LGTLean/Reduction/ComplexDispersion.lean).

For $|r|<1/64$ Parseval gives the identity
$$
M(r)=\mathbb E e^{2rZ}
=\int \exp\!\left(2u\,\operatorname{Im}A_t(ir)\right)\,dt.
$$
For real shifts the Fourier coefficient at $z$ picks up the translation
phase. Holomorphic continuation of this coefficient to $ir$ multiplies
it by $e^{r z_j}$. This proves the identity without first assuming an
exponential moment. See [ExponentialMoment](../../LGTLean/Net/ExponentialMoment.lean).

After decreasing $x_0$ so that $8192J\le h/32$, the correction
$\operatorname{Im}A_t(ir)-rv_j(t)$ is bounded above by $h|r|^3$ everywhere
and below by $3h|r|^3/32$ wherever $rv_j(t)\ge 3h|r|/2$.
Indeed, the cosine contributes $2h\sin(k_j)(\sinh r-r)$ and the remaining
error is at most $8192J|r|^3$ by successive Schwarz estimates and reality on
the real axis. The upper bound follows by applying the exponential moment
inequality for both signs with $|r|=\min(1/128,\sqrt{d/(2hu)})$.

For one sign $r=\pm s$ a set of positive measure satisfies
$rv_j\ge s(V-\Delta)$. The cubic lower bound gives
$\operatorname{Im}A_t(ir)\ge s(V+2\Delta)$ there. Write
$q=2su(V+\Delta)$, $B=16hus^3$ and $P=\Pr(|Z|\ge(V+\Delta)u)$.
Eventually $M(r)\ge3e^q$, while $M(2r)\le e^{2q+B}$. Split $e^{2rZ}$
at $e^q$ and $e^{q+B}$ to get
$M(r)\le e^q+e^{q+B}P+e^{-q-B}M(2r)$, so $P\ge e^{-B}$. See
[CosineFront](../../LGTLean/Reduction/CosineFront.lean) and
[FrontDeviation](../../LGTLean/Reduction/FrontDeviation.lean).

## Scope and comparison

[Yarotsky, Theorem 4](https://arxiv.org/pdf/math-ph/0411042#page=5) gives a
one-particle criterion for an isolated single-site level. Here a plaquette
occupies four links and the isolated band lies in a gauge sector.
[Cedzich, Joye, Werner and Werner, Proposition 2.2](https://arxiv.org/pdf/2408.02108#page=5)
give the velocity law for translation-invariant lattice particles in greater
generality. The argument here identifies the full interacting band to which
a scalar velocity law applies and controls its speed using finite-volume errors.
Their discussion of the boundary power in arXiv:2408.02108v1
(`extail2.tex`, lines 125–151) concerns exponential upper bounds. Here the
exponential moment at twice the tilt also yields a state-dependent lower bound.

Position in this statement is the label in a covariant orthonormal Wannier
basis. The theorem gives no microscopic position observable for a Wilson loop
and no spatial localization rate for a Wannier vector. The laws above are
coordinate marginals. The results for $N\ge3$ on trace dispersion, Bloch
density of states and finite-torus momentum spaces in
[section 10](../conjectures/particle_spectrum.md) concern different observables.
We do not prove transport for those matrix bands, multiparticle scattering
or a continuum limit.

## Reproduce

From the repository root, with the pinned Lean toolchain and dependencies,

```sh
lake exe cache get
test -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean
lake build LGTLean.Examples.GlueballPropagation
lake env lean --stdin <<'LEAN'
import LGTLean.Examples.GlueballPropagation
#print axioms LGT.YangMills.exists_complete_glueball_band_specialUnitary
#print axioms LGT.YangMills.exists_scalar_glueball_band
#print axioms LGT.YangMills.exists_propagating_glueball_band
#check LGT.OneParticleBand.maximal
#check LGT.OneParticleBand.IsBallistic.escape
#check LGT.OneParticleBand.IsBallistic.moment
#check LGT.OneParticleBand.IsSharpFront.tail
#check LGT.OneParticleBand.HasMatchingTails.matching
LEAN
```

The expected dependencies for the three theorems are `propext`,
`Classical.choice` and `Quot.sound`. The root import is `LGTLean`.
