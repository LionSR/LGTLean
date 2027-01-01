# Locating the thermal crossover at the large abelian transition

For a fixed nontrivial spatial twist, the magnetic couplings where its
trace ratio reaches $1/4$ and $3/4$ satisfy

$$
 \frac{\log 3}{2}\ \le\ L^3(b_{3/4}-b_{1/4})\
 \le\ 4\log(32q^3).
$$

Both couplings lie within $72(2c+\log q+1)/L$ of the bulk critical coupling
$c$. The two scales describe different quantities. The first is the width
of a thermal crossover and the second bounds its displacement from $c$.
In particular, the width does not bound that displacement.

## Model and question

Take a finite abelian group $G$ of order $q$ and an even periodic square
of side $L$. Use the projector Hamiltonian on the links

$$
 H=a\sum_e(1-P_e)+b\sum_p(1-Q_p).
$$

Here $P_e$ averages over the value of the link and $Q_p$ tests whether the
plaquette holonomy is the identity. Physical states are invariant under all
vertex gauge transformations. All results are at fixed lattice spacing.

J. B. Kogut and D. K. Sinclair,
[More on Potts lattice gauge theories](https://doi.org/10.1103/PhysRevD.23.2967),
*Phys. Rev. D* **23**, 2967 (15 June 1981), published version, treat the
cyclic Potts gauge model. See §II, (2.2), (2.8) and (2.11) for the link
algebra and the Hamiltonian and spin descriptions. In $2+1$ dimensions
they compare series on the two sides, §III, p. 2969, (3.5a,b), estimating
a change to first order near $N^*=2.6$–$2.8$. We keep the library's
normalization. The question of $q^2+1$ physical levels at criticality
comes from [§4.3 of the repository plan](../conjectures/large_group_quantum_transition.md).
It goes beyond that series calculation.

The library already locates the bulk corner at the end of abelian
topological order (`AbelianPotts.exists_corner_eq_end`). It gives the
[exclusion of mixed configurations and comparison of all nonidentity twists](finite_group_critical_window.md).
Here we add the location and width of the finite-volume crossing, physical
heat sums there, and a comparison of both phase derivatives across sizes.
No priority claim or explicit numerical threshold for $q$ is intended.
Names below have prefix `LGT`.

## 1. Precise statement

By `AbelianPotts.exists_critical_crossover`, for every sufficiently large
$q$ there is a ratio $\lambda>0$, $|2\lambda-1|\le4/\sqrt q$, with
topological order for $a<\lambda b$ and its absence for $a>\lambda b$,
for positive coefficients. For each $k=1,2,3$ set

$$
 a=4k\log q,\qquad c=a/\lambda,\qquad
 w=72(2c+\log q+1)/L,\qquad \varepsilon=e^{-L/64}.
$$

Work at inverse temperature $L$ in these units. Scaling both couplings
by $k$ at fixed $L$ scales the inverse temperature by $k$ in the original
units. The following holds for all sufficiently large even $L$.

Let $T_h$ be the trace of the exponential of $L$ times the dual Potts
matrix with spatial twist $\gamma\in\widehat G^2$, preceded by a uniform
spin shift $s\in\widehat G$. Write $h=(\gamma,s)$, $U=T_1$ and
$R_h(b)=T_h/U$ (`SpaceTime.twistRatio`). The scalar removed from the
physical Hamiltonian is $(2a+b)L^2$.

* For every $h\ne1$, $R_h$ increases strictly for $b>0$. At $c-w$ it
  is at most $\varepsilon$ and at $c+w$ at least $1-\varepsilon$.
  Throughout the window any two nonidentity ratios differ by at most
  $\varepsilon$. Thus every height $\varepsilon<x<1-\varepsilon$
  gives a unique positive crossing in the window
  (`AbelianPotts.Crossover.quantile`).
* For $b\le d$ in the window, $h\ne1$ and any $h'$,
  writing $x_+=\max(x,0)$, we have

$$
 (R_h(b)-\varepsilon)_+(1-R_{h'}(d)-\varepsilon)_+
 \ \le\ (4q^3)^2 e^{-(d-b)L^3/2}.
$$

* For a purely spatial twist, $\gamma\ne1$ and $s=1$, take
  $\varepsilon+\theta\le x<y\le1-\varepsilon-\theta$ with $\theta>0$.
  Then `AbelianPotts.Crossover.width` gives

$$
 \frac{\log y-\log x}{2}\ \le\ (b_y-b_x)L^3\
 \le\ 4\log(4q^3/\theta).
$$

* For any $h\ne1$ take $x=1/(q+1)$ once $\varepsilon<x$. At its
  crossing, one positive factor $z$ works in **every physical flux
  sector** $\eta\in\widehat G^2$. For the complete sector spectrum
  $E_{\eta,i}$, counting multiplicities, `AbelianPotts.Crossover.balanced`
  gives

$$
 \left|z\sum_i e^{-LE_{\eta,i}}-(1+\mathbf1_{\eta=1})\right|
 \le (q+1)\varepsilon,\qquad
 z=\frac{(q+1)e^{L(2a+b_x)L^2}}{U}.
$$

Indeed the sector projection averages $T_{(\gamma,s)}$ over the $q$
time shifts. In zero flux one term is $U$ and the remaining $q-1$
terms are within $\varepsilon U$ of $U/(q+1)$. In each other sector
all $q$ terms satisfy the latter bound. This uses the actual eigenbases
from `AbelianPotts.exists_fluxSpectrum`.


## 2. Why the exponents differ

The dual random-cluster law at mesh $r$ on the $L\times L\times Lr$
torus has spatial odds $a/r$ and time odds $qr/b$. The ratio in the
limit is the probability that the open edges admit a spin assignment
with twist $h$. This event is decreasing. Increasing $b$ therefore
increases its probability. The resulting ratio is real analytic by
the matrix exponential and positivity of $U$. Different values at the
ends of the window exclude a constant interval by analytic continuation
(`SpaceTime.twistRatio_strictMono`).

The bridge to the gauge histories is `HistoryCells.eventually_control`.
With the large-order hypothesis `IsLargeOrderFor` at fixed $k$, the
side threshold works simultaneously for $a<b\le B$ with fixed $B$.
After fixing the side and $b$, take $r$ sufficiently large. A nonnegative
observable under the cluster law costs at most $4q^3$ times its mean
under the history law. Its magnetic tilt is $v_r(b)=r\log(1+b/r)$,
which tends to $b$. The order of these limits matters.

Use the contour cutoff $K=\lfloor L/32\rfloor$. On the event of a
nonidentity compatible twist there must be a long chain of bad cells.
On the incompatible event there must be a long open cluster. A sea of
the opposite type excludes the respective chain. The contour estimate
bounds the failures of a sea, giving `HistoryCells.MeshControl.compatible_le`
and `incompatible_le`. Thus the relevant history tails are respectively
flat plaquette fraction $\ge3/4$ and $\le1/4$. The error, including the
comparison factor, is at most $\varepsilon$ for large $L$.

**Location.** For the history sum $Z_r$ and bulk ground energy per
plaquette $e$, `HistoryCells.IsBulkEnergy.sum_le` gives, for fixed
$u,v\in[0,B]$ and sufficiently fine mesh,

$$
 \log\frac{Z_r(v)}{Z_r(u)}
 \le [(v-u)-(e(v)-e(u))] L^3+4(B+\log q)L^2+2.
$$

This follows from the torus tiling bound $|E_L(u)-L^2 e(u)|\le 2BL$
and the finite-dimensional trace estimate. Put $B=2c$ and
$d=32(B+\log q+1)/L$. Apply the left slope bound $3/4$ to
$[c-2d,c-d]$, and the right slope bound $1/4$ to $[c+d,c+2d]$.
Tilting the indicated tails at $v_r(c\mp9d/4)$ pays the surface error
and leaves each probability at most $e^{-L^2}$
(`IsBulkEnergy.high_le`, `low_le`). This yields the two endpoint
inequalities since $9d/4=w$.

**Width.** Tilt the two tails directly between $v_r(b)$ and $v_r(d)$.
With $D=(v_r(d)-v_r(b))L^3$, their bounds include respectively

$$
 e^{-3D/4}\frac{Z_r(v_r(d))}{Z_r(v_r(b))},\qquad
 e^{D/4}\frac{Z_r(v_r(b))}{Z_r(v_r(d))}.
$$

Multiplying cancels both partition functions exactly. Passing to the
limit gives the product inequality (`HistoryCells.twistRatio_product_le`).
At the quantiles its left side is at least $\theta^2$. For the reverse
inequality the Peierls–Bogoliubov bound on each untwisted-in-time
log trace costs at most $|d-b|L^3$ because the one-site averaging
operator has norm at most one. Taking the difference costs twice that
(`SpaceTime.log_twistRatio_sub_le`).


## 3. A common local law for each phase

Fix a large even reference length $L$. Work simultaneously on all even
tori of side $L\le M\le 2L$ with $a<b\le2c$, including $b=c$. At each
$M,b$ take $r$ sufficiently large. Put

$$
 K=\lfloor L/64\rfloor,\quad R=\lfloor L/32\rfloor,\quad
 m=4(K+1),\quad n=m+4.
$$

Under the untwisted cluster law let $P$ denote compatibility with any
chosen $h\ne1$, and $A$ its complement. Use a single box of edges with
at least one endpoint at distance less than $R+n$ from the slab origin
at $x$, measuring one time step as $1/r$. Let $F(f),W(f)$ be its free
and wired means, the latter identifying exterior endpoints.
For an increasing $0\le f\le1$ supported in `cellBox r x ℓ`,
$\ell+3<R$, `SpaceTime.PhaseBounds` gives

$$
 |\mathbb E[f\mathbf1_P]-F(f)\Pr(P)|\le\varepsilon,\qquad
 |\mathbb E[f\mathbf1_A]-W(f)\Pr(A)|\le\varepsilon.
$$

These bounds retain the phase masses. Division gives a conditional
estimate with error $\varepsilon/\Pr(P)$ or $\varepsilon/\Pr(A)$
when the denominator is positive.

Here is the argument of `SpaceTime.phaseBounds_of_mixed`. The exceptional
event consists of an open connection reaching distance $n$ and a chain of
bad cells reaching distance $m$, possibly from different origins.
`HistoryCells.eventually_mixedBound_le_range` permits every cutoff
$M/128\le K\le M/32$ with integer division. Its cost is at most
$e^{-M/64}\le\varepsilon$.

1. Compatibility implies a long bad chain. Thus on $P$ off the exception
   every open component has diameter less than $n$. After *arbitrary*
   changes in the box, any new component meeting it has diameter at most
   $2n+2(R+n+1)<M/2$. Follow paths to their first and last meeting with
   the box. All components still lift, hence admit the twist
   (`SpaceTime.slitSpins_after_resampling`). The exterior event that
   **all** resamplings admit the twist therefore lies inside $P$ and
   misses at most the exception. Conditioning on the exterior brackets
   local means by the free and wired box means. This gives the free
   lower bound for $P$ and wired upper bound for $A$.
2. Explore open clusters touching the exterior. Unless one reaches the
   support, the remaining free component law gives the reverse free
   bound. Compatibility is decreasing, so conditioning on it can only
   reduce an increasing mean there. Reaching the support on $P$ requires
   the exception (`SpaceTime.restrictedMean_twist_le_free`).
3. Incompatibility requires a long open cluster. Off the exception no
   bad chain reaches inward far enough. Reveal bad chains from outside.
   The remaining domain has the wired comparison, and $A$ is increasing.
   Retaining the probability of successful exploration gives the reverse
   wired bound (`SpaceTime.wired_le_restrictedMean_twist`).

## 4. Passing the derivative to continuous time

Vary $a$ to $ae^t$. Each open spatial bond contributes one unit to the
logarithmic derivative of its configuration weight. Let $X_x$ count the
outgoing open spatial bonds in one cell, across all $r$ slices. The sum
of their odds is at most $s=6a$, uniformly in $r$. Erasing one specified
bond, or two distinct ones, costs at most their respective odds or the
product of the two, also with a boundary identification. Summing yields
$\mathbb E X_x^2\le s(1+s)$ (`RandomCluster.mean_openCount_sq_le`).
Apply the local comparison to $\min(X_x/T,1)$, then bound each one-sided
tail by the second moment divided by $T$. With $T=e^{L/128}$ the error
per cell is at most

$$
 T\varepsilon+s(1+s)/T=(1+6a(1+6a))e^{-L/128}=:\xi_L.
$$

Sum over the $M^3$ cells (`SpaceTime.PhaseBounds.rates`). Lifting each
box to the same integer coordinates preserves the observed column and
the boundary subgroup, so there is one free and one wired coefficient per
cell, independent of $M$ and the twist (`SpaceTime.exists_box_rates`).

For $D(t)$ choose either $T_h(ae^t,b)$ or $U(ae^t,b)-T_h(ae^t,b)$.
For each choice there is a number $F_*\in[0,6a]$ depending on $L,a,b$
and the choice, valid for **every** $M,h$ above. The continuous-time
conclusion of `AbelianPotts.CriticalMeans.trace` is

$$
 |D'(0)-M^3 F_*D(0)|\le M^3\xi_L\,U(a,b).
$$

To see why differentiation is legitimate, multiply each restricted
cluster sum by $(b/(qr))^{M^3r}$, independent of $t$. It converges
pointwise by the spin trace formula. At finite mesh it is a nonnegative
sum of exponentials in $t$, whose tangent at zero is a supporting line.
Both one-sided secants therefore squeeze its slope to the derivative of
the analytic limit (`SpaceTime.tendsto_deriv_meshPhase`). Extract one
convergent subsequence of bounded box coefficients. It works for all
sizes and twists since the finite-mesh coefficients already agree
(`SpaceTime.exists_trace_coefficient`).

## 5. What is still missing

The crossing can depend on the temperature and on the chosen twist.
The common derivative estimate is additive on the scale of $U$. It
does not by itself control the logarithm of an exponentially rare phase.
In particular no sign or leading term of the finite-size displacement
is established. To use `AbelianPotts.exists_critical_levels_of_two_traces`
one still needs the two absolute trace estimates at the **same**
bulk coupling for $k=1,2,3$, with a common reference energy. Choosing
a new normalization at each crossing does not provide those estimates.
The [critical spectrum proof](critical_spectrum.md) now gives both
estimates, the unconditional $q^2+1$ count and the gap on even tori.


## 6. Reproduction

The focused `lake build` of all changed modules passed with Lean
`v4.37.0-rc2` (19,488 jobs). The entry point is
`lake build LGTLean.Examples.LargeAbelianCrossover`. The following
audit, run with `lake env lean` on a temporary file, returned only
`propext`, `Classical.choice` and `Quot.sound` for all 16 declarations.

```lean
import LGTLean.Examples.LargeAbelianCrossover

#print axioms LGT.AbelianPotts.exists_critical_crossover
#print axioms LGT.AbelianPotts.Crossover.quantile
#print axioms LGT.AbelianPotts.Crossover.width
#print axioms LGT.AbelianPotts.Crossover.balanced
#print axioms LGT.HistoryCells.IsBulkEnergy.sum_le
#print axioms LGT.HistoryCells.twistRatio_product_le
#print axioms LGT.SpaceTime.log_twistRatio_sub_le
#print axioms LGT.SpaceTime.restrictedMean_twist_le_free
#print axioms LGT.SpaceTime.wired_le_restrictedMean_twist
#print axioms LGT.SpaceTime.phaseBounds_of_mixed
#print axioms LGT.RandomCluster.mean_openCount_sq_le
#print axioms LGT.SpaceTime.PhaseBounds.rates
#print axioms LGT.SpaceTime.exists_box_rates
#print axioms LGT.SpaceTime.tendsto_deriv_meshPhase
#print axioms LGT.SpaceTime.exists_trace_coefficient
#print axioms LGT.AbelianPotts.CriticalMeans.trace
```

These exact checks exercise the box geometry, the quartile constants
and the ideal sector arithmetic. The small group and side here test
identities only. No claim is made that they meet a large-size threshold.

```python
from fractions import Fraction as F
L = 256
K, R = L//64, L//32
n = 4*(K+1)+4
assert 2*(2*n+2*(R+n+1)) == 228 < L
assert all(M//128 <= K <= M//32 for M in range(L, 2*L+1, 2))
x, y, error = F(1,4), F(3,4), F(1,8)
assert (x-error)*(1-y-error) == F(1,64) and y/x == 3
q = 3
U, D = q+1, 1
traces = [F(U+(q-1)*D,q)] + [F(q*D,q)]*(q*q-1)
assert traces == [2]+[1]*8 and sum(traces) == 10
```
