# The extra level at abelian coexistence

**Theorem.** Take a finite abelian group $G$ of sufficiently large order
$q$ in two spatial dimensions. On the periodic square of side $M$ let
$P_e$ average over link $e$ and $Q_p$ test whether the holonomy of
plaquette $p$ is the identity. Use the gauge-invariant space for

$$
 H(a,b)=a\sum_e(1-P_e)+b\sum_p(1-Q_p).
$$

There is a number $\lambda>0$, $|2\lambda-1|\le 4/\sqrt q$, such that
for every $a>0$ the limiting ground energy per plaquette $e_a(b)$ has
a corner at $b_c=a/\lambda$. There is topological order for $b>b_c$
and none for $0<b<b_c$. **At $b=b_c$**, put

$$
 E_*=M^2 e_a(b_c),\qquad g=\frac{a}{16384\log q}.
$$

For all sufficiently large **even** $M$, precisely $q^2+1$ physical
eigenvalues, counted with multiplicity, lie in
$[E_*-g e^{-M/4096}/4,E_*+g e^{-M/4096}/4]$.
Two have trivial winding flux and each other sector has one.
Every other physical eigenvalue is at least $E_*+g$. Thus the gap
above the band is at least $3g/4$. The coupling is independent of $M$.

See [`CriticalSpectrum.lean`](../../LGTLean/Examples/CriticalSpectrum.lean),
`LGT.AbelianPotts.exists_critical_spectrum` and `HasCriticalBand`.
The witnesses in `FluxSpectrum` span each flux sector and are orthogonal
with nonzero common norm. The sectors are physical by definition.
`sectorPart_mem` and `sum_sectorPart` decompose any gauge-invariant
wave function. Distinct sectors are orthogonal by `dot_eq_zero_of_ne`.
`AbelianPotts.FluxSpectrum.physical_basis` proves linear independence
and identifies the span of the combined family with the physical space.
Both facts are explicit in `HasCriticalBand`.
The two small levels in trivial flux allow a unique finite-volume ground
state. The theorem does not assert an exact degeneracy.

## Context

J. B. Kogut and D. K. Sinclair,
[More on Potts lattice gauge theories](https://doi.org/10.1103/PhysRevD.23.2967),
*Phys. Rev. D* **23**, 2967 (15 June 1981), published version,
§II (2.2), (2.8), (2.11), describe the cyclic projection model and
dual Potts formulation. The series comparison for $2+1$ dimensions
appears in §III, p. 2969, (3.5a,b). The spectral question here is
[the repository conjecture, §4.3](../conjectures/large_group_quantum_transition.md).
It is separate from the series estimate. No priority claim is made.

Earlier Lean results supply the corner, the two open phases, local
comparison of the phase derivatives, integration from the two ends
and a conditional three-temperature level count. The new step is
to prove **all** inputs to the [two-boundary argument](critical_phase_normalization.md)
at a single bulk energy. We give the argument below, with declaration
names relative to `LGT`. There is no effective threshold, odd-side
spectral assertion, nonabelian spectral count, or continuum claim.

## 1. Why the same energy works at three temperatures

Fix $b=b_c$. Put $u=8\log(q)/a$ and $c=ku$, $k=1,2,3$. In each run use
the electric path $(\alpha,\beta)=(ca e^t,cb)$ for
$l=\log(3/4)\le t\le r=\log(5/4)$. For large $q$ it lies in
$4\log q\le\alpha\le32\log q$ with $\alpha<\beta$.
The contour hypotheses follow from `HistoryCells.eventually_isLargeOrderFor`
with multiplier 8. The bounds of `AbelianPotts.exists_corner_eq_end`
give secant slopes at least $3/4$ below and at most $1/4$ above the
corner for **every** electric coefficient.

Use the dual Potts matrix with the scalar removed and sign reversed.
Let $U_N$ be its untwisted heat trace at inverse temperature $N$,
$D_N$ the trace with a nonidentity joint space-time twist, and
$A_N=U_N-D_N$. In the random-cluster representation $D_N,A_N$ are the
weights allowing and excluding that twist. Let $P_N=N^{-3}\log U_N$.

At $(a,x)$ the largest eigenvalue of this spin matrix equals
$(2a+x)N^2-E_N(a,x)$, where $E_N$ is the physical ground energy.
The ground vector has trivial flux and maps to the invariant spin space.
Conversely the untwisted spin maximum is attained on an invariant vector,
so it produces a physical eigenvalue. This is `AbelianPotts.isGreatest_spin_of_ground`.
The spin dimension $q^{N^2}$ costs at most $\log q/N$ in pressure.
With $x=b/e^t$ the tiling error $2x/N$ in energy density is multiplied
by $ce^t$. It follows that uniformly in $t$

$$
 |P_N(t)-p_c(t)|\le (2cb+\log q)/N,\qquad
 p_c(t)=ce^t\big(2a+b/e^t-e_a(b/e^t)\big).
$$

See `AbelianPotts.abs_cellPressure_sub_le`, `tendstoUniformly_cellPressure`
and `continuous_electricPressure`. In particular $p_c$ is continuous
and $p_c(0)=c(2a+b-e_a(b))$. No differentiation of this limit at the
corner is needed.

## 2. Ordinary periodic estimates with two different sides

Fix the smaller even side $M\ge256$, the ambient even side $N\ge M$
and the mesh $m$ per time slab. Use

$$
 J=\lfloor N/32\rfloor,\quad K=\lfloor M/64\rfloor,\quad
 n=4(K+1),\quad R=\lfloor M/32\rfloor+n+4,\quad
 v_M=(1+4q^3\cdot750)e^{-M/64}.
$$

At a fixed $x<0$ on the path, $\beta>\alpha(x)/\lambda$.
Put $d=|\beta-\alpha(x)/\lambda|/2$. The secant on
$[\beta-3d/2,\beta-d/2]$ costs at most $1/4$ per unit.
The tilt estimate `HistoryCells.IsBulkEnergy.low_le` makes a flat
fraction at most $1/4$ have probability at most $e^{-N^2}$ once $N$
is large and $m\log(1+\beta/m)$ is close enough to $\beta$.
For $x>0$ use the secant on $[\beta+d/4,\beta+5d/4]$ and `high_le`
for the opposite deviation. Together with the contour sea bound, failure
of the preferred sea at cutoff $J$, even after the comparison factor
$4q^3$, costs at most $e^{-N/64}$ for large $N$.

On that sea a chain of the complementary cells from a **specified**
cell, extending $n$ in one coordinate, forces a contour of size at least
$K+1$ near the start. The local contour sum is bounded by
$750(1/24000)^{K+1}$ before comparison. For a long open path at most
three starting cells suffice, including all mesh offsets. This gives
the following periodic estimates at every origin.

* For $x<0$ the probability of an open connection to distance $n+4$
  is at most $3v_M$.
* For $x>0$ the probability of a bad chain to distance $n$ is at most
  $v_M$.

See `HistoryCells.MeshControl.open_bound`, `bad_bound` and
`IsBulkEnergy.eventually_freeSide`, `eventually_wiredSide`.
Only the global sea error uses $N$. Summing the local contour bound
over $N^3$ starts would fail for fixed $M$ as $N$ grows.

The odds are $\alpha/m$ in space and $qm/\beta$ in time.
Monotonicity extends the first estimate to all smaller positive
$\alpha$, the second to larger $\alpha$ or smaller positive $\beta$.
The latter event is decreasing. A bound in the ordinary torus does
**not** imply the same bound in a free box. `SpaceTime.TorusBadBound`
lets the wired exploration use the periodic law directly.

## 3. Reference means and the order of limits

The mean number of open outgoing spatial bonds per cell on a periodic
torus lies between its free and wired box values at radius $R$.
The expected number in a column is at most the sum of its odds,
bounded by $6\alpha$.

For each bond, touching the exterior at either endpoint is unchanged
by toggling that bond. The first endpoint reached from outside is
already reachable without the bond. The cost of the discarded open
bond is therefore at most its odds times the touching probability by
deletion. The two endpoints cost at most $6v_M$. By the free exploration
the periodic excess over the free mean is at most $36\alpha v_M$.
For the wired estimate there are at most $27$ possible bad starts.
The inward exploration compares the wired mean times the probability
of successful exploration to the ordinary mean. The deficit is at most
$27v_M\cdot6\alpha$. See `HomogeneousClusters.mean_open_le_free_of_touching`,
`SpaceTime.TorusOpenBound.rate` and `TorusBadBound.rate`.

As $\alpha<\beta$, `HistoryCells.CriticalPath.stableBoxes` follows
with $\eta\ge162\beta v_M$. The order of quantifiers matters.
For fixed $M$ and $x<0$ take all sufficiently large even $N\ge M$.
At each $t\in[l,x]$ the box comparison then holds for all sufficiently
fine meshes. For $x>0$ use $[x,r]$. No uniform threshold in $x$ near
zero is assumed. For the analytic comparison first take the mesh
limit at fixed sides and coupling, then $N\to\infty$ at fixed $M,x$,
and finally $x\to0$. The box lifts with $2(R+1)<M$, so its finite-mesh
value is common to the two sizes.

## 4. Recovering the constants 1 and q

For fixed $M,N$ large compare **increments** of pressure along each
axis segment. Write $\alpha_s=ca e^s$. For the segment
$(0,\beta)\to(\alpha_l,\beta)$ the derivative in the linear electric
coefficient is the spatial count per cell divided by that coefficient.
The factor $\alpha$ in the free error cancels this denominator.
Thus the derivative difference is at most $72v_M$ at every interior point.

For $(\alpha_r,0)\to(\alpha_r,\beta)$ use the magnetic derivative.
It is the site projection mean per site by the tangent inequality
for the log trace and differentiability. At a fixed time seam the
finite-mesh observable giving this derivative in the limit is

$$
 q^{-1}+(1-q^{-1})\bigg(1-\frac{w}{1+w}
 \Pr(\text{the ends are joined without the bond})\bigg),
 \qquad w=qm/\beta'.
$$

Here $0<\beta'<\beta$ is the moving coefficient. The probability is
under the full law, with the bond deleted only for the connectivity
test. The two one-sided wired comparisons `SpaceTime.offProb_le_of_torus`
bound its variation between any pair of sites by $27v_M$.
The coefficient has magnitude at most one. Average over the sites
of both tori and take the mesh limit via `tendsto_siteMean`.

Both pressures are continuous at the axes. Apply the mean value theorem
on the closed segments, with derivatives required only in the interior.
The differences between the increments at $M$ and $N$ are at most
$72\alpha_l v_M$ and $27\beta v_M$, respectively
(`HistoryCells.FreeSide.increment`, `WiredSide.increment`).

**Independent time-count check.** For any boundary subgroup, imposing
equality of two spins costs index at most $q$, including coincident
endpoints. An unconstrained edge costs index one. Inserting a specified
absent time bond therefore gives an old-to-new weight ratio at most
$q/w=\beta'/m$. Insert two distinct bonds successively for the pair
bound. For $Y$ counting closed bonds among at most $m$ such bonds,
$\mathbb E Y^2\le\beta'(1+\beta')$. This is
`SpaceTime.mean_closedTimeColumn_sq_le`. The direct seam comparison
above avoids truncating $Y$ or transporting the time count between boxes.

On the two axes the respective traces are
$(e^{M\beta}+q-1)^{M^2}$ and a number between $q e^{2\alpha_r M^3}$
and $q e^{2\alpha_r M^3}(1+q e^{-M\alpha_r})^{2M^2}$.
For the latter, deleting $j$ disagreeing bonds leaves at most $j+1$
components. There are at most $q^{j+1}$ possible colorings for this
set of bonds. The resulting log corrections to bulk are $0$ and
$\log q$ up to $e^{-M/64}$ for sufficiently large $M$, by
`SpaceTime.axisEstimate_site` and `axisEstimate_bond`.

Now let $N\to\infty$ in the increment comparisons. Multiplication by
$M^3$ preserves exponential accuracy, so these same constants occur
in $\log U_M-M^3p_c$ at the respective endpoints. The wrong phase
fractions $A_M/U_M$ on the left and $D_M/U_M$ on the right are at
most $e^{-M/64}$ by the same off-critical tilt and sea estimates.
Exponentiating yields `AbelianPotts.eventually_boundaries`, with both
the endpoint errors and $\eta$ set to $e^{-M/256}$.

## 5. From phase weights to the physical spectrum

For fixed $N$ divide the phase traces at side $M$ by
$\exp(M^3P_N)$. Call the results $d,h$ for $D_M,A_M$ and put $S=d+h$.
The existing local phase derivative bounds and the box bracketing
give $d'\le 2M^3\eta S$ and $h'\ge-2M^3\eta S$ throughout $[l,r]$.
Integrate from the two ends to a maximizer of $S$. Since
$2M^3\eta(r-l)\le1/2$ eventually, the endpoint bounds give
$S\le4(q+1)$ for large $N$. The reverse bounds also hold on each
respective closed subinterval of the open phases by `StableBoxes`.
Pass to the limits in §3. This is the mechanism of
`AbelianPotts.eventually_twoTraces_of_boundaries`. It never divides
by a phase probability.

Thus $e^{-M^3p_c(0)}U_M$ and $e^{-M^3p_c(0)}D_M$ differ from
$q+1$ and $1$ by at most $e^{-M/512}$ for a nontrivial twist.
Other nonidentity twists differ from this one by at most
$e^{-M/64}U_M$. See `AbelianPotts.eventually_threeTraces`.
Averaging the $q$ time twists leaves $(q+1+q-1)/q=2$ in trivial
spatial flux and $q/q=1$ elsewhere. Physically the additional level
comes from the ordered dual phase, which can contribute only when
both twists are trivial.

Restore the scalar term. In each sector let $y_i=\exp(uM(E_*-E_i))$
and $n$ be the count just computed. For $k=1,2,3$ the errors in
$\sum_i y_i^k-n$ have magnitude at most $\delta=e^{-M/1024}$ for
large $M$. Hence $\sum_i y_i(1-y_i)^2\le4\delta$. On $B=\{i:y_i>1/2\}$
the sum of $(1-y_i)^2$ is at most $8\delta$. Outside $B$ the sum
of $y_i$ is at most $16\delta$. Summing
$1=2y_i-y_i^2+(1-y_i)^2$ on $B$ gives $|\,|B|-n\,|<1$ eventually,
so the count is exact. Taking logarithms gives the stated bounds,
since $16\delta\le e^{-M/2048}$ and
$2\sqrt{8\delta}/M\le e^{-M/4096}/8192$ eventually.
See `TraceSpectrum.exists_card_eq_of_powerSums`,
`AbelianPotts.exists_critical_levels_of_two_traces` and
`AbelianPotts.eventually_critical_band`.

## 6. Reproduce

Run the following at the repository root with the pinned toolchain
and the Mathlib cache installed.

```sh
lake build LGTLean.Examples.CriticalSpectrum LGTLean.Net.PhaseMagnetic
python3 scripts/check_paper_gaps.py
```

Save the next block as `Audit.lean` and run `lake env lean Audit.lean`.
The focused build passed (19,506 jobs). All 26 declarations below
reported exactly `propext`, `Classical.choice`, and `Quot.sound`.
The full aggregate import is also registered for repository CI.

```lean
import LGTLean.Examples.CriticalSpectrum
import LGTLean.Net.PhaseMagnetic
open LGT

#print axioms AbelianPotts.isGreatest_spin_of_ground
#print axioms AbelianPotts.abs_cellPressure_sub_le
#print axioms AbelianPotts.tendstoUniformly_cellPressure
#print axioms AbelianPotts.continuous_electricPressure
#print axioms HistoryCells.MeshControl.open_bound
#print axioms HistoryCells.MeshControl.bad_bound
#print axioms HistoryCells.IsBulkEnergy.eventually_freeSide
#print axioms HistoryCells.IsBulkEnergy.eventually_wiredSide
#print axioms HomogeneousClusters.mean_open_le_free_of_touching
#print axioms SpaceTime.TorusOpenBound.rate
#print axioms SpaceTime.TorusBadBound.rate
#print axioms SpaceTime.offProb_le_of_torus
#print axioms HistoryCells.CriticalPath.stableBoxes
#print axioms SpaceTime.mean_closedTimeColumn_sq_le
#print axioms SpaceTime.electric_increment_le
#print axioms SpaceTime.magnetic_increment_le
#print axioms HistoryCells.FreeSide.increment
#print axioms HistoryCells.WiredSide.increment
#print axioms SpaceTime.axisEstimate_site
#print axioms SpaceTime.axisEstimate_bond
#print axioms AbelianPotts.eventually_boundaries
#print axioms AbelianPotts.eventually_twoTraces_at_corner
#print axioms AbelianPotts.eventually_threeTraces
#print axioms AbelianPotts.FluxSpectrum.physical_basis
#print axioms AbelianPotts.eventually_critical_band
#print axioms AbelianPotts.exists_critical_spectrum
#check AbelianPotts.exists_critical_spectrum
```

The following exact arithmetic checks use Python 3 and its standard
library. They check insertion and deletion, the two axis multiplicities
and the time average. The tiny examples make no claim about the
large-order threshold.

```python
from itertools import product
from fractions import Fraction as F

# One time column with odds q*m/b = 3, including a loop.
edges = [(0,1), (1,2), (2,0), (1,1)]
for wired in [[], [(0,1)]]:
    def allowed(S):
        return [x for x in product(range(2), repeat=3)
                if all(x[i] == x[j] for i,j in wired + [edges[t] for t in S])]
    sets = [frozenset(i for i,b in enumerate(bits) if b)
            for bits in product(range(2), repeat=4)]
    w = {S: 3**len(S)*len(allowed(S)) for S in sets}
    for S in sets:
        for t,(i,j) in enumerate(edges):
            if t in S:
                continue
            T = S | {t}
            assert 3*w[S] <= 2*w[T] and w[T] <= 3*w[S]
            def touches(A):
                return any(all(x[k] == x[0] for x in allowed(A)) for k in [i,j])
            assert touches(S) == touches(T)
    assert sum((3-len(S & {0,1,2}))**2*w[S] for S in sets) <= 6*sum(w.values())

# The 2 by 2 periodic square includes both copies of each bond.
q, z = 3, 7
site = [x.count(0) for x in product(range(q), repeat=4)]
assert site.count(4) == 1 and sum(z**k for k in site) == (z+q-1)**4
d = [sum(x[i] != x[i^j] for i in range(4) for j in [1,2])
     for x in product(range(q), repeat=4)]
assert d.count(0) == q
assert q <= sum(F(1,z)**i for i in d) <= q*(1+F(q,z))**8
s = [F(sum(q+1 if i == t == 0 else 1 for t in range(q)),q) for i in range(q*q)]
assert s == [2]+[1]*(q*q-1) and sum(s) == q*q+1
```
