# Finite gauge groups at a first-order transition

On the square torus there is a neutral excitation with gap $O(L^{-1/2})$ within
$O(1/L)$ of the bulk corner. At the corner itself there is a size-independent
cost for violating the Gauss law. For large finite abelian groups the critical
torus has exponentially small probability of simultaneous long open and bad
chains. This reduces the physical level count to **two scalar trace estimates**.
Those two estimates remain open.

## Model and scope

Take a finite group $G$ of order $q$, an $L\times L$ periodic square lattice,
$L\ge 2$, and the projection Hamiltonian
$$
  H=a\sum_e(1-P_e)+b\sum_p(1-Q_p),\qquad a>0,\quad b\ge0.
$$
$P_e$ averages over the value on link $e$, and $Q_p$ indicates identity
plaquette holonomy. Physical vectors are invariant under every vertex gauge
transformation. There is no charge penalty. Write $E_L(b)$ for the ground
energy with $a$ fixed and $e(b)$ for its limit per plaquette. The positive
eigenfunction is for $K=(2a+b)L^2-H$, with top eigenvalue $p(b)$.

The historical comparison is J. B. Kogut and D. K. Sinclair,
[More on Potts lattice gauge theories](https://doi.org/10.1103/PhysRevD.23.2967),
*Phys. Rev. D* **23**, 2967 (15 June 1981), published version, §II, especially
(2.2), (2.8) and (2.11), and §III, p. 2969, (3.5a,b). In $2+1$ dimensions
they compare strong and weak expansions for the cyclic Potts gauge model and
estimate the onset of a first-order transition around $N^*=2.6$–$2.8$.
We use the library's projector coefficients throughout. No value of that
threshold or conversion of the series coefficients is asserted here. The
finite-volume $q^2+1$ question is the target of
[the repository's §4 plan](../conjectures/large_group_quantum_transition.md),
a further question beyond the paper's series estimates.

The starting points already in the library are the large-order corner
(`GroupElement.exists_corner_large_group`), its identification with the end
of abelian topological order (`AbelianPotts.exists_corner_eq_end`), the
free and wired box estimates and the noncritical phase diagram. The results
below add finite-volume bounds and a conditional reduction. No assertion
of priority outside the library is intended. All names below lie under `LGT`.

## 1. Locating a small physical gap

`GroupElement.abs_energy_sub_le_of_tendsto` proves
$$
  |E_L(b)-L^2 e(b)|\le b(2L-1).
$$
Tile a torus of side $mL$ by $m^2$ open $L$-squares. The open and closed
energies differ by at most $b$ times the number of omitted plaquettes,
$L^2-(L-1)^2$ per square. Both torus densities lie in the same interval
of this width per unit area. Take $m\to\infty$. The error per plaquette
is at most $2B/L$ uniformly on $[0,B]$.

Assume $c,\delta>0$ and $2e(c)-e(c+w)-e(c-w)\ge\delta w$ for $0<w<c$.
For $\delta L>16$, put $w=16c/(\delta L)$. The limiting second difference,
multiplied by $L^2$, is at least $16cL$. The three surface errors sum with
multiplicity to at most $4c(2L-1)$. Consequently
$$
 p(c+w)+p(c-w)-2p(c)>8cL.
$$
In `LinkPotential.exists_level_of_secants` a quadratic touches the graph from
below in the interior after subtraction of a suitable affine function. A
short step from contact gives large response in at least one direction.
This finite-difference argument avoids any regularity assumption on an
eigenbasis.

Here are the quantitative ingredients. For a diagonal field $F$ of
one-link oscillation at most $D$, take $u>0$ with $Ku=p u$. Let
$\mu=\langle u,Fu\rangle/\|u\|^2$ and $r=(F-\mu)u$. Expanding the quadratic
form and swapping the old and new link values gives
$$
 \langle r,(p-K)r\rangle\le a\,(\#\text{links}) D^2\|u\|^2/2.
$$
This is `LinkPotential.IsTop.strength_le`. If every excitation in the
common invariant subspace costs at least $g$, it bounds $g\|r\|^2$.
Scale the positive vector at $b+d$ to $u+t$ with $t\perp u$. For
$B=p(b+d)-p(b)-d\mu$ the eigenvalue equations give
$B\|u\|^2=d\langle r,t\rangle$ and, for sufficiently small $|d|$,
$g\|t\|^2/2\le d\langle r,t\rangle$. Thus
$g^2 B\le d^2 a\,(\#\text{links}) D^2$. The proof by contradiction in
`LinkPotential.IsTop.exists_level_of_response` extracts an actual
eigenvector. All permutation symmetries commuting with the whole pencil
are kept. Here $F=\sum_p Q_p$, $D=2$ and there are $2L^2$ links.

`GroupElement.exists_lowExcitation_of_corner` gives a coupling and two
physical eigenstates, the first a ground state, with
$$
 |b_L-c|<\frac{16c}{\delta L},\qquad
 0<E_1-E_0,\qquad (E_1-E_0)^2<\frac{512ac}{\delta^2 L}.
$$
Both vectors are invariant under multiplication by every flat central
field. For every sufficiently large finite group, including nonabelian
groups, `GroupElement.exists_lowExcitation_large_group` takes
$\delta=1/2$, $L>32$, $|c-2a|\le4a/\sqrt q$. For sufficiently large
abelian groups, `AbelianPotts.exists_trivialSector_pair_near_end` puts
both in the zero-winding sector near $c=a/\lambda$, where $\lambda$ is the endpoint of topological order. The coupling
can depend on $L$. Moving the eigenvalues back to $c$ by the operator
norm would cost up to $L^2 |b_L-c|$, which can grow with $L$.

## 2. A charge costs positive energy even at the corner

For every finite group and every $L\ge2$,
`GroupElement.IsGroundState.physical_of_lt_chargeCost` proves that every
eigenstate with $E-E_0<\Delta_{\rm ch}$ is physical, where
$$
  x=a/q,\qquad C=x+2b,\qquad
  \Delta_{\rm ch}=\frac C2\left(\frac{x}{2C}\right)^4
  =\frac{x^4}{32(x+2b)^3}.
$$
This bound is uniform in the size at fixed $q,a,b$. It excludes local gauge
charges from an asymptotically collapsing band, while allowing neutral
excitations to become arbitrarily cheap.

**One-link comparison.** Let $U$ have one-link oscillation $D$ and let
$\mu F\le KF\le(\mu+C)F$ for $F>0$. Maximize the ratio $R=F(y)/F(x)$
over pairs differing only on a given link $i$, allowing equality. Every
$j\ne i$ satisfies $P_j F(y)\le R P_j F(x)$. The average on link $i$ is
the same at both arguments and is at least $F(y)/q$. Subtracting $R$ times
the equation at $x$ from the one at $y$ yields
$(R-1)a/q\le D+C$ (`LinkPotential.harnack_update`).

**Four links.** Take $D=2b$, $t=x/(2C)$ and $\varepsilon=t^4$.
If a real eigenfunction fails local gauge invariance at a vertex, subtract
it from a translate to get an eigenfunction $f$ positive somewhere and
nonpositive somewhere on each orbit of that vertex. Write $M=\max f/u$,
$g=p-\mu$, with $u$ the positive top vector. Suppose $g<C\varepsilon/2$.
Then $F=(1+\varepsilon)Mu-f\ge\varepsilon Mu>0$ and
$KF-\mu F=(1+\varepsilon)Mg u\in[0,CF]$. The one-link ratio is at most
$1/t$. At a point $z$ of maximum $f/u$, one has $F(z)=\varepsilon Mu(z)$.
A change at one vertex alters at most four links and leaves $u$ fixed. It
therefore gives $F(y)\le Mu(y)$ throughout the orbit, forcing $f(y)>0$
there. This contradicts the choice of $f$. See
`LinkPotential.IsTop.gap_of_local_sign` and `HistoryCells.star_support`.
Apply the result to the real and imaginary parts of the wave function.

## 3. Imposing Gauss's law in the thermal comparison

A uniform charge cost alone need not control a trace with many charged
states. Here a separate positive-kernel bound handles the multiplicities.

* For any finite group use $L=2\ell$, $r\ge1$ steps per slab,
  $s=a/(qr)$ and $w^4=1+b/r$. The one-step matrix has entries
  $(1+b/r)^{\#\mathrm{flat}(x)}\prod_i(s+1_{y_i=x_i})$.
  Changing one link costs at most $\exp(2b/r)$ on the diagonal.
  `TransferMixing.pow_update_le` separates the updated link in the
  intermediate sum. After $r$ steps the comparison factor is
  $\rho=(a/q)\exp(-a/q-2b)$, independent of $r$.
* A vertex transformation thus has factor $\alpha=\rho^4$. For the
  slab matrix $A$, average its rows over the local gauge group with $P$.
  The matrices $A^n-(1-(1-\alpha)^n)P A^n$ are entrywise nonnegative
  by induction. Telescope over vertices, maximizing the twisted trace
  first. `HistoryCells.trace_le_gauge_twist` bounds **each** trace with
  a time gauge twist below by
  $(1-L^2q(1-\rho^4)^n)\operatorname{tr}A^n$.
* For finite abelian groups and $a,b>0$, pass to continuous time at
  fixed size and use the exact projected trace duality. Each twisted
  spin partition sum is at most the untwisted one. Returning to large
  finite $r$ gives the factor $4q^2$ in
  `HistoryCells.eventually_trace_le`. In the bond expansion the cycle
  weights are bounded by $q$ times the history weights times the size
  of the kernel of the face map. The same kernel size occurs in the
  normalization and cancels. See `HistoryCells.weight_cycles_le`,
  `pathSum_eq_sum_cycles` and `trace_eq_sum_range` in
  `Examples/HistorySameCoupling.lean`.

Consequently, for every sufficiently large even $L$, then sufficiently
large $r$ depending on $L$, and **every nonnegative observable** $f$,
$$
   \mathbb E_{\rm FK} f\le 4q^3\,\mathbb E_{\rm history} f .
$$
This is `HistoryCells.eventually_mean_le_history`. Both laws use the
same couplings and the bound has no additive remainder.

## 4. What holds exactly at the abelian transition

For every sufficiently large finite abelian group there is an endpoint
$\lambda$ with $|2\lambda-1|\le4/\sqrt q$. At $a=\lambda b$, $a,b>0$,
`AbelianPotts.exists_two_phases_and_separation` gives a common $s>0$
with the existing free and wired box estimates and the following additional
conclusions for $k=1,2,3$ at couplings $(ks a,ks b)$. This uses $L$
slabs of increased length, so the geometry stays cubic.

1. For all sufficiently large **even** $L$, then sufficiently fine time
   discretization, set $m=\lfloor L/32\rfloor$. The probability of an
   open connection reaching distance $4(m+1)+4$ and a chain of bad cells
   reaching distance $4(m+1)$, anywhere on the same torus, is at most
   $\exp(-L/64)$. The two starting points may differ. The event is
   `HistoryCells.Mixed`. It precludes either contour sea. In
   `ContourField.IsTwoPhase.not_filled_le_sq` the exponential tilt uses
   $1/(2m^2)$, since $j^3/(2m^2)\le j/2$ for a contour of size $j\le m$.
   This yields an exponential bound also for a linear cutoff. Combine
   `IsTwoPhase.neither_sea_le` with the same-coupling comparison and
   `HistoryCells.eventually_mixedBound_le`.
2. Let $T_{\gamma,h}$ be the spin heat trace with spatial twist
   $\gamma\in\widehat G^2$ and time translation $h\in\widehat G$, and
   $U=T_{1,1}$. These are actual operator traces with the scalar part
   removed. For **any** nonidentity twists $z,z'$,
   $|T_z-T_{z'}|\le \tau U$, $\tau=\exp(-L/64)$.
   Short open clusters lift consistently across all three seams.
   Conversely, compatibility with a nonidentity twist forces a long
   bad chain. Thus off the mixed event all these twist indicators
   coincide (`SpaceTime.slitSpins_iff_of_not_mixed`). Take the time
   discretization limit using `SpaceTime.abs_twistedTrace_sub_le`.
3. For any one such trace $D$, the projected trace $Z_{\rm phys}$ obeys
   $$
     |qZ_{\rm phys}-U-(q^3-1)D|\le(q^3-1)\tau U .
   $$
   See `AbelianPotts.physicalTrace_eq_sum` and `TwistsAgree.physical`.
   In particular all nontrivial spatial sectors have equal projected
   traces to this accuracy. The estimate is relative to $U$, which
   matters when $D/U$ is small.

## 5. Conditional spectrum and the remaining problem

Use the couplings $A=sa$, $B=sb$, and a trial energy $E_*$ in these
rescaled units. `AbelianPotts.exists_fluxSpectrum` gives a complete
orthogonal basis of the original physical flux sector $\gamma$, for
all temperatures simultaneously. The exact trace identity is
$$
  \sum_i e^{kL(E_*-E_i)}
    =z_k\,q^{-1}\sum_h T_{\gamma,h}(kA,kB),\qquad
  z_k=\exp\{kL[E_*-(2A+B)L^2]\}.
$$
It includes the shift of the original projection Hamiltonian. For $k=1,2,3$
the **missing hypotheses** are
$$
   |z_k U_k-(q+1)|\le\epsilon,\qquad |z_k D_k-1|\le\epsilon
$$
for a single $E_*$ and any one nonidentity twist per temperature.
In Lean these are `AbelianPotts.TwoTraces`. Take
$\delta\ge\epsilon+\tau(q+1+\epsilon)$ with $\delta\le1/100$ and
$16\delta\le e^{-Lg}$. Then
`AbelianPotts.exists_critical_levels_of_two_traces` produces a set of
two basis indices for $\gamma=1$, one otherwise, with
$$
 |E_i-E_*|\le 2\sqrt{8\delta}/L\ \text{inside},\qquad
 E_i\ge E_*+g\ \text{outside}.
$$
Indeed, the target for each of the first three power sums in a given
sector is $2$ or $1$ by `TwoTraces.sector`. Apply the existing
`TraceSpectrum.exists_card_eq_of_powerSums`. The total is $q^2+1$ by
`AbelianPotts.sum_sector_counts`. With exponentially small $\epsilon$
for fixed $q$ one can take a fixed $g>0$ for large $L$. The three twist
comparisons follow from `AbelianPotts.eventually_twistsAgree_three`.

The mixed-event bound does not determine the weights of the two phases.
One possible next step is to compare local means conditioned on the two
short-chain events with those in free and wired boxes, then integrate
with a common bulk reference as in steps 2 and 3 of the plan. There is
no unconditional level count at the bulk corner here, no odd-side
critical twist comparison and no nonabelian dual-spin reduction.

## Reproduction

Use the pinned toolchain and Mathlib cache in the repository. The following
targets compile the new statements and their dependencies.

```sh
lake exe cache get
lake build LGTLean.Examples.LargeAbelianGap LGTLean.Examples.GroupChargeGap \
  LGTLean.Examples.LargeAbelianTwoPhases LGTLean.Examples.CriticalLevels
python3 scripts/check_paper_gaps.py
```

For the axiom audit, put the following in a temporary file and run
`lake env lean /path/to/Audit.lean`. The focused build passed and the
audit reported only `propext`, `Classical.choice` and `Quot.sound` for
each declaration. The conditional hypotheses remain explicit in the
theorem type.

```lean
import LGTLean.Examples.LargeAbelianGap
import LGTLean.Examples.LargeAbelianTwoPhases
import LGTLean.Examples.CriticalLevels
import LGTLean.Examples.GroupChargeGap

#print axioms LGT.GroupElement.exists_lowExcitation_of_corner
#print axioms LGT.GroupElement.exists_lowExcitation_large_group
#print axioms LGT.AbelianPotts.exists_trivialSector_pair_near_end
#print axioms LGT.HistoryCells.trace_le_gauge_twist
#print axioms LGT.HistoryCells.eventually_mean_le_history
#print axioms LGT.HistoryCells.eventually_mixed_le_for
#print axioms LGT.AbelianPotts.exists_two_phases_and_separation
#print axioms LGT.AbelianPotts.TwistsAgree.physical
#print axioms LGT.AbelianPotts.exists_fluxSpectrum
#print axioms LGT.AbelianPotts.sum_sector_counts
#print axioms LGT.AbelianPotts.exists_critical_levels_of_two_traces
#print axioms LGT.AbelianPotts.eventually_twistsAgree_three
#print axioms LGT.GroupElement.IsGroundState.physical_of_lt_chargeCost
```

Three small exact checks illustrate the constants. The first is a
conditional example with $a=1$, $c=2$, $\delta=1/2$ and $L=4096$. The
second uses the four-link bound with $q=2,a=1,b=1$. The last is a check
of the ideal trace arithmetic only. It makes no critical claim for $q=2$.

```python
from fractions import Fraction as F
a, c, d, L = 1, 2, F(1, 2), 4096
assert 16*c/(d*L) == F(1, 64) and 512*a*c/(d*d*L) == 1
q, b = 2, 1
x = F(a, q)
assert x**4/(32*(x+2*b)**3) == F(1, 8000)
U, D = q+1, 1
assert F(U+(q**3-1)*D, q) == 2+(q**2-1) == 5
```
