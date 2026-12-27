# Two boundary values for the critical spectrum

**Lean status.** `LGT.AbelianPotts.eventually_twoTraces_of_boundaries`
propagates two estimates from opposite ends of a coupling interval
to the *same* bulk transition point. Its hypotheses are in `BoundaryData`.
In particular it requires no lower bound for either phase in the critical
window. The [critical spectrum proof](critical_spectrum.md)
now supplies all the inputs in Lean for large abelian groups on even tori.
It replaces the truncation and logarithmic integration proposed below
by linear pressure increments and a single time-seam comparison.
The shift calculation in §7 remains **on paper only**.

## 1. Setup and proposed conclusion

Use the projection Hamiltonian on the links of the periodic square of
even side $M$ in two space dimensions,

$$
 H(a,b)=a\sum_e(1-P_e)+b\sum_p(1-Q_p).
$$

$P_e$ averages over that link and $Q_p$ tests for identity plaquette
holonomy. Take a sufficiently large finite abelian group $G$ of order
$q$, fixed as $M$ grows. Physical states are invariant at each vertex.
There is no matter field or charge penalty.

J. B. Kogut and D. K. Sinclair,
[More on Potts lattice gauge theories](https://doi.org/10.1103/PhysRevD.23.2967),
*Phys. Rev. D* **23**, 2967 (15 June 1981), published version, §II,
(2.2), (2.8), (2.11), discuss the cyclic link model and dual Potts
Hamiltonian. Their series comparison in $2+1$ dimensions is in §III,
p. 2969, (3.5a,b). The first-order threshold estimate there is not a
hypothesis here. The finite-size question comes from
[§4.3 of the repository plan](../conjectures/large_group_quantum_transition.md).
The claim under study at the end of abelian topological order is a
physical band of $q^2+1$ levels, two in zero flux, one in each other
sector, with exponentially small width and a positive gap above the band
independent of $M$. The proposed proof below covers even sides. No
claim of historical priority, small-$q$ threshold or continuum limit is made.

Use `LGT` as namespace prefix. We take the following earlier library
results as inputs.

* `AbelianPotts.exists_corner_eq_end` gives the limiting ground energy
  density $e(a,b)$ and critical ray $a=\lambda b$, with
  $|2\lambda-1|\le4/\sqrt q$. At fixed $a$, secant slopes strictly
  below the corner are at least $3/4$, those above at most $1/4$.
* The [finite-size corner argument](finite_group_critical_window.md)
  gives the tiling bound, comparison to histories, exclusion of mixed
  configurations and sector trace identity.
* The [thermal crossover argument](critical_twist_crossover.md) gives
  the two local phase comparisons and the continuous-time derivative
  estimates. The crossing there has its own normalization for each
  temperature. The point here is to fix this ambiguity.

Write $U_M$ for the untwisted dual spin trace at inverse temperature $M$,
with the scalar $(2a+b)M^2$ removed from the Hamiltonian. For any fixed
nonidentity joint spatial and temporal twist $h=(\gamma,k)$ let $D_M$
be its twisted trace and $A_M=U_M-D_M$. In the random-cluster formula
these are the contributions admitting and excluding the twist.
$D$ represents the disordered spin phase and $A$ the ordered one.
Put $p(a,b)=2a+b-e(a,b)$.

We seek, with errors bounded by $C e^{-\nu M}$ for some $\nu>0$,

$$
 e^{-M^3p}D_M=1+O(e^{-\nu M}),\qquad
 e^{-M^3p}A_M=q+O(e^{-\nu M}).
 \tag{1}
$$

The parameters for each run are

$$
 a=8j\log q,\quad b=a/\lambda,\quad
 a_t=ae^t,\quad l=\log(3/4),\quad r=\log(5/4),\quad j=1,2,3.
$$

For sufficiently large $q$, $4\log q\le a_t\le 8(4\log q)$ and
$a_t<b$ on $[l,r]$. The history condition `IsLargeOrderFor q 8` holds
eventually. Time has been rescaled to keep a cubic torus of slabs.

## 2. Integrating across the corner (Lean)

The key issue is additive error. At a fixed coupling the comparison on
a torus of side $M$ controls the derivatives in $t$ by

$$
 |D_M'-M^3F D_M|,\quad |A_M'-M^3W A_M|\ \le\ M^3\eta U_M.
 \tag{2}
$$

Here $F,W$ are subsequential limiting mean open spatial bond counts per
cell in the same free and wired box. With $K=\lfloor M/64\rfloor$,
$n=4(K+1)+4$, the box consists of the edges with some endpoint at
distance less than $R=\lfloor M/32\rfloor+n$ from the slab origin,
each time step measured as $1/m$ at mesh $m$. The bound holds with
$\eta\ge(1+6b(1+6b))e^{-M/128}$. The threshold in $M$ is uniform
for the entire interval, by `HistoryCells.eventually_control_on` and
`AbelianPotts.phaseMeans_on`. The time mesh can depend on the side
and the coupling.

Let $N$ be any even reference side with $2(R+1)<N$. At the same mesh
the ordinary torus means lie between the two box means by conditioning
on the exterior. In the time limit this gives

$$
 F\le s_N=\frac{U_N'}{N^3 U_N}\le W.
$$

If the ordinary mean spatial count per cell differs from the free
or wired box mean by at most $\eta$ at every sufficiently fine mesh
(`SpaceTime.NearBoxRate`), the corresponding inequality has slack
at most $\eta$. The same subsequence works for all $N$. This is
`SpaceTime.exists_trace_coefficient` and `SpaceTime.ReferenceRate.slope`.

Normalize both contributions by $z_N=\exp(-M^3N^{-3}\log U_N)$.
Write $d=z_ND_M$, $a_*=z_NA_M$, $S=d+a_*$, $\delta=2M^3\eta$.
The product rule in `SpaceTime.normalizedPhase_deriv` gives

$$
 d'\le\delta S,\qquad a_*'\ge-\delta S.
 \tag{3}
$$

The reverse inequalities hold with the same error wherever the respective
reference means are close enough. The directions in (3) work on the
*whole interval*, even if a phase is rare.

Suppose $d(l)\le2,\ a_*(r)\le q+1$. At a maximum $y$ of $S$, integrate
the first inequality up from $l$ and the second down from $r$. Then

$$
 S(y)\le q+3+\delta(r-l)S(y)\le q+3+\tfrac12 S(y).
$$

Consequently $S\le4(q+1)$. This is `PhaseComparison.Bounds.total_le`.
It avoids dividing an exponentially small error by an unknown phase mass.

Now suppose the two reverse estimates hold for large $N$ on $[l,x]$
for each $x<0$, and $[x,r]$ for each $x>0$, respectively. The size
threshold may diverge as $x$ approaches zero. Apply the mean value theorem
on the shorter intervals. First send $N$ to infinity for each fixed $x$.
Then take $x$ to zero using continuity of the limiting normalization
(`PhaseComparison.at_corner`, `SpaceTime.bulkPhase_at_corner`).

More explicitly, `AbelianPotts.BoundaryData` asks for the following.

1. Pointwise pressure convergence $N^{-3}\log U_N(a_t,b)\to p(t)$
   with $p$ continuous at zero.
2. `SpaceTime.StableBoxes`, the ordinary reference mean estimates above
   on each closed interval strictly inside its phase.
3. At $t=l$ the normalized $D_M$ is within $\varepsilon<1$ of one,
   and at $t=r$ the normalized $A_M$ is within $\varepsilon$ of $q$.

The two estimates at the endpoints imply the loose hypotheses used at the
maximum for large $N$. By `AbelianPotts.twoTraces_of_boundaries` the
errors in the two scalar targets $e^{-M^3p(0)}U_M\approx q+1$ and
$e^{-M^3p(0)}D_M\approx1$ are at most

$$
 2\varepsilon+8M^3\eta(q+1)(r-l).
$$

Sections 3–5 retain the original paper argument for comparison.
See the [checked route](critical_spectrum.md) for the precise estimates
and order of limits used in Lean.


## 3. Pressure and local tails (paper argument)

The exact projection identity `AbelianPotts.physicalTrace_eq_sum` is
$qZ_{\rm phys}=\sum_h T_h$. Every summand is between zero and $U_N$
by the random-cluster formula, and the identity twist gives $U_N$.
Thus $U_N/q\le Z_{\rm phys}\le q^2 U_N$. The physical trace with
the scalar removed is between $\exp(N((2a+b)N^2-E_N))$ and this number
times $q^{2N^2}$, by retaining a lowest eigenvector and bounding the
dimension by that of the links. Therefore $N^{-3}\log U_N\to p(a,b)$.
The limit is continuous since $|E_N(a,b)-E_N(a',b')|/N^2$ is at
most $2|a-a'|+|b-b'|$ by the variational principle. It is homogeneous
of degree one. This proves input 1 on paper.

Here are the tail estimates used for both other inputs. Denote the
time mesh by $m$. The random-cluster odds are $\alpha/m$ on spatial
bonds and $qm/\beta$ on time bonds. We will use the estimates at
$(\alpha,\beta)=(a_t,b)$, and later extend them by monotonicity.

Fix $x\in[l,0)$. At $t=x$ we have $\beta>\alpha/\lambda$.
Put $J=\lfloor N/32\rfloor$. For all sufficiently large $N$ and then
sufficiently large $m$, the history law fails to have a calm sea at
cutoff $J$ with probability at most

$$
 e^{-N^2}+4^{-N^3}+6N^3(13122v)^{J+1}
              +e^{-N^3/(4000J^2)},\qquad v=(13122\cdot192000)^{-1}.
 \tag{4}
$$

To see this, choose $d>0$ with $\beta-3d/2>\alpha/\lambda$.
Use `HistoryCells.IsBulkEnergy.low_le` on
$[\beta-3d/2,\beta-d/2]$. Once $dN\ge32(\beta+\log q+1)$ and the
mesh is fine, the actual history tilt $m\log(1+\beta/m)$ lies in
$[\beta-d/2,\beta+d/2]$. The event that the flat fraction is at most
$1/4$ costs $e^{-N^2}$. Apply `HistoryCells.wild_le` and
`ContourField.IsTwoPhase.not_sea_le_sq`. For fixed $x\in(0,r]$ the
roles reverse. Choose $d>0$ with $\beta+5d/4<\alpha/\lambda$, use
`IsBulkEnergy.high_le` on $[\beta+d/4,\beta+5d/4]$ with upper cutoff
$B=\beta+5d/4$, and use `calm_le`. This gives (4) for failure of a wild
sea. The dependence on $x$ enters the threshold through $d$. In both
cases the upper bound in (4) is at most $C e^{-N/64}$.

We need a bound at a *fixed origin* with a smaller distance parameter
$K=\lfloor M/64\rfloor$, $N\ge M$. A global union over $N^3$
origins would not survive $N\to\infty$ at fixed $M$. Use the following
two consequences of the exploration geometry.

* In the disordered spin phase an open connection from a vertex of a
  given slab to distance $4(K+1)+4$ implies a chain in the complement
  of the calm cells extending $4(K+1)$ in some coordinate. Its start
  is one of only three cells, independently of the position in the slab
  (`HistoryCells.exists_chained`).
* In the ordered spin phase a chain of bad cells from a specified cell
  to distance $4(K+1)$ gives a square-adjacent chain in the complement
  of the wild cells with that displacement and the specified start
  (`HistoryCells.chain_of_farBad`).

On the appropriate sea each chain forces a contour of size $s\ge K+1$
with a face within coordinate distance $2s$ of its start
(`IsSea.exists_contour_of_square_chain`). For each possible start
`IsTwoPhase.near_le` bounds this by
$750(104976v)^{K+1}=750(1/24000)^{K+1}$. These implications are
simultaneous over all $m$ time offsets. The support of outgoing bonds
of one cell has endpoints in only a bounded number of slabs and spatial
positions. For bad chains starting within one cell of the origin there
are at most $27$ choices. Apply the history comparison with cost $4q^3$.
Thus both relevant local failure probabilities are bounded by

$$
 C_q\big(e^{-N/64}+24000^{-(K+1)}\big).
 \tag{5}
$$

The first failure event is increasing in open bonds and the second is
decreasing. By monotonicity in the odds, the first bound holds for
**all** $t\in[l,x]$ when $x<0$, the second for **all** $t\in[x,r]$
when $x>0$. This uses the comparison with histories at the single
coupling $x$ only. The same argument extends the first estimate from
$(a_l,b)$ down to $(0,b)$ by decreasing the electric coefficient,
and the second from $(a_r,b)$ down to $(a_r,0)$ by decreasing the
magnetic coefficient. Zero endpoints can be taken by limits.

## 4. Ordinary reference means (paper argument)

Use the radial box of §2 on the side-$N$ torus. For an increasing
$0\le f\le1$ supported on the outgoing bonds of one cell, the ordinary
torus mean is bracketed by the free and wired box means. In the
disordered spin phase the excess over the free mean is at most the
probability of an exterior connection to the support. Indeed use
`HomogeneousClusters.restrictedMean_free_le` with the sure event and
bound the discarded part by its probability. Every vertex of an exterior
edge has distance at least $R$ from the slab origin and the support
endpoints are at distance at most three. Thus the failure is covered by (5).

In the ordered phase the wired mean minus the ordinary mean is at most
the failure probability for the inward bad-chain exploration. Use
`SpaceTime.wired_mul_good_le` with the sure event and
`RandomCluster.boxMean_le_mean` for the same wired subgroup.
Take exploration depth $4(K+1)+1$ and support radius zero.
The exterior avoids these columns because $4(K+1)+3\le R$.
`exists_farBad_of_not_allFree` reduces failure to a bad chain
starting at distance at most one with displacement at least $4(K+1)$.
Again (5) applies. These two uses of the sure event require no
conditioning on a phase.

For a spatial outgoing count $X$ the sum of the odds is bounded by
$6\alpha$ and $\mathbb E X^2\le6\alpha(1+6\alpha)$ by bond deletion.
The same estimates hold in the box. For the count $Y$ of **closed**
outgoing time bonds, adding one specified missing bond merges at most
two components, including under boundary identification. The weight
before insertion divided by the new weight is at most
$q/(qm/\beta)=\beta/m$. For two specified missing bonds insert both,
so the ratio is at most $(\beta/m)^2$. There are $m$ time bonds, giving
$\mathbb E Y^2\le\beta(1+\beta)$. These arguments apply also if the
endpoints are already identified. The general second-moment inequality
is now in `RandomCluster.mean_closedCount_sq_le` with the subgroup
index bound in place of $q$.

Use $\min(1,X/T)$ or $1-\min(1,Y/T)$, both increasing, with
$T=\exp(M/128)$. Undo truncation using
$0\le X-\min(T,X)\le X^2/T$ and likewise for $Y$.
For either count the difference of the mean from the appropriate
box value is bounded by (5) times $T$ plus $C_q/T$, hence by
$C'_q e^{-M/128}$, uniformly in $m$ and $N\ge M$ beyond the
thresholds above. Averaging over cells proves input 2 with
$\eta=e^{-M/1024}$ for large $M$. In `StableBoxes` it suffices to
fix $M$ and $x$, then take $N$ large, then the mesh fine.

The two counts also have the same box value across the side-$M$ and
side-$N$ tori when evaluated with the same boundary condition and
mesh. The box and its incident vertices lift to integer spatial and
time coordinates because $2(R+1)<M$. The exterior identifications are
exactly those incident vertices at distance at least $R$. The map
preserves the distinguished outgoing bonds of either type, their odds,
and the connected components with the indicated identifications.
Extra isolated vertices give a common factor that cancels. See
`SpaceTime.exists_box_rates` for the spatial version. The time
version uses the same lift with the time direction on the marked bonds.


## 5. Absolute normalization at the endpoints (paper argument)

The factor in front of the FK sum for the continuous-time approximation
is $(\beta/(qm))^{M^3m}$. Multiplying $\alpha$ by $e^s$ therefore
tilts by the exponential of $s$ times the **total open spatial count**.
Multiplying $\beta$ by $e^s$ instead tilts by the exponential of $s$
times the **total closed time count**. This follows by cancellation
against the inverse time odds, including for restricted sums. The
event defining a twist is independent of the coefficients. The exact
identity is `SpaceTime.meshWeight_exp_time`.

For fixed side and positive couplings the sums converge pointwise in
$s$ to the corresponding matrix traces by the Trotter formula, and
so do their derivatives. Indeed each sum including the scalar is a
positive combination of exponentials, and difference quotients to the
left and right bound its derivative. First take the mesh limit and then
send the quotient length to zero. The limiting trace is analytic. For
the unrestricted positive trace divide by its value to get convergence
of the log derivative. This argument uses no uniform Trotter rate. In
Lean the restricted magnetic derivative is `SpaceTime.tendsto_timeMoment`.

Let $P_M=M^{-3}\log U_M$. Take $N\ge M$ even. On the two segments
from $(0,b)$ to $(a_l,b)$ and from $(a_r,0)$ to $(a_r,b)$, the
limits of the corresponding per-cell means are precisely the derivatives
of $P_M$ with respect to the logarithm of the moving coefficient.
By §4 they differ from those of $P_N$ by at most $C_q e^{-M/128}$.
Indeed use (5) with $x=l$ or $r$ on both tori, the same cutoff $K$
chosen from $M$, and the **same box**. The threshold is now independent
of the moving positive coefficient. The estimates for the second
moments hold with the upper endpoint substituted. There is no need to
differentiate the infinite-volume pressure.

Start each logarithmic integration at moving coefficient $e^{-M}$.
The log interval has length $M+O_q(1)$. The omitted part costs at most
$2e^{-M}$ for each pressure by the operator norm bound on the varying
term divided by the volume. At the two axes we can compute the
normalizations.

* At $\alpha=0$, independent single-site averaging projections give
  $U_M=(e^{Mb}+q-1)^{M^2}$, so $P_M=b+O_q(e^{-Mb}/M)$.
* At $\beta=0$ the spin operator is diagonal. The $q$ constant
  configurations give $q e^{2a_r M^3}$. For a fixed set of $j$ disagreeing
  bonds, deleting them from the connected spatial graph leaves at most
  $j+1$ components. The remaining configurations are constant on
  each component, hence number at most $q^{j+1}$. Thus

$$
 1\le U_M/(q e^{2a_rM^3})\le (1+q e^{-Ma_r})^{2M^2}.
$$

Apply the log derivative comparison and send $N$ to infinity. For some
$\nu>0$, absorbing fixed powers of $M$ by decreasing $\nu$, we obtain

$$
 \log U_M(a_l,b)= M^3p(a_l,b)+O_q(e^{-\nu M}),\qquad
 \log U_M(a_r,b)= M^3p(a_r,b)+\log q+O_q(e^{-\nu M}).
$$

For the first endpoint incompatibility implies a long open cluster.
At the second endpoint compatibility with a nonidentity twist implies
a long bad chain. Both statements follow from
`SpaceTime.slitSpins_nonempty_of_short` and
`SpaceTime.exists_farBad_of_slitSpins`.
Use (5) with $N=M$ and sum over only $O(M^3)$ possible cells, since
the three possible starts already cover every mesh offset. The ratios
$D_M/U_M$ and $A_M/U_M$ at their respective endpoints are consequently
$1+O_q(e^{-\nu' M})$. This supplies input 3 on paper.

## 6. Consequence for the physical spectrum

The checked proof takes $\eta=e^{-M/256}$ and the
same endpoint error bound in §2. Then (1) follows, for
$j=1,2,3$ at the same ratio. Homogeneity gives
$p(ja,jb)=jp(a,b)$. Restoring the scalar in the Hamiltonian, the common
reference energy in all three physical power sums is
$E_*=M^2 e(a,b)$ in the $j=1$ units. The exponential comparison of twists
holds for the three chosen slab lengths by the history estimate with
the fixed multipliers $2,4,6$ of $4\log q$.

`AbelianPotts.TwoTraces.sector` averages the $q$ time twists in each
spatial sector. For $y_i=\exp(M(E_*-E_i))$ in that sector this gives

$$
 \sum_i y_i^j=1+\mathbf1_{\rm zero\ flux}+O_q(e^{-\nu'' M})
 \qquad (j=1,2,3).
$$

The formal implication is `AbelianPotts.exists_critical_levels_of_two_traces`.
In particular $\sum_i y_i(1-y_i)^2$ is exponentially small, and separating
$y_i\ge1/2$ from the others yields the stated multiplicities and a
positive gap to the rest. The cardinality sum is
`AbelianPotts.sum_sector_counts`. The conclusion on even tori is now
`AbelianPotts.exists_critical_spectrum`. There is no
nonabelian analogue of the spin projection in this argument.

## 7. A predicted finite-size displacement with its coefficient (paper argument)

Now fix $a=8\log q$, write $c=a/\lambda$, and vary **only** the
magnetic coefficient. Let $\Delta=e_b'(a,c-)-e_b'(a,c+)\ge1/2$.
The one-sided derivatives exist by concavity. We claim the following
scaling limit of the twist ratio, locally uniformly for real $y$,

$$
 \frac{D_M(a,c+y/M^3)}{U_M(a,c+y/M^3)}
 \ \longrightarrow\ \frac{1}{1+q e^{-\Delta y}}.
 \tag{6}
$$

Here is a separate argument for the coefficient. It is important to
justify the continuation of each local rate to both sides of the
$M^{-3}$ window. A surface estimate on the total energy cannot do this.

Use $s=\log(\beta/c)$ and set $P(s)=p(a,ce^s)$. Let $B_M=\lfloor
\sqrt M\rfloor$ and repeat the local box argument with reference
length $B_M$ replacing $M$ in the cutoff and radius formulas of §2,
while the ambient side stays $M$. The geometric inequalities in
`SpaceTime.phaseBounds_of_mixed` hold for all sufficiently large $M$.
The explicit `HistoryCells.mixedBound` is then
$O_q(M^3 e^{-\nu B_M})$ uniformly for $|s|$ in a small fixed interval.
Indeed the two relevant terms are $M^3(13122v)^{K+1}$ and
$\exp(-M^3/(4000K^2))$ with $K=\lfloor B_M/64\rfloor$.
Apply the bounded comparison to $1-\min(1,Y/T)$ and the time-count
second moment in §4. Taking $T=e^{B_M/128}$ gives an $o(1)$ additive
error per cell relative to the full trace. The same holds for the
ordinary estimate (5) at any fixed coupling in the open stable phase
on a reference torus $N$ sufficiently large.

Let $F_m(s),W_m(s)$ denote the free and wired box means of the local
closed time count at mesh $m$ and the new radius. Both are Lipschitz
in $s$ with constant $C_q B_M^3$ independent of $m$. In fact the
derivative is the covariance of the count with the total number of
closed time bonds in the box. There are $O(B_M^3m)$ time bonds in
the box, so the two-insertion bound in §4 gives a second moment
$O_q(B_M^6)$ for their total closed count. Cauchy–Schwarz gives the
claimed constant. This works also at the wired boundary.

To identify $F_m(0)$ choose $h_M\in[M^{-2},2M^{-2}]$ at which
$P$ is differentiable. $P$ is convex, being a pointwise limit of
log sums of exponentials divided by volume. Thus such points exist
and $P'(h_M)\to P'(0+)$. For each **fixed** $M$ the ordinary log
derivative on side $N$ tends to $P'(h_M)$ as $N\to\infty$ by convex
secant bounds. Compare to the same free box at $h_M$ using (5)
and §4, first taking the mesh limit for fixed $M,N$ and then
$N\to\infty$. The threshold in $N$ may depend on $h_M$.
Consequently

$$
 \limsup_{m\to\infty}|F_m(0)-P'(h_M)|
 \le C_q B_M^3 h_M+O_q(e^{-\nu B_M})=o(1).
$$

For this use of (5) the electric coefficient is fixed. At each
$h_M>0$ the same tilt proof of §3 applies with
$\beta=ce^{h_M}>c$, and similarly on the left. Choose a negative
differentiability point of magnitude between $M^{-2}$ and $2M^{-2}$
for the wired estimate. It follows that $W_m(0)$ approaches $P'(0-)$
in the same iterated sense. The Lipschitz estimate extends both
conclusions uniformly to $|s|\le C/M^3$.

Write $u=M^3s$ and divide both contributions by $e^{M^3P(0)}$,
calling the resulting functions $d_M(u),a_M(u)$. They are bounded
on compact $u$ intervals by (1), positivity, and the bound of one
on the magnetic derivative of the full per-cell log trace in the
original magnetic coefficient. By the time-count derivative argument
in §5, using the restricted local comparison and the uniform bounds just
proved, their equations on each such interval are

$$
 d_M'=P'(0+)d_M+o(1),\qquad a_M'=P'(0-)a_M+o(1).
$$

Multiplying by the respective integrating factors and using (1) at zero
gives limits $e^{uP'(0+)}$ and $q e^{uP'(0-)}$.
Since $P'(0+)-P'(0-)=c\Delta$ and
$M^3\log(1+y/(cM^3))\to y/c$, this proves (6) subject to the paper
steps. By strict monotonicity and bracketing the target height from
either side, every fixed $0<x<1$ has

$$
 M^3(b_x-c)\ \longrightarrow\
 \frac{\log(qx/(1-x))}{\Delta}.
$$

In particular the median is displaced towards larger magnetic
coupling, the balanced crossing has zero leading displacement, and
the quartile width has coefficient $2\log 3/\Delta$. These are
thermal quantiles. No identification with a point of minimum
Hamiltonian gap is asserted.


## 8. Reproduction and limits of verification

The focused `lake build` of all eleven modules changed below `LGTLean/`
passed on Lean `v4.37.0-rc2` (19,460 jobs). The two entry points are

```sh
lake build LGTLean.Examples.CriticalBoundaries LGTLean.Net.PhaseMagnetic
```

Save the following as a temporary Lean file and run `lake env lean` on
it. The audit returned only `propext`, `Classical.choice`, and `Quot.sound`
for these 16 results. It checks the formal implications and the named
auxiliary results. For the final theorem use the [full audit](critical_spectrum.md#6-reproduce).

```lean
import LGTLean.Examples.CriticalBoundaries
import LGTLean.Net.PhaseMagnetic

#print axioms LGT.HistoryCells.eventually_trace_le_on
#print axioms LGT.HistoryCells.eventually_control_on
#print axioms LGT.AbelianPotts.phaseMeans_on
#print axioms LGT.SpaceTime.exists_trace_coefficient
#print axioms LGT.SpaceTime.ReferenceRate.slope
#print axioms LGT.SpaceTime.hasDerivAt_normalizedPhase
#print axioms LGT.SpaceTime.normalizedPhase_deriv
#print axioms LGT.PhaseComparison.Bounds.total_le
#print axioms LGT.PhaseComparison.at_corner
#print axioms LGT.SpaceTime.bulkPhase_at_corner
#print axioms LGT.AbelianPotts.twoTraces_of_boundaries
#print axioms LGT.AbelianPotts.eventually_twoTraces_of_boundaries
#print axioms LGT.AbelianPotts.exists_critical_levels_of_two_traces
#print axioms LGT.RandomCluster.mean_closedCount_sq_le
#print axioms LGT.SpaceTime.meshWeight_exp_time
#print axioms LGT.SpaceTime.tendsto_timeMoment
```

Three exact checks follow. In the first example, with three time bonds
around one site, a nonidentity time twist excludes precisely the all-open
cycle. The derivative of the total trace with respect to the logarithm
of the magnetic coefficient is the unnormalized first moment.
The second example checks the absorption constant. The last checks the
arithmetic of (6), without assuming any small group meets the theorem's
large-order hypotheses.

```python
from fractions import Fraction as F
from math import comb
# Three time bonds in a ring. q=2, beta=1, no spatial coupling.
w = [F(comb(3, j)*6**j*2**max(3-j, 1), 6**3) for j in range(4)]
assert sum(w) == 1+F(4,3)**3 and sum(w[:-1]) == F(37,27)
assert sum((3-j)*v for j,v in enumerate(w)) == F(16,9)
assert sum((3-j)**2*v for j,v in enumerate(w))/sum(w) == F(72,91) < 2
# Exact absorption at the limiting allowed length.
q, delta, length = 5, F(1,4), 2
assert (q+3)/(1-delta*length) == 16 <= 4*(q+1)
# Predicted profile as a function of v = exp(-Delta*y).
profile = lambda v: 1/(1+q*v)
assert [profile(v) for v in [F(1), F(3,q), F(1,q), F(1,3*q)]] == [
    F(1,q+1), F(1,4), F(1,2), F(3,4)]
```
