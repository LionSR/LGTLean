# Two activation energies for the same lattice measure

For the periodic two-dimensional $U(1)$ Villain measure, conditional
resampling and angular diffusion have different activation energies.
Let $\beta$ tend to infinity and let the number of plaquettes tend to
infinity at any relative speed. Then

$$
\lim \frac{\log \Delta_{\rm jump}}{\beta}=-\frac{\pi^2}{4},
\qquad
\lim \frac{\log \Delta_{\rm angular}}{\beta}=-\frac{\pi^2}{2}.
$$

The result includes fixed physical area, increasing physical area and
thin tori. The same limits hold for the corresponding entropy rates.
The angular test class may be restricted to gauge-invariant functions.
The distinction comes from how winding can change. A single link jump
can reverse two half-angles at once. Continuous motion must pass through
an antipode.

The theorems concern classical reversible relaxation. The gap of the
Kogut–Susskind Hamiltonian, the spectrum of a continuum theory and
convergence of stochastic processes are separate questions. The estimates
give logarithmic asymptotics, with no Eyring–Kramers prefactor.
There is no priority claim.

## What the rates mean

Every link carries Haar probability. The measure $\mu$ has strictly
positive continuous density. Denote conditional expectation given every
other link by $P_e$. Each clock has rate one. The heat-bath gap is the
bottom of the **positive spectrum** of $\sum_e(1-P_e)$ on complex
$L^2(\mu)$, as in [HeatBathL2](../../LGTLean/Net/HeatBathL2.lean).
It is a full-space gap. Dividing by the number of links to count one
random update per unit time can change a joint exponent when volume is
exponential in $\beta$.

The two jump entropy rates are the optimal coefficients multiplying
$\operatorname{Ent}_\mu(F)$ on the left. For $\theta=0$ the right hand
side is the sum of mean conditional entropies. For $\theta=1$ it is
$\sum_e \mu[(F-P_eF)\log F]$. The test densities are positive and
continuous. [HeatBathRates](../../LGTLean/Net/HeatBathRates.lean)
also treats the interpolation for any fixed $\theta\ge 0$.

The angular gap and log-Sobolev rate are the optimal coefficients
multiplying $\operatorname{Var}_\mu(g)$ and
$\operatorname{Ent}_\mu(g^2)$, respectively, against the same form
$\sum_e\mu[(\partial_e g)^2]$. Here $\partial_e$ differentiates in
radians, with no temperature factor. The functions and their angular
derivatives are continuous. See [AngularGradient](../../LGTLean/Net/AngularGradient.lean)
and [VonMises](../../LGTLean/Net/VonMises.lean). No identification
of a closed unbounded diffusion generator is needed.

## Graph statement and fixed volume

Let $n$ vertices carry a background $Q_v\in U(1)$. Each directed link
carries $x_e\in U(1)$. Write

$$
q_v=Q_v\frac{\prod_{e:\,\operatorname{src}(e)=v}x_e}
               {\prod_{e:\,\operatorname{dst}(e)=v}x_e},
\qquad
A(x)=\sum_v f(\arg q_v),\qquad
e^{i\Phi}=\prod_vQ_v,\quad |\Phi|\le\pi.
$$

The graph is finite and connected after forgetting orientations.
Loops and parallel links are allowed. For a periodic rectangle the
vertices are plaquettes and the chosen dual orientation gives the
inverse plaquette holonomy at $Q=1$.
The angular class can be any class containing all continuous observables
of the phases and closed under addition of constants. This includes
the full and gauge-invariant classes on the torus.

Suppose $f$ is an even convex real function on the line. At fixed
$n\ge4$ the limit of $\log(\text{rate})/\beta$ is $-D_m$ where

$$
D_m =
m f(\pi/m)
+ (n-m) f\!\left(\frac{\pi-|\Phi|}{n-m}\right)
- n f\!\left(\frac{2\pi-|\Phi|}{n}\right).
$$

Take $m=2$ for the three jump rates and $m=1$ for both angular rates.
The action need not be smooth and the background need not be trivial.
The weight may differ from $e^{-\beta A}$ by a global normalization
and a factor between $1$ and $e^{o(\beta)}$ uniformly in the configuration.
See `Lattice.tendsto_log_phase_rates_of_scales` in
[PhaseDepth](../../LGTLean/Gauge/PhaseDepth.lean). The proof first
equalizes lifted angles at fixed winding. Changing winding forces a
single phase through the cut or the sum of two adjacent angles across
it. Convexity gives the least cost at this transition. Subtracting the
least cost in the competing winding gives the **excess** in the display.

In [ConvexPhase](../../LGTLean/Net/ConvexPhase.lean) the difference
$D_1-D_2$ lies between $f(\pi)+3f(\pi/3)-4f(\pi/2)$ and
$f(\pi)+f(0)-2f(\pi/2)$, uniformly in $n$ and $\Phi$. Positive
separation follows from strict convexity on $[\pi/3,\pi]$.
The depths converge uniformly in the background to
$m(f(\pi/m)-f(0))-\pi f'_+(0)$. This last assertion is a limit of
finite-volume **depths**. Passing to simultaneous limits of rates
requires extra estimates.

## Joint limit and local perturbations

Assume also $f(0)=f'(0)=0$. Allow a different graph, background and
continuous weight $w$ at each index. Assume

$$
e^{-\beta f(\arg z)}\le w(z)\le B e^{-\beta f(\arg z)},
\qquad
\log B=o(\beta),\qquad \log(1+d)=o(\beta),
$$

where $d$ bounds the maximum degree, counting both ends of loops. The
Gibbs density is proportional to $\prod_v w(q_v)$. The asymmetry of
$w$ is unrestricted within the displayed bounds. As $\beta,n\to\infty$,
the logarithmic rate limits are $-2 f(\pi/2)$ for jumps and $-f(\pi)$
for angular motion. The graph and its background may vary arbitrarily
subject to these hypotheses. On a periodic rectangle $d=4$, including
when either side has length one.

The Lean entry points are `AngleModel.ConvexPhase.tendsto_log_growing_rates`
and `AngleModel.ConvexPhase.tendsto_log_growing_torus_rates` in
[PhaseActivation](../../LGTLean/Examples/PhaseActivation.lean).
They use arbitrary filters. The proof needs no bound on $n/\beta$ or
$\log n/\beta$. A direct comparison using $B^n$ would give neither result.

## Single wells without reflection symmetry

Let $a$ be a continuous nonnegative cost on the circle. Assume every
sublevel set is connected, $a(1)=0$ and
$\left.\frac{d}{dt}a(e^{it})\right|_{t=0}=0$. A flat minimum is allowed.
Keep the graph, angular test class and growth hypotheses above and use
$e^{-\beta a(z)}\le w(z)\le B e^{-\beta a(z)}$. Define
$$
C(t)=\min_{uv=t}\{a(u)+a(v)\},\qquad
J=\max_t C(t),\qquad D=\max_z a(z).
$$
Then $\log(\mathrm{rate})/\beta$ tends to $-J$ for the heat-bath gap
and the two jump entropy rates and to $-D$ for both angular rates.
The limits hold for every joint growth of the graph and inverse
temperature subject to the stated degree and distortion bounds.
See `AngleModel.SingleWell.tendsto_log_growing_rates`
and `AngleModel.SingleWell.tendsto_log_growing_torus_rates` in
[PhaseActivation](../../LGTLean/Examples/PhaseActivation.lean). The
torus statement uses `torusWeight`. Reversing the dual links makes the
divergence exactly the oriented plaquette holonomy.

For the lower bound on rates, the finite-graph argument in
[PhasePair](../../LGTLean/Gauge/PhasePair.lean) already controls the
heights by $J$ and $D$. The other direction needs two branch cuts.
Put the one-phase cut at a maximizer $z$ of $a$ and the product cut
at a maximizer $t$ of $C$. Write $L_z$ and $L_t$ for the corresponding
angle lifts, normalized to vanish at $1$. Whenever $a(p)+a(q)<J$,
$$
L_z(p)+L_z(q)=L_t(pq).
$$
Indeed, the product of the sublevels through $p$ and $q$ is connected,
contains $(1,1)$ and avoids both obstructions. The two continuous lifts
of multiplication agree at $(1,1)$, so uniqueness of lifting gives the
identity. This is `cutAngle_add_of_sublevels` in
[AngularSupports](../../LGTLean/Net/AngularSupports.lean). At positive
slack the one-site lift can be smoothed near its cut while preserving
the identity on all pairs below the reduced threshold. A link update
preserves the product and therefore the test on these pairs. The
derivative bound uses the one-site cut only. If $J=0$ the strict
pair condition is empty.

**Why the cuts differ.** Take $-1\le x\le 1$ and set
$$
a(e^{i\pi x})=\max\{0,\ 2x-1,\ (-3x-1)/2\}.
$$
The endpoints agree and the minimum is the interval $[-1/3,1/2]$.
Here $D=1$ at the antipode, yet $C(-1)=0$ by taking $x=1/2$ twice.
Every product has an equal split with $x\in[-3/7,4/7]$, so $J\le 2/7$.
Conversely, if the cost of two angles $x,y$ is less than $2/7$,
the two affine lower bounds imply $-6/7<x+y<8/7$. Their product cannot
be $e^{8\pi i/7}$. Hence $J=2/7$. These are joint logarithmic limits.
At fixed volume the communication bounds alone need not be sharp.

## Several wells and nonsymmetric actions

For angular dynamics the convex hypothesis can be dropped completely
if the limiting cost has uniform first-order upper supports. For each
$\varepsilon>0$ there must exist $\delta>0$ such that at every $z$ one
can choose a real slope $r$ satisfying
$$
a(ze^{it})\le a(z)+rt+\varepsilon |t| \quad (|t|\le\delta).
$$
This includes every continuously differentiable periodic lift and
finite pointwise minima of such functions. It allows downward corners.
See [AngularSupports](../../LGTLean/Net/AngularSupports.lean).

Let $a_i$ be any continuous costs converging uniformly to $a$.
Use density proportional to $\exp(-\beta_i\sum_v a_i(q_v))$, retaining
the graph, degree, angular test class and joint growth conditions above.
For the angular gap and the angular log-Sobolev rate,
$$
\lim_i \frac{\log \rho_i}{\beta_i}=\min a-\max a .
$$
There is no relation required between the uniform error, volume or
inverse temperature. Neither the location nor the multiplicity of the
extrema is prescribed. See `AngleModel.UpperTangents.tendsto_log_oscillation`
and `AngleModel.UpperTangents.tendsto_log_torus_oscillation`.
On the periodic rectangle the latter uses the chart orientation of
`torusPlaquetteSum` (inverse plaquette holonomy).

For the lower bound, center at any minimum. Set aside a fixed large
number of phases by bringing each to the identity in turn. Share the
compensating rotation among the rest. Either orientation on the circle
works for the endpoint. Choose the one making the sum of linear terms
nonpositive. The total error on the shared sites can be made arbitrarily
small throughout each step. Once prepared, the nearly aligned phases
absorb the product while the remaining sites are returned to the minimum
one by one. At most one moving site needs the full oscillation at a time.
[PhaseOscillation](../../LGTLean/Gauge/PhaseOscillation.lean) proves
this for every connected patch with sufficiently many vertices. The
entropy comparison below then applies. For the upper bound put the cut
of the smooth winding observable at any maximum away from the chosen
minimum. A constant cost permits any other cut. Jumps can skip that
maximum, so this argument alone does not identify their exponent.

## The periodized Gaussian

In these conventions $f(t)=t^2/2$ gives the Manton cost and
$w_\beta(e^{it})=\sum_{j\in\mathbb Z}e^{-\beta(t+2\pi j)^2/2}$ gives
the Villain weight. Pairing the two images with indices $\pm j$ shows
that the ratio to the nearest Gaussian increases with $|t|$ on the
principal interval. Its maximum, at the cut, is in
$[2,2/(1-e^{-4\pi^2\beta})]$ for every $\beta>0$. Thus $B=3$ works
for $\beta\ge 1$, even though the relative error at the cut does not
vanish.

At fixed volume the exact depth is

$$
D_m=\frac{(\pi(n-2m)+m|\Phi|)^2}{2mn(n-m)},\qquad
D_1-D_2=\frac{\pi^2}{4}
-\frac{(\pi-|\Phi|)^2}{2(n-1)(n-2)}\ge\frac{\pi^2}{6}.
$$

See `Villain.ratio_bounds`, `Villain.gap_separation`,
`Villain.tendsto_log_torus_rates` and
`Villain.tendsto_log_growing_torus_rates` in
[VillainActivation](../../LGTLean/Examples/VillainActivation.lean).
The theorem at the top of this note uses the last result.

## Proof and reusable estimates

**At fixed size.** For a continuous action $A$ and a minimizer $z$,
minimize the maximum action on a route from $x$ to $z$, subtract
$A(x)$ and take the supremum over $x$. For `Landscape.depth` the
routes change one coordinate at a time and pay for the endpoints of
each jump. [HeatBathDepth](../../LGTLean/Net/HeatBathDepth.lean)
identifies this depth with the activation energy of the three jump
rates on any nonempty finite product of a nontrivial compact
second-countable Hausdorff spin space with full-support product
probability. Lean also uses a distinguished point of the spin space.
The bounds use continuous localized product integrals, so no atom or
finite partition of the spin space is required.

For `Landscape.continuousDepth` the routes use connected subsets
of strict sublevels. [ContinuousDepth](../../LGTLean/Net/ContinuousDepth.lean)
identifies it with both angular exponents on finite products of circles.
Product von Mises laws centered along a sublevel provide local
references. Overlaps compare their means, and
[MixtureEntropy](../../LGTLean/Net/MixtureEntropy.lean) controls the
entropy of mixing. Smooth tests separate disconnected pieces and can
descend to a phase quotient. The jump depth is always at most the
continuous depth. [ActivationStability](../../LGTLean/Net/ActivationStability.lean)
transfers both calculations under uniform convergence of the rescaled
log density up to an additive shift. Constants in this step can depend
on dimension.

**Uniform lower bounds on the rates.** Choose a width $k\ge4$ before
the graph or coupling. Suppose $2k f(t)\le s$ for $|t|\le2\pi/k$.
Put $N=28k+6$. For fixed $\eta>0$, the inverse tensorization and
inverse angular log-Sobolev constants on graphs with $n\ge k$ satisfy

$$
C_{m}\le C(k,f,\eta)\,(1+d)^2 B^{46k+6}
\exp\!\left(\beta\left[D_m(N,\pi)+\eta+9s\right]\right).
$$

Here $D_m(N,\pi)$ uses the vertex cap and worst background in the
fixed-size formula. This is `Lattice.phase_relaxation` in
[PhaseRelaxation](../../LGTLean/Gauge/PhaseRelaxation.lean). Since
$f(t)=o(|t|)$ near zero, $s$ can be made arbitrarily small. The
argument separates the two uses of $k$.

1. [SpanningOrder](../../LGTLean/Gauge/SpanningOrder.lean) orders
   all vertices so consecutive pairs have routes of length at most
   three, using each physical link at most twice. This is a routing
   consequence of [Sekanina's graph ordering](https://doi.org/10.4153/CMB-1971-037-7).
   [Balogh, Clemen and Dumitrescu, Lemma 2.2](https://doi.org/10.1007/s00453-024-01257-w)
   also give the tree edge counts. [PhaseRouting](../../LGTLean/Gauge/PhaseRouting.lean)
   adds a virtual chain along this order. Its coordinates push forward
   by the routed flows. Integrating the chain leaves a flat marginal on
   the original coordinates.
2. [PhaseBlocks](../../LGTLean/Gauge/PhaseBlocks.lean) partitions the
   chain into groups of size $k$ to $2k$. Internal averaging replaces
   each group by an effective weight of oscillation ratio bounded by
   $C(k)B^{2k}e^{\beta s}$. To see why, spread the prescribed product
   over the group and integrate on a small neighborhood of that
   filling. The product may be arbitrary. [EntropyMoments](../../LGTLean/Net/EntropyMoments.lean)
   bounds the total marginal entropy error using product moments of
   changes of density. [BlockEntropy](../../LGTLean/Net/BlockEntropy.lean)
   lifts the resulting factorization to overlapping sets of bounded size.
3. The projected sets lie in connected patches with at most $N$ vertices
   and $3(4k+1)$ links. [HeatBathSlice](../../LGTLean/Net/HeatBathSlice.lean)
   and [PhasePatch](../../LGTLean/Gauge/PhasePatch.lean) use compactness
   for each finite shape. Exterior fields change only the background and
   a common multiplicative factor on a patch. The graph-wide loss from
   the local perturbations is polynomial in $B$ with a power depending
   on $k$. Comparing all vertices at once would cost $B^n$.

**Uniform upper bounds on the rates.** A smoothed winding test can
change under a link jump only if two incident phases together cross
the cut on at least one side of the jump. Its angular derivative is
supported near the antipode. To control the variance, use disjoint
sets of $k$ vertices. On each one, two fillings of small cost with the
same product differ by a turn. Compactness gives finitely many choices
of translations covering all configurations. The orthogonality estimate
in [TranslationVariance](../../LGTLean/Net/TranslationVariance.lean)
sums their contributions over disjoint sets. This recovers a factor of
volume in the variance and leaves only $|E|/n$ from summing link costs.
[PhaseCover](../../LGTLean/Gauge/PhaseCover.lean) and
`PairBarrier.uniform_upper_scaled` require just a continuous nonnegative
cost vanishing to first order at the identity and a lower bound on the
cost of a pair at the cut.

## Relation to earlier work

* [Holley, Kusuoka and Stroock, (1.4) and Theorem 1.14](https://doi.org/10.1016/0022-1236(89)90023-2)
  give a communication-height formula with polynomial corrections for
  a smooth diffusion on a fixed compact manifold. With $\min A=0$ their
  two-point height gives the same depth by concatenation through a
  minimizer. The Lean angular proof accepts continuous actions on tori,
  including the corner of the squared geodesic distance described under
  [Manton in Section 2](https://doi.org/10.1002/cpa.70043).
* [Piazza and Shen, arXiv:2610.35286v1](https://arxiv.org/abs/2610.35286v1),
  `thm:main`, lines 225–232, treat the $SU(N)$ Wilson gradient
  log-Sobolev inequality. [Pei, Theorem 1.1 and Remark 1.5](https://peabrane.github.io/files/papers/24122262.pdf)
  treats positive $C^1$ central weights for compact connected Lie groups
  at each coupling. The approximate tensorization for conditional
  resampling and the distinction between the two low-temperature
  exponents are separate issues.
* [Eriksson's December 9 preprint, Theorem 1.4(c)](https://airr.science/papers/ARR-2026-6T90JZ8PJY9MCVF1/ARR-2026-6T90JZ8PJY9MCVF1-v1.pdf)
  already states a winding upper bound on the gauge-invariant angular
  gap at heat-kernel time $1/(2\beta)$ on square tori with fixed
  $L^2/\beta$. It has the same $\pi^2/2$ barrier and a more explicit
  upper prefactor there. In comparing conventions we identify the
  periodized Gaussian with the circle heat kernel up to normalization
  by Poisson summation. The Lean theorem uses the Gaussian series
  directly. It gives matching logarithmic lower bounds, allows
  arbitrary joint growth and distinguishes conditional resampling.
* For the related cosine action,
  [Eriksson, Theorems 1.2–1.3 and Corollary 1.4](https://airr.science/papers/ARR-2026-2N1M46ZTAB8CP9D1/ARR-2026-2N1M46ZTAB8CP9D1-v1.pdf)
  states bounds on the worst-volume Wilson log-Sobolev constant.
  [Cohen's record](https://zenodo.org/records/25627351) also reports
  a $U(1)$ gap upper bound for a range of volumes. For the periodic
  rotor chain, [Caputo, Ott and Shapira, arXiv:2407.12610v1](https://arxiv.org/abs/2407.12610v1),
  lines 451–469 and 492–506, use a form with a factor $1/\beta$.
  [Berglund, Medvedev and Simpson, arXiv:2412.15136v2](https://arxiv.org/abs/2412.15136v2),
  lines 1742–1759, already give the cosine saddle height difference
  at winding one after rescaling. Their Theorem 5.4 concerns hitting
  times. The cosine interaction is outside the convex-lift hypothesis
  here. See the separate fixed-volume argument in
  [CircleDepth](../../LGTLean/Gauge/CircleDepth.lean).

These are comparisons of statements and normalizations. The proofs in
the cited papers are external to the Lean development. In particular,
the original sources do not supply assumptions for the Lean theorems.

## Reproduction

Run `lake build +LGTLean`. The following is a short consumer for
`lake env lean --stdin` from the repository root.

```lean
import LGTLean
#print axioms LGT.Lattice.tendsto_log_phase_rates_of_scales
#print axioms LGT.Lattice.uniform_phase_relaxation
#print axioms LGT.AngleModel.ConvexPhase.tendsto_log_growing_rates
#print axioms LGT.Villain.tendsto_log_growing_torus_rates
#print axioms LGT.AngleModel.UpperTangents.tendsto_log_torus_oscillation
#print axioms LGT.AngleModel.SingleWell.tendsto_log_growing_torus_rates
```

These declarations use `propext`, `Classical.choice` and `Quot.sound`.
OpenAI Codex (GPT-6, task labeled GPT-6.3-Astra) developed and checked
the proofs and wrote this note.
