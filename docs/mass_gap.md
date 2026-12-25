# Gap theorems: targets, sketches, literature

Written 2026-12-23 for Stages 11–15 of [`plan.md`](plan.md). What is
formalized is listed in section 5 of the plan: section 2 for finite groups and,
as Stage 16, section 3 except for finite nonabelian groups. Section 6 is formalized. The sketches
are not refereed proofs.

## 1. Position

Reported by others, and not checked here beyond the sources named. The entries `hexagon:` are
preprints on hexagonmath.org, of which the abstract pages were read on 2026-12-24; none is refereed:

| Statement | Source | Hypotheses left |
|---|---|---|
| Existence of a four-dimensional continuum Yang–Mills theory, in Lean; no mass gap | OpenAI, October–November 2026, with an assessment by the Yang–Mills group. Known here from the index of delphi.science and secondary reports; code and assessment not read | not checked |
| "One averaged estimate in a single cube" gives the gap of every continuum limit in 4D | Bhattacharjee et al., hexagon:2610.00341v7 (abstract) | that estimate, and the existence of a nontrivial continuum limit |
| 3D `SU(2)`, Wilson action, `0 ≤ β ≤ 1.80`: transfer-matrix gap uniform in the volume | Francescato, hexagon:2612.00919v3 | stated arithmetic and implementation hypotheses of a computer certificate; "no human has yet reviewed it" |
| `SU(2)` plaquette ladder, Kogut–Susskind, bounded range of couplings | Strinz, hexagon:2611.01036v1 | physical realization and cutoff limit are "paper arguments"; by its own statement not checked by any human |
| 2D `SU(N)` log-Sobolev inequality at every `β`, uniform in the volume; not `U(1)` | Piazza–Shen, arXiv:2610.35286v1, Theorem 1.1, Remark 1.2 | none |
| 3D gap with one coupling arbitrary and the others small | Shen, arXiv:2611.39042v1, Theorem 1.1 | none |
| 4D `ℤ₂`, `tanh β ≤ 0.206`: relaxation gap of the heat-bath generator, at least `1/2500`; not the gap of the transfer matrix | "Whetstone Math", hexagon:2612.05612v1 | computer algebra |

The four-dimensional reductions are crowded and conditional. The Hamiltonian
side is less so. This library aims at theorems that are **unconditional, stated
once in general form, and usable by others without adopting our gauge theory**:

- the general statement (two-region estimate, stability of product ground
  states, purity doubling) lives in QICLean and mentions no gauge field;
- constants are explicit, and uniform in volume, truncation and, where
  possible, the group;
- a hypothesis is never hidden in a structure or a certificate; a conditional
  theorem displays its open hypothesis in its signature and its name.

## 2. Stage 11: a gap at every coupling in two space dimensions

### 2.1 Model

Let `G` be a finite group, `Λ` a rectangle of the square lattice, and
`μ_β(U) ∝ Π_p w(U_p)` with `w = exp(β Re χ)`, normalized to mean one. Let `E_e` be
the conditional expectation given all links other than `e`, and
`H_β = Σ_e (1 − E_e)` on `L²(μ_β)`. Conjugation by `√μ_β` makes it a local
Hamiltonian on `L²(G^E)`:

- a frustration-free sum of projections, commuting with gauge transformations;
- its ground state is `√μ_β`;
- at `β = 0` it is the electric term that gives every nontrivial irreducible
  representation energy one.

For a compact Lie group the analogue is `Σ_e ∇_e* ∇_e`, which after conjugation is

    −Δ + ½ ΔS + ¼ |∇S|²,   μ_β ∝ e^S.

For the Wilson action of `SU(N)`, `ΔS = −c S` with `c > 0`, so the first two terms are a
Kogut–Susskind Hamiltonian and the third is of second order in `β`. **This is a different
Hamiltonian from Kogut–Susskind** beyond first order in `β`, and it is not
expected to have the same continuum limit without an argument.

**Theorem** (formalized). For every finite `G` and every `β` there is `γ > 0` such that the gap
of `H_β` is at least `γ` on the `L₁ × L₂` torus for all `L₁, L₂ ≥ 2`, and for the links inside
every rectangle, whatever the configuration on its boundary. `LGT.exists_forall_isGapped_torus`
(`LGTLean/Gauge/TorusHeatBathGap.lean`), `LGT.exists_forall_hasHeatBathGap_region`
(`LGTLean/Gauge/PlanarHeatBathGap.lean`). The weight is any positive class function. The proof gives
`γ` as an explicit but very small number; no attempt was made to improve it.

For `SU(N)` a gap at every `β`, uniform on tori, follows from Piazza–Shen: a log-Sobolev inequality
implies a Poincaré inequality, which is the gap of `Σ_e ∇_e* ∇_e`. Pei (doi:10.5281/zenodo.24122261,
November 2026, not refereed) states the log-Sobolev inequality on the torus for every compact
connected group, `U(1)` and `U(N)` included, and every positive class function. The extension of
the theorem above to compact connected groups would therefore be new for the heat bath and for
rectangles with a boundary condition only. For finite groups the closest result known to us is
Lucia, Pérez-García and Pérez-Hernández, arXiv:2107.01628, Theorem 1.1: a gap uniform in the volume
at every temperature for the Davies generator of the quantum double model on the torus, by the same
decomposition into overlapping rectangles. The weight of a plaquette there is a constant plus a
multiple of the delta function at the identity. The proof below does not use curvature.

### 2.2 Two-region estimate

Write `E_A` for the conditional expectation given the links outside `A`. Let `A`
and `B` overlap in a strip of `ℓ` plaquettes. Then `‖E_A E_B − E_{A∪B}‖ ≤ δ(ℓ)` with
`δ(ℓ) → 0` exponentially, uniformly in the rest of `A` and `B` and in the frozen links.

Sketch. Integrating the links inside the strip along a spanning tree of the dual
graph convolves the plaquette weights, so the strip contributes
`w^{*ℓ}(holonomy)`. As `w ≥ c > 0`, `‖w^{*ℓ} − 1‖_∞ ≤ C (1 − c)^ℓ =: ε`. Given the
links outside `A ∪ B`, the variables on the two sides of the strip have a joint
density which without this factor is a product, hence differs from the product of its
marginals by a relative error `O(ε)`, whatever the two outer factors are.

One-dimensional form: for `x, u ∈ G` with density proportional to
`w^{*a}(x) w^{*ℓ}(x⁻¹u) w^{*c}(u⁻¹t)`, the maximal correlation of `x` and `u` is
`O(ε)` uniformly in `a`, `c`, `t`. Numerically, the maximum over
`a, c ∈ {1, 2, 4, 16}` and all `t`, with the character minus one for `S₃`:

| Group, `β` | `ℓ = 1` | 2 | 4 | 8 | 16 |
|---|---|---|---|---|---|
| `ℤ₃`, 1 | 0.552 | 0.303 | 0.091 | 0.008 | 0.0001 |
| `S₃`, 1 | 0.676 | 0.451 | 0.196 | 0.034 | 0.0009 |
| `S₃`, 2 | 0.938 | 0.881 | 0.783 | 0.628 | 0.414 |
| `Q₈`, 2 | 0.922 | 0.849 | 0.718 | 0.505 | 0.234 |

### 2.3 From two regions to all volumes

`H_A + H_B ≤ H_{A∪B} + H_{A∩B}`, and the two-region estimate bounds
`(1 − E_A) + (1 − E_B)` below by `(1 − δ)(1 − E_{A∪B})`. Bisect a rectangle at one of
`s_k` disjoint strips and average over them: the constant loses a factor
`(1 − δ_k)/(1 + 1/s_k)` at scale `k`. The proof takes `s_k = 2(k + 2)²` strips of width `k + a`, so
the sides grow like `2^k` and each step loses at most the factor `1 − (k + 2)⁻²`, whose product is
at least `1/2` in each direction. The base case is a rectangle of fixed size: Doeblin's bound,
one link at a time, gives a gap which depends on the number of links and on the extreme values of
`w` only, since a link belongs to at most two plaquettes.

**The torus.** Cut the torus open along the row and the column through a point. The links outside
the cut are the links inside a rectangle, whose boundary is identified, and have a gap by the
above. Two cuts along different rows and columns leave two regions which cover the torus, and their
overlap consists of the links inside four rectangles. The joint weight of the links of the two cuts
is therefore a product of four convolution powers of `w`, between `κ (min w)⁴` and `κ (max w)⁴`
with `κ` depending on the size. By Doeblin's bound `‖E_A E_B − E_{A∪B}‖ ≤ 1 − (min w / max w)⁸`,
uniformly in the size, and one more step gives the gap of the torus.

Where the steps are: convolution powers in `LGTLean/Net/ConvolutionPower.lean`; the two-region
estimate for a weight in `ConditionalProjection.lean` and `OverlapMixing.lean`, with the error
`ε(1 + ε)/(1 − ε)` if `ε` bounds `|w^{*N} − 1|`; heat baths and the bisection in `HeatBath.lean`;
the integration over a rectangle in `LGTLean/Gauge/RectangleIntegration.lean`; rectangles in an
arbitrary system in `PlanarChart.lean`. For two rectangles side by side `N` is the number of
plaquettes of the overlap, so `δ` is exponentially small in the area of the overlap. The left side
of the overlap is dynamic in the first rectangle only and the right side in the second only; its
top and bottom are frozen. Hence partly dynamic boundary links do not obstruct the estimate.

Not done: compact groups; the dependence of `γ` on `β`; decay of correlations from the gap.

## 3. Stage 12: strong coupling

**Target.** For finite `G`, truncated `U(1)` and truncated `SU(2)`, in any
dimension `d`, there are `g₀, c > 0` depending on `d` and `G` only, such that for
`g > g₀` the pure Kogut–Susskind Hamiltonian has a unique ground state and a gap
at least `c g²` on every finite periodic lattice and at every truncation.

`H_E` is a sum of single-link terms with a product ground state; the magnetic
term is bounded, of finite range, and of relative size `g⁻⁴`; truncation is a
compression and does not increase its norm. The general stability theorem with
constants independent of the local dimension is formalized
(`LGTLean/Reduction/ProductVacuum/`), and with it the target for `ℤ_N`, truncated
`U(1)`, truncated `SU(2)`, and `SU(N)`, `U(N)` without truncation, and for `SU(N)` with massive
staggered fermions (Stage 16 of `plan.md`). Finite nonabelian groups are left.
The result is known on paper in closely related forms (Osterwalder–Seiler for the
Euclidean theory, Yarotsky for perturbed classical lattice systems).

`QICLean/ManyBody/Hamiltonian/GroundPerturbation.lean` did not suffice: it uses
the norm of the whole perturbation, which grows with the volume.

## 4. Lattices of three and four space-time dimensions

Dimensions here count time: the Kogut–Susskind Hamiltonian in `d` space
dimensions belongs to the Euclidean lattice of dimension `n = d + 1`. Stage 12 is
stated for every `d`, so it already contains the Hamiltonian theories of
dimension three and four. The Euclidean lattices are Stage 14, in this order.

**4.1 Decay of correlations in every dimension, unconditional.** Shen,
arXiv:2611.39042v1, Theorems 1.1 and 1.2: exponential decay of plaquette
correlations, uniform in the box, when

- `n = 3`: `β₁₂` is arbitrary, `β₁₃` and `β₂₃` are small;
- `n = 4`: `β₁₂` and `β₃₄` are arbitrary, the other four are small;
- in general the couplings of `⌊n/2⌋` disjoint pairs of directions are arbitrary.

Taking all couplings small gives the isotropic strong-coupling statement. The
source treats `SU(N)`. The proof takes two replicas, marks the plaquettes of small
coupling, integrates every layer along a dual tree and counts chains of boxes;
it appears to use only invariance of the Haar measure and bounds on the weight.

*Target:* the theorem for every finite group, where every integral is a finite
sum, with the source's hypotheses otherwise and explicit constants; then for
every compact group, which contains the source. The dual-tree integration is shared
with Stage 11. The finite-group theorem is not the source's and is not
presented as such.

*Points to settle:* whether the argument holds verbatim for a finite group and a
general real class function; the constants. The source's
`D_n = 2(16 C(n,2))² (3ⁿ C(n,2))²` is about `4 × 10⁹` at `n = 4`, so the allowed
small couplings are tiny; a better count is a result in itself.

**4.2 From decay to a gap of the transfer matrix.** Reflection positivity, the
transfer matrix of the Wilson action, and the implication from uniform
decay on a dense set of observables. Only this makes 4.1 a mass gap in the
Hamiltonian sense.

**4.3 Finite-size criterion.** Purity doubling for an arbitrary positive
transfer operator, then for the lattice in dimension three and four. The criterion
is a theorem; the seed, one inequality on one finite box, is its hypothesis.

**4.4 Seeds.** For a finite group a seed is a finite computation. Start with
`ℤ₂` and small nonabelian groups in dimension three, with a certificate checked by the kernel
(`native_decide` is not allowed). A seed for `SU(2)` in dimension three beyond
strong coupling would replace the computer hypotheses of
hexagon:2612.00919 by a proof; its size is not estimated.

**What does not extend.** Section 2 is special to two space dimensions: in
higher dimension, integrating the interior of a region leaves
nonlocal products of loops, not a convolution. A gap at every `β` for every finite
group is also not to be expected there, since `ℤ₂` gauge theory in
dimension three has a phase transition. For `SU(2)` the lattice gap in dimension
three and four at every `β` is open.

## 5. Stages 13–15

- **13.** On a finite lattice the self-adjoint Hamiltonian on the gauge-invariant
  square integrable functions, its discrete spectrum and its evolution are done
  (Stage 16), and so are the limit of the truncated spectra and the infinite-volume vacuum at strong coupling with its dynamics and a gap in the spectrum of its self-adjoint Hamiltonian. The min–max values already formalized for `ℤ_N → U(1)` are the
  model for removing a truncation.
- **14.** Purity doubling: with `p_r` the normalized eigenvalues of a power of a
  positive transfer matrix, `Σ p_r² = Z(2n)/Z(n)²`; a purity near one at one size
  propagates to all larger sizes. Others have formalized versions of this. We
  state it for an arbitrary positive transfer operator, so that tensor-network transfer
  matrices are instances.
- **15.** Two dimensions with the heat-kernel action. In three and four
  dimensions, only theorems that display their open hypothesis.

## 6. The static potential at every coupling, for groups containing the phases

**Theorem** (formalized). Let the gauge group contain the scalar phases and let `D` be the defining
representation, of dimension `N`. On every finite lattice, for every family of plaquettes and every
`g² > 0`, a static quark at `x` and a static antiquark at `y` satisfy

    E(x, y) ≥ E₀ + (g²/(4N)) Σ_{k<R} 1/A_k

if `R` disjoint cuts with at most `A_k` links separate them; `E` is the infimum of the
Kogut–Susskind energy over the gauge-invariant states, without truncation.
`LGT.YangMills.groundEnergy_add_sum_cut_le_quarkPair`
(`LGTLean/Models/YangMills/CoulombLowerBound.lean`), and for general static charges
`LGT.YangMills.groundEnergy_add_coulomb_le`. With `A_k = 2d(2k+1)^{d−1}` for the cubes around `x`
(`LGTLean/Models/YangMills/PlanarConfinement.lean`):

| Lattice | Lower bound for the potential |
|---|---|
| `d = 1` | `(g²/(8N)) R` |
| torus of fixed width `W` | `(g²/(8NW)) R` |
| `d = 2` | `(g²/(32N)) log(2R + 1)` |
| `d ≥ 3` | `(g²/(8Nd)) Σ_{k<R} (2k+1)^{−(d−1)}`, bounded in `R` |

Proof. For a gauge-invariant state `ψ` with charges, `|ψ|` is a state without charges, with the same
magnetic energy. Its electric energy is smaller by at least the energy of the current of the phase
of `ψ` (diamagnetic inequality). The part of the current along the scalar generator obeys the Gauss
law, so its energy is at least the Coulomb energy (Thomson), which the cuts bound from below
(Nash-Williams).

**What is known.** For the Euclidean theory the logarithmic bound in three dimensions is classical:
Glimm and Jaffe, Phys. Lett. B 66 (1977) 67, for `U(1)`, and Fröhlich, Phys. Lett. B 83 (1979) 195,
Corollary 2; a short proof is Chatterjee, arXiv:2602.00436, Theorem 3.1. Stronger statements hold
there: Göpfert and Mack (1982) prove an area law at every coupling for the Villain action, and
Tomar, arXiv:2611.38488, Theorem 1.2 and Corollary 1.3, states it for the Wilson action of `U(1)`
and of the groups containing the scalars, with a Lean proof that we have not checked. We found no
source for the Hamiltonian form, with its constant, for arbitrary graphs and plaquettes; the search
was not exhaustive, and every step is standard.

**What is not proved.** The linear potential expected in `d = 2`; anything for `SU(N)`, whose centre
is finite, so that no component of the electric field is conserved; the continuum limit. For `d ≥ 3`
the bound is no statement of confinement, and none is expected at weak coupling, where `U(1)` has a
Coulomb phase.

## 7. What is not claimed

A lattice gap at fixed coupling is not a gap in the continuum. With asymptotic
freedom the gap in lattice units must vanish like `exp(−const/g²)`, and what is
wanted is a positive limit after division by the lattice spacing. None of
Stage 11, Stage 12 and sections 4 and 6 addresses that.
