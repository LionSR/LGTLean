# Gap theorems: targets, sketches, literature

Written 2026-12-23 for Stages 11–15 of [`plan.md`](plan.md). What is
formalized is listed in section 5 of the plan: the first steps of section 2 and,
as Stage 16, section 3 except for finite nonabelian groups. The sketches are not refereed proofs.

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

**Target.** For every finite `G` and every `β` there is `γ > 0` such that the gap
of `H_β` is at least `γ` on every rectangle.

For `SU(N)` a gap at every `β`, uniform on tori, follows from Piazza–Shen: a log-Sobolev inequality
implies a Poincaré inequality, which is the gap of `Σ_e ∇_e* ∇_e`. The sketch
below is independent of curvature and so also applies to finite groups and `U(1)`.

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
`(1 − δ_k)/(1 + 1/s_k)` at scale `k`. With `s_k` growing like `k²` and strips of
width exponential in `k` the product converges. The base case is a
finite rectangle with finitely many frozen boundaries.

Steps (1) and (2) below are done, in `LGTLean/Net/ConvolutionPower.lean` and
`ConditionalProjection.lean`, and so is (3) for an overlap which is a single chain of links in the
group, with arbitrary factors on its two sides (`ChainMixing.lean`,
`exists_forall_norm_condProj_chain_le`). With `ε` the bound on `|w^{*ℓ} − 1|` the error of the
two-region estimate is `ε(1 + ε)/(1 − ε)`. The reduction of a strip of the square lattice to a
chain is open.

QICLean has the operator step,
`forall_hasEigenvalue_of_two_ground_projection_bounds`
(`ManyBody/Hamiltonian/Martingale/AbstractCriterion.lean`).

Steps: (1) convolution powers on a finite group; (2) the two-region estimate as a
statement about a density on `X × Y × Z`, in QICLean; (3) integration over a strip;
(4) the bisection, in QICLean for a general family of regions; (5) the theorem.

Points to settle: the holonomy of a strip whose boundary links are partly
dynamic; whether the unweighted Knabe route is shorter for a chain.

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
  (Stage 16). Left: the limit of the truncated spectra and infinite volume. The min–max values already formalized for `ℤ_N → U(1)` are the
  model for removing a truncation.
- **14.** Purity doubling: with `p_r` the normalized eigenvalues of a power of a
  positive transfer matrix, `Σ p_r² = Z(2n)/Z(n)²`; a purity near one at one size
  propagates to all larger sizes. Others have formalized versions of this. We
  state it for an arbitrary positive transfer operator, so that tensor-network transfer
  matrices are instances.
- **15.** Two dimensions with the heat-kernel action. In three and four
  dimensions, only theorems that display their open hypothesis.

## 6. What is not claimed

A lattice gap at fixed coupling is not a gap in the continuum. With asymptotic
freedom the gap in lattice units must vanish like `exp(−const/g²)`, and what is
wanted is a positive limit after division by the lattice spacing. None of
Stage 11, Stage 12 and section 4 addresses that.
