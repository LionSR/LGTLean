# Gap, entanglement and confinement in the plane

**Status, 2026-12-25.** A paper note, unrefereed; nothing here is in Lean unless a declaration is named.
In Lean: the lemma of section 2, `LGT.YangMills.IsLinkBasis.norm_inner_centerLine_le`, for a compact matrix group and any finite lattice, without a cutoff.
The setting is the pure Kogut–Susskind theory of a compact matrix group `G` with a nontrivial centre on a
planar lattice, without a cutoff. `Ω` is the normalized gauge-invariant ground state. The question: does a gap
together with the absence of a topological term in the entropy imply confinement?

## Answer

1. **Deconfinement forces a topological term, in the ground state itself** (section 2). If a state with static
   charges looks like `Ω` on the two halves `AB` and `BC` of an annulus, then the 't Hooft line through `A` has
   no correlation with anything in `B`, and `I(A:C|B) ≥ log N` in `Ω`. No gap and no energy enters. The proof is a
   few lines, the error terms do not depend on the dimension of the link spaces.
2. Conversely, **without a topological term every charged state differs from `Ω` by a fixed amount in every
   annulus around the charge** (section 3). This is confinement as a statement on states.
3. **Confinement as a statement on energies does not follow from the gap by any argument known to me.** The gap controls
   the distance to `Ω` once, not separately in many regions. What is missing is a stability hypothesis,
   stated in section 4. With it the energy of a pair grows at least like the number of disjoint annuli.
4. **The winding Wilson loops on the torus decay** under a uniform gap above a unique ground state (section 5).
   This is weaker than an area law, and a deconfined theory does not satisfy the hypothesis.

## 1. The centre operators

Let `z` be in the centre of `G`, `S` a set of vertices and `T_S(z)` the gauge transformation by `z` at the
vertices of `S`. A link with both ends in `S` is not changed, since `z g z⁻¹ = g`. So `T_S(z)` is the
product of the translations by `z` or `z⁻¹` of the links with one end in `S`: an operator on the dual curve around `S`. It is a product over
links, so for any division of these links into three sets

`T_S(z) = T_A T_B T_C`, three commuting unitaries on `A`, `B` and `C`.

- `T_S(z) Ω = Ω`, by the Gauss law.
- If `ψ` has a static charge at a vertex of `S` on which `z` acts by the number `ω`, and no other charge in `S`,
  then `T_S(z) ψ = ω ψ` with a suitable orientation. The same holds with dynamical matter on which the centre acts trivially.

## 2. A deconfined charge forces a topological term

Let `A`, `B`, `C` divide an annulus that contains the links of the dual curve; `B` has two components and separates
`A` from `C`.

**Lemma** (in Lean, `LGT.YangMills.IsLinkBasis.norm_inner_centerLine_le`, with the differences of the expectation values of all operators of norm at most one as `δ_AB` and `δ_BC`). Let `δ_AB` and `δ_BC` be the trace norms of the differences of the states of `ψ` and `Ω` on `AB`
and on `BC`. Then for every operator `O` on `B` with `‖O‖ ≤ 1`

`|1 - ω| · |⟨Ω, O T_A Ω⟩| ≤ δ_AB + δ_BC`.

*Proof.* Let `F = (T_B T_C)⁻¹`, an operator on `BC`. Then `T_A Ω = F Ω` and `T_A ψ = ω F ψ`. With `x = ⟨Ω, O T_A Ω⟩ = ⟨Ω, O F Ω⟩`,
`y' = ⟨ψ, O F ψ⟩` and `y = ⟨ψ, O T_A ψ⟩ = ω y'`:

`(1 - ω) x = (x - y) - ω (x - y')`, `|x - y| ≤ δ_AB`, `|x - y'| ≤ δ_BC`. ∎

So an open 't Hooft line has expectation value zero however its ends are dressed in `B`: the centre flux through `A` is not
determined by `B`.

**Proposition.** Let `z` have order `N`, and suppose that for every `k = 1, …, N - 1` there is a state with a static charge in the hole
with `ω_k^k ≠ 1` that has the same states as `Ω` on `AB` and `BC` (for `N` prime one charge on which `z` acts nontrivially is enough).
If the entropies are finite, then `I(A:C|B) ≥ log N` in `Ω`.

*Proof.* Let `X_A`, `X_C` be the results of the measurements of the eigenvalues of `T_A` and `T_C`. They are functions of operators in `A` and `C`,
so `I(A:C|B) ≥ I(X_A:X_C|B)`, by the monotonicity of the conditional mutual information (strong
subadditivity). In `Ω` the product of the eigenvalues of `T_A`, `T_B`, `T_C` is one, so given `X_A` and `X_C` the state of `B` is
supported in one eigenspace of `T_B`, and `X_C` can be read off from `X_A` and `B` without a disturbance. Hence `S(X_A X_C B) = S(X_A B)` and

`I(X_A:X_C|B) = S(X_A B) + S(X_C B) - S(B) - S(X_A X_C B) = S(X_C B) - S(B)`.

The lemma, for `C` in place of `A` and the powers `T_C^k`, says that `X_C` is uniformly distributed and
independent of `B`. So the right side is `log N`. ∎

With errors, `X_C B` is within `ε = Σ_{k≠0} (δ_AB + δ_BC)/|1 - ω_k^k|` of the product in trace norm. The continuity of the entropy of a
variable with `N` values, conditioned on any system, gives `I(A:C|B) ≥ log N - f_N(ε)` with `f_N(ε) → 0`, independent of the dimensions
of the links. In finite dimension (a finite group) this is complete; for a compact group the conditional entropies have to be defined by relative entropies first.

**What this adds to the known argument.** For the mixture of the sectors, orthogonality on `ABC` and equality on `AB` and `BC` give only a bound for
an *average* of `I(A:C|B)` over the sectors (arXiv:2408.04592v2, `eq:paIa`). There the bound for `Ω` itself uses
a further assumption on fusion, `eq:fusionassump`. The first form of the present sketch, "strong subadditivity for the mixture of `ψ` and `Ω` gives
`I ≥ log 2` in `Ω`", has the same gap: with two sectors it gives `I_Ω + I_ψ ≥ 2 log 2`. In a gauge theory the factorization of
`T_S(z)` replaces the assumption. The statement is close to known ones (section 6), and no novelty is claimed.

The bound is half of what one expects in the deconfined phase of the `ℤ₂` theory, `2 log 2`: only the electric charges are used,
and the magnetic excitations are not.

## 3. The converse: a charge is visible in every annulus

**Corollary.** If `I(A:C|B) ≤ log N - η` in `Ω`, `η > 0`, then there is `c(η, N) > 0` such that for some `k` *every* state with a charge
`ω_k`, `ω_k^k ≠ 1`, in the hole and none in the annulus satisfies `δ_AB + δ_BC ≥ c |1 - ω_k^k|`. For `N` prime this is every state with a charge on which `z` acts nontrivially.

This holds at any energy of the state. It applies to all annuli around the charge at once: about `log(r/ξ)` disjoint annuli with fixed
proportions fit between two charges at the distance `r`, and about `r/w` annuli of width `w`, if the topological term is absent already
for the thin ones. At strong coupling it is expected to be, with `w` of the order of the correlation length times `log r`; not checked.

The absence of a topological term means here the bound for `I(A:C|B)`, not the vanishing of a constant in an expansion. Contributions of the kind called spurious
in arXiv:2302.00689v2 only make `I` larger, and are no danger for the corollary as it is stated.

## 4. From states to energies

Let `E(ψ) = ⟨H⟩_ψ - E₀`. For a state in the sector *without* charges the gap gives `1 - |⟨Ω, ψ⟩|² ≤ E(ψ)/Δ`, and so a bound for the
distance on any region. This has two defects here.

- With static charges the gap above `Ω` says nothing: `ψ` is in another sector, in which `Ω` does not occur.
- Even without charges it is one bound for all regions together. A state may differ from `Ω` by a fixed amount in many
  disjoint regions at the cost of one gap.

**The second defect is real.** Take the ferromagnetic Ising chain or square with a field at one site only,
`H = -Σ Z_x Z_y - Z_0`. The ground state is unique and the gap is fixed, uniformly in the size. The state with all
spins reversed has energy `2` above it and is orthogonal to it on every single site. (This is a spin model, not a pure gauge theory; it shows that an argument from the gap alone
has to use something else about the theory.)

**The natural hypothesis.** *Additive stability*: there are `C` and a function `ε(w) → 0` such that for disjoint simply connected regions
`D_1, …, D_m` of width at least `w`, and every state `ψ` that satisfies the Gauss law in and around each of them, whatever the charges elsewhere,

`Σ_j ‖ψ_{D_j} - Ω_{D_j}‖₁² ≤ C E(ψ) + m ε(w)`.

It holds if `H - E₀ ≥ Σ_j H_j` with `H_j ≥ 0` near `D_j`, whose ground states satisfying the Gauss law agree with `Ω` on `D_j` up to `ε(w)`,
with gaps bounded below. This is a condition of local topological order together with local gaps for the simply connected regions. It is a
hypothesis on the discs only, and is expected in the deconfined phase as well.

**Conditional statement (paper).** Assume additive stability, and `I(A:C|B) ≤ log N - η` for a family of `m` disjoint annuli that separate two static charges
whose centre character is not trivial. Then the energy of every state with these charges is at least `c m - C' m ε(w)`, with `c, C' > 0` depending on `η`, `N`, `C`.

*Proof.* In every annulus one of the regions `AB`, `BC` has a distance of at least `c(η, N)|1 - ω_k^k|/2`. Take these `m`
regions as the `D_j`. ∎

With annuli of fixed proportions this is `E ≥ c log(r/ξ)`, which is confinement, not an area law. With `m ~ r/log r` it is linear up to the
logarithm. **Contrapositive:** under additive stability, a bounded pair energy forces `I(A:C|B) ≥ log N - o(1)` in some annulus, so
*deconfinement forces a topological term*. This is the second form of the hoped-for theorem, and additive stability is the hypothesis it needs.

Two weaker substitutes do not work.

- A bound with a prefactor that grows with the size of `D_j` loses against the number `log r` of annuli.
- A local excess energy `Σ_{X ⊂ D} (⟨h_X⟩_ψ - ⟨h_X⟩_Ω)` with the original terms may be negative, and its sum over the regions is then not
  bounded by `E(ψ)`. For this reason the hypothesis is stated with the total energy.

## 5. Winding Wilson loops on the torus

Let `Ω_L` be the ground state on the `L × M` torus, and `W(y)` the trace of the Wilson line around the direction of length `L` at height `y`,
in a representation of dimension `d` on which `z` acts by `ω ≠ 1`.

**Hypothesis (gap).** The ground state on the gauge-invariant states is unique, with a gap `Δ` for all `L`, `M` in question.

1. Let `T` be the product of the translations by `z` of the horizontal links between two neighbouring columns. It commutes with `H` and with all gauge transformations, and `T W(y) = ω^{±1} W(y) T`
   (in Lean, for the algebraic states: `LGT.YangMills.fullTranslation_mul_lineTrace`).
2. By uniqueness `T Ω = λ Ω`, so `⟨W(y)⟩ = 0`.
3. Exponential clustering gives `|⟨W(0) W(r)†⟩| ≤ K d² (L + 1) e^{-κ r}` for `r ≤ M/2`, with `K`, `κ` depending on `Δ` and
   the bounds for the couplings only.

**What it says.** For fixed `K, κ` a lower bound of perimeter type, `|⟨W(0) W(r)†⟩| ≥ e^{-c L}` uniformly in `r`, is excluded as soon as `r` exceeds a multiple of `L`. The bound is not an
area law, which would be `e^{-σ L r}`. In a deconfined theory the hypothesis fails: `T` has different eigenvalues on nearly degenerate ground states. So the uniform gap on the torus *is*
an assumption against deconfinement, unlike the gap on the open square, where `ℤ₂` has a uniform gap and a perimeter law (`LGT.Z2.gap_and_wilsonLoops`,
[z2_perimeter_law.md](z2_perimeter_law.md)). The implication is of the type of arXiv:2006.16229v5, Theorem `main2`, with much weaker conclusion and hypothesis.

**Clustering without a cutoff.** Not yet in Lean in this form. The pieces are: QICLean's
`ManyBody.norm_centered_ground_correlation_le_gaussian` for matrices, the localization of the evolution independent of the terms on single sites
(`LGT.ProductTerms.region_localization_onsite`), and matrices with a cutoff whose ground states converge to `Ω` with a gap
`Δ/2` (`LGT.YangMills.IsLinkBasis.exists_isGapped_boxMatrix_of_physical_gap` on the open square). The constants of the first two do not depend on the cutoff, so the cutoff
can be removed at fixed size. On the torus one also needs a placement in the plane that keeps the rows `0` and `r` apart, and `r` bounded by a multiple of the distance.

## 6. Known results

- arXiv:2408.04592v2 (Levin): `I(A:C|B) ≥ log |𝒜|` for abelian anyons (`eq:abelineq`) from distinguishability on `ABC`, equality on `AB` and `BC`, and fusion, all assumed exactly; also the general case.
- arXiv:2302.00689v2 (Kim, Levin, Lin, Ranard, Shi): the value of the anyon theory is a lower bound for the topological entropy, for states obtained by a circuit of constant depth from
  certain reference states.
- arXiv:2311.16235v2 (Xu, Rakovszky, Knap, Pollmann): for a `ℤ₂` lattice gauge theory with matter, spontaneous breaking of the one-form symmetry as the condition for the topological term, and the dependence of the
  *distillable* entropy on whether the symmetry is exact (section `TEE_and_1_form_SSB` and the following). This matters for the choice of the entropy: here it is that of the link space, in which the regions are tensor factors.
- arXiv:2006.16229v5 (Chatterjee), Euclidean theory: unbroken centre symmetry implies a confining potential (`main1`), and exponential decay of correlations under *arbitrary* boundary conditions implies the area
  law (`main2`). The second hypothesis excludes finite groups at weak coupling, as additive stability with no topological term does here.

A search (topological entanglement and string operators; area law and confinement; one-form symmetry and gapped phases) found no theorem
that derives confinement of a Hamiltonian lattice gauge theory from a gap and the absence of a topological term. The search was not exhaustive.

## 7. Open, and what is worth Lean

| | Status | Worth Lean? |
|---|---|---|
| Lemma of section 2 | in Lean | done |
| `I(A:C\|B) ≥ log N` | paper proof for exact equality and finite dimension; the version with errors needs a continuity estimate with explicit constants | yes for a finite group, exact version first; for a compact group the entropies are an obstacle |
| Conditional statement of section 4 | paper proof from a hypothesis that is not verified for any gauge theory here | not now |
| Additive stability at strong coupling; for the solvable `ℤ₂` model | open | first on paper |
| Section 5 | paper proof up to the clustering theorem | yes: the clustering without a cutoff is useful by itself |
| Gap and no topological term imply confinement, with no further hypothesis | open; the step from states to energies fails for spin models (section 4) | no |
