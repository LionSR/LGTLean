/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.CompactGroupProtection
import LGTLean.Reduction.GaussRotationProtection

/-!
# One transformation after every step for a compact gauge group, abelian or not

Let `H₀ + Σ_j W_j` be the Hamiltonian of a lattice gauge theory of a compact group with fermions on
a finite lattice of any kind, with arbitrary local self-adjoint terms `W_j` that break the gauge
invariance, as in `LGTLean.Reduction.CompactGroupProtection`. The algebra of observables is any
C⋆-algebra in which the gauge group acts continuously and unitarily and the link variables are
contractions, so the links carry finitely many representations of the group and all terms are
bounded.

The generators of the gauge transformations at a vertex do not commute, but the projections
`P_v = ∫ Θ_{g at v} dg` onto the states that are invariant at `v` do, for all vertices, and
`1 - P_v` has the values `0` and `1`. So one unitary
```
R = Π_v e^{-(2 π i / M) a_v (1 - P_v)} = Π_v (P_v + e^{-2 π i a_v / M} (1 - P_v))
```
after every step protects the full gauge invariance at every vertex for an exponentially long time
(`LGT.GaugeSystem.IsUnitaryFermionSystem.exists_rotation_protection`): the circuit
`(R e^{-ix(H₀ + Σ_j W_j)})^k` changes `P_v` by at most
```
2 ((M x λ₁ / 2 π) e^{κ₀ - κ'} + 10 k x J(κ₀) e^{-κ' (R₀ + 1)}) ,
```
where `M = 2^N` and `N` bounds the number of vertices of the balls of radius `R₀ - 1`. The number of
vertices of the lattice does not enter. The bound of the electric energy on a link enters through
the strength `J`, so the length `x` of the step tends to zero as more representations are kept.

**The unitary `R` is not a gauge transformation.** It commutes with every gauge-invariant operator,
but its factor at `v` is a phase controlled by the projection `P_v`, which acts on the matter at `v`
and on all links that end there.

For a finite group `P_v` is the mean over the group
(`LGT.GaugeSystem.haarGaussProjector_eq_gaussProjector`), and the statement is that of
`LGTLean.Models.FiniteGroupFermion.GaussRotation`.

Source: the scheme of one transformation after every step is that of Tran, Su, Carney and Taylor,
arXiv:2006.16248 (`main-arxiv.tex`), lines 722–852, for the group `U(1)`. The projections of a
compact group are those of arXiv:1407.1025v2, lines 105–109. The statement for a compact group with
the projections in place of the generators is not in these sources.

## Main results

* `LGT.GaugeSystem.IsUnitaryFermionSystem.exists_rotation_protection`.
-/

open Finset Matrix MeasureTheory NormedSpace
open scoped NNReal

noncomputable section

namespace LGT

namespace GaugeSystem

open ManyBody ManyBody.Potential PeriodicAverage

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} {𝒜 : Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  [CStarAlgebra 𝒜] [LinearOrder V] [Fintype V] [Fintype E] {S : GaugeSystem Λ D AL AM 𝒜}
  {τ : ∀ v, AM v} (hS : S.IsUnitaryFermionSystem τ) {elec : ∀ e, AL e}
  {helec : ∀ e, elec e ∈ (S.link e).invariants} {mass : ∀ v, AM v}
  {hmass : ∀ v, mass v ∈ (S.matter v).invariants} {P : Type*} [Fintype P]
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}

/-- The Kogut–Susskind structure of the Hamiltonian. -/
local notation "𝕂" =>
  KogutSusskind.linkHopping S elec helec mass hmass plaq β t fun e ↦ star (t e)

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [IsProbabilityMeasure ν] (hc : S.IsContinuousAction)
  [ContinuousMul G] [ν.IsMulLeftInvariant]
  (hel : ∀ e, IsSelfAdjoint (S.linkEmb e (elec e)))
  (hma : ∀ v, IsSelfAdjoint (S.matterEmb v (mass v))) {ρ : P → P}
  (hρ : S.IsOrientationReversal plaq β ρ) {J : Type*} [Fintype J] {T : J → Finset V} {W : J → 𝒜}
  (hW : ∀ j, IsSelfAdjoint (W j)) {g p s b r : ℕ} {ε μ β₀ t₀ δ : ℝ≥0}
  (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g) (hp : ∀ x, #{q | x ∈ (plaq q).2.vertices} ≤ p)
  (hsz : ∀ q, #(plaq q).2.vertices ≤ s) (hb : ∀ x, #{j | x ∈ T j} ≤ b) (hr : ∀ j, #(T j) ≤ r)
  (hε : ∀ e, ‖S.linkEmb e (elec e)‖ ≤ ε) (hμ : ∀ v, ‖S.matterEmb v (mass v)‖ ≤ μ)
  (hβ : ∀ q, ‖β q‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀) (hδ : ∀ j, ‖W j‖ ≤ δ)
  (hτm : ∀ v, Commute (τ v) (mass v)) (hWT : ∀ j, W j ∈ (hS.net ν hc).region (T j))

namespace IsUnitaryFermionSystem

open IsContractiveFermionSystem (strength_termBounds)

include hel hma hρ hW hg hp hsz hb hr hε hμ hβ ht hδ hτm hWT

/-- **One unitary after every step protects the gauge invariance of a compact group, abelian or not,
for an exponentially long time.** Let `Γ` be a graph on the vertices whose balls of radius `R₀ - 1`
have at most `N` vertices and in which the ends of every link are adjacent and the plaquettes and
the supports `T_j` of the perturbation are connected. There are integers `1 ≤ a_v ≤ 2^{N - 1}` such
that, with `R = Π_v e^{-(2πi / 2^N) a_v (1 - P_v)}`, for `ln 2 / 2 ≤ κ' < κ₀`,
`λ₁ = 60 π e^{-κ'} J(κ₀) / (κ₀ - κ')` and steps `x` with
`κ' (R₀ + 1) λ₁ / ln 2 ≤ 2 π / (2^N x)`, the circuit `𝒞 = R e^{-ix(H₀ + Σ_j W_j)}` satisfies
`‖𝒞^{-k} P_v 𝒞^k - P_v‖ ≤ 2 ((2^N x λ₁ / 2 π) e^{κ₀ - κ'} + 10 k x J(κ₀) e^{-κ' (R₀ + 1)})`
at every vertex and for every number `k` of steps. -/
theorem exists_rotation_protection (Γ : SimpleGraph V)
    (hloop : ∀ e, Γ.Adj (Λ.src e) (Λ.dst e)) (hΓp : ∀ q, IsConnectedIn Γ (plaq q).2.vertices)
    (hΓT : ∀ j, IsConnectedIn Γ (T j)) {R N : ℕ} (hR : 1 ≤ R)
    (hN : ∀ x, #(graphBall Γ x (R - 1)) ≤ N) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ 2 ^ (N - 1)) ∧
      ∀ {κ₀ κ' x : ℝ}, 0 < x → Real.log 2 ≤ 2 * κ' → κ' < κ₀ →
        κ' * (R + 1) / Real.log 2 * energyScale
          (couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ₀) κ₀ κ' ≤
          2 * Real.pi / ((2 ^ N : ℕ) * x) →
        ∀ (v : V) (k : ℕ),
        letI 𝒞 := chargeUnitary (fun v ↦ 1 - S.haarGaussProjector ν v) a (2 ^ N) univ *
          exp ((-x) • (Complex.I • ((𝕂).fermionicHamiltonian τ + ∑ j, W j)))
        ‖star (𝒞 ^ k) * S.haarGaussProjector ν v * 𝒞 ^ k - S.haarGaussProjector ν v‖ ≤
          2 * (energyScale (couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ₀) κ₀ κ' /
              (2 * Real.pi / ((2 ^ N : ℕ) * x)) * Real.exp (κ₀ - κ') +
            10 * (k * x) * couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ₀ *
              Real.exp (-(κ' * (R + 1)))) := by
  have hs := hS.star_gather_linkHopping (helec := helec) (hmass := hmass) (t := t) hel hma hρ
  have hH : IsSelfAdjoint ((𝕂).fermionicHamiltonian τ) := by
    have h2 := isSelfAdjoint_total hs
    rwa [total_gather] at h2
  obtain ⟨a, ha, h1⟩ := KogutSusskind.exists_rotation_protection (hS.termBounds elec helec mass
    hmass plaq β t T W hg hp hsz hb hr hε hμ hβ ht hδ) (fun v ↦ (hS.isJWString v).mul_self)
    (hS.isGaussLaw ν hc) (hS.isGaussFamily ν hc).isSelfAdjoint
    (hS.isGaussFamily ν hc).hasIntegerSpectrum one_le_two
    (fun v a ha a' ha' ↦ by
      rcases (hS.isStarProjection_gaussLaw ν hc v).isIdempotentElem.spectrum_subset ℝ ha with
          rfl | rfl <;>
        rcases (hS.isStarProjection_gaussLaw ν hc v).isIdempotentElem.spectrum_subset ℝ ha' with
          rfl | rfl <;> norm_num)
    hs hW ((𝕂).fermionicTerm_mem_vertexNet hS.isJWString hτm (hS.isGaussLaw ν hc)) hWT Γ
    (by
      rintro (e | v | q | i)
      · exact isConnectedIn_pair (hloop e)
      · exact isConnectedIn_singleton Γ v
      · exact hΓp q
      · change IsConnectedIn Γ ((𝕂).hop i).2.2.vertices
        rw [KogutSusskind.vertices_hop_linkHopping]
        exact isConnectedIn_pair (hloop i.1)) hΓT hR hN
  refine ⟨a, ha, fun {κ₀ κ' x} hx hκ' hκ hν v k ↦ ?_⟩
  simp only [strength_termBounds] at h1
  have h2 := h1 hx hκ' hκ hν v k
  set 𝒞 := chargeUnitary (fun v ↦ 1 - S.haarGaussProjector ν v) a (2 ^ N) univ *
    exp ((-x) • (Complex.I • ((𝕂).fermionicHamiltonian τ + ∑ j, W j))) with h𝒞
  have h3 : 𝒞 ^ k ∈ unitary _ := pow_mem (mul_mem
    (chargeUnitary_mem_unitary (hS.isGaussFamily ν hc).isSelfAdjoint a _ _)
    (exp_smul_I_smul_mem_unitary (hH.add (isSelfAdjoint_sum _ fun j _ ↦ hW j)) _)) k
  have h4 : star (𝒞 ^ k) * S.haarGaussProjector ν v * 𝒞 ^ k - S.haarGaussProjector ν v =
      -(star (𝒞 ^ k) * (1 - S.haarGaussProjector ν v) * 𝒞 ^ k -
        (1 - S.haarGaussProjector ν v)) := by
    rw [mul_sub, sub_mul, mul_one, (Unitary.mem_iff.mp h3).1]
    abel
  rw [h4, norm_neg]
  have hJ : 0 ≤ couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ₀ :=
    couplingStrength_nonneg _ _ _ _ _ _ _ _ _ _ _ _
  have hE := energyScale_nonneg hJ hκ
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith [(hS.isStarProjection_gaussLaw ν hc v).norm_le]

end IsUnitaryFermionSystem

end GaugeSystem

end LGT
