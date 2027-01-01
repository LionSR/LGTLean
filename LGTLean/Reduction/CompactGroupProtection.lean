/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.OrientationReversal
import LGTLean.Reduction.ContractiveLinkNorms
import LGTLean.Reduction.GaussPenaltyColouring
import LGTLean.Reduction.GaussPenaltyEffective
import LGTLean.Reduction.GaussPenaltyLinkHopping
import LGTLean.Rep.CompactGaussProjector

/-!
# Protection of the Gauss law of a compact gauge group

The Hamiltonian of a lattice gauge theory with fermions on any finite lattice,
```
H₀ = Σ_e h_e + Σ_v m_v + Σ_p β_p W(p) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.),
```
for a compact gauge group, abelian or not, in a C⋆-algebra of observables in which the gauge group
acts continuously and unitarily and the link variables of the `N`-dimensional representation are
contractions (`LGT.GaugeSystem.IsUnitaryFermionSystem`). This describes links with finitely many
representations of the group. With arbitrary terms `W_j` that break the gauge invariance and

* the penalty `λ Σ_v (1 - P_v)`, where `P_v = ∫ Θ_{g at v} dg` is the projection onto the states
  that satisfy the Gauss law at `v` (`LGT.GaugeSystem.haarGaussProjector`), or
* the linear protection `λ Σ_v c_v (1 - P_v)`,

the results of `LGTLean/Reduction/GaussPenaltyLattice.lean`, `GaussPenaltyEffective.lean` and
`GaussPenaltyColouring.lean` hold with the strength
```
J(κ) = g e^{2 κ} (ε + 2 t N) + e^κ μ + p e^{s κ} β N + b e^{r κ} δ
```
at a vertex (`LGT.couplingStrength`): a plaquette has norm at most `N`, whatever its length and
whatever the representations kept on the links.

The penalty counts the violated Gauss laws; it is not the sum of the Casimir operators at the
vertices, whose spectrum is not that of an integer charge for a general group. The kernel is the
same, the gauge-invariant space. On this space, with `P` the projection onto it and `R` the inverse
of `Σ_v (1 - P_v)` on its complement, the effective Hamiltonian is, to second order,
```
H₀ + P W P - λ⁻¹ Σ_{j, k : T_j ∩ T_k ≠ ∅} P W_j R W_k P,
```
with an error of the third order per vertex, uniformly in the volume
(`LGT.GaugeSystem.IsUnitaryFermionSystem.norm_conj_mul_proj_sub_le`): the terms of `H₀` are kept
unchanged, and those that break the gauge invariance act in pairs that share a vertex.

Source: arXiv:2007.00668, lines 148–280, for gauge theories with commuting generators; the
projections of a compact group are those of arXiv:1407.1025v2, lines 105–109. The protection for a
nonabelian compact group is not in these sources.

## Main definitions

* `LGT.GaugeSystem.IsUnitaryFermionSystem` — the hypotheses on the observables.

## Main results

* `LGT.GaugeSystem.IsUnitaryFermionSystem.penalty` — `‖τ_t(N) - N‖ ≤ 2 |V| J(0) / λ` for the number
  `N` of violated Gauss laws, at all times.
* `LGT.GaugeSystem.IsUnitaryFermionSystem.exists_isEffectiveHamiltonian_penalty`,
  `LGT.GaugeSystem.IsUnitaryFermionSystem.norm_conj_mul_proj_sub_le`.
* `LGT.GaugeSystem.IsUnitaryFermionSystem.exists_linear_protection`.
-/

open Finset Matrix MeasureTheory
open scoped NNReal

noncomputable section

namespace LGT

namespace PeriodicAverage

/-- The change of `1 - P` under an evolution is minus that of `P`. -/
theorem norm_flow_one_sub_sub {A : Type*} [CStarAlgebra A] (H P : A) (x : ℝ) :
    ‖flow H x (1 - P) - (1 - P)‖ = ‖flow H x P - P‖ := by
  have h1 : flow H x (1 - P) - (1 - P) = -(flow H x P - P) := by
    have h2 := flow_add H (1 - P) P x
    rw [sub_add_cancel, flow_of_commute _ _ _ (Commute.one_left _)] at h2
    rw [eq_sub_of_add_eq h2.symm]
    abel
  rw [h1, norm_neg]

end PeriodicAverage

namespace GaugeSystem

open ManyBody ManyBody.Potential PeriodicAverage

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} {𝒜 : Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  [CStarAlgebra 𝒜]

/-- **A gauge system with fermions in a C⋆-algebra of observables**: the gauge group acts
unitarily, the reverse link variables are the adjoints, the link variables are contractions as
matrices of observables, `ψ†` is the adjoint of `ψ`, of norm at most one, and the string elements
`τ_v` are self-adjoint. -/
structure IsUnitaryFermionSystem (S : GaugeSystem Λ D AL AM 𝒜) (τ : ∀ v, AM v) : Prop where
  isUnitaryAction : S.IsUnitaryAction
  isAdjointLink : S.IsAdjointLink
  isContraction_U : ∀ e, (S.U e).IsContraction
  isJWString : ∀ v, (S.matter v).IsJWString (τ v)
  isSelfAdjointString : IsSelfAdjointString S τ
  isAdjointMatter : IsAdjointMatter S
  norm_ψ_le_one : ∀ v a, ‖S.matterEmb v ((S.matter v).ψ a)‖ ≤ 1

variable [LinearOrder V] [Fintype V] [Fintype E] {S : GaugeSystem Λ D AL AM 𝒜} {τ : ∀ v, AM v}
  (hS : S.IsUnitaryFermionSystem τ) {elec : ∀ e, AL e}
  {helec : ∀ e, elec e ∈ (S.link e).invariants} {mass : ∀ v, AM v}
  {hmass : ∀ v, mass v ∈ (S.matter v).invariants} {P : Type*} [Fintype P]
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}

/-- The Kogut–Susskind structure of the Hamiltonian. -/
local notation "𝕂" =>
  KogutSusskind.linkHopping S elec helec mass hmass plaq β t fun e ↦ star (t e)

namespace IsUnitaryFermionSystem

section Bounds

variable {J : Type*} [Fintype J] {T : J → Finset V} {W : J → 𝒜} {g p s b r : ℕ}
  {ε μ β₀ t₀ δ : ℝ≥0} (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g)
  (hp : ∀ x, #{q | x ∈ (plaq q).2.vertices} ≤ p) (hsz : ∀ q, #(plaq q).2.vertices ≤ s)
  (hb : ∀ x, #{j | x ∈ T j} ≤ b) (hr : ∀ j, #(T j) ≤ r) (hε : ∀ e, ‖S.linkEmb e (elec e)‖ ≤ ε)
  (hμ : ∀ v, ‖S.matterEmb v (mass v)‖ ≤ μ) (hβ : ∀ q, ‖β q‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀)
  (hδ : ∀ j, ‖W j‖ ≤ δ)

variable (elec helec mass hmass plaq β t T W) in
include hS hg hp hsz hb hr hε hμ hβ ht hδ in
/-- **The numbers and the strengths of the terms** of the Hamiltonian, from the degree of the
lattice and the couplings: a plaquette and a hop have norm at most the dimension of the
representation times the coupling. -/
def termBounds : (𝕂).TermBounds ((𝕂).fermionicTerm τ) T W :=
  KogutSusskind.linkHoppingTermBounds τ elec helec mass hmass plaq β t (fun e ↦ star (t e)) T W hg
    hp hsz hb hr hε hμ hβ ht (fun e ↦ (norm_star _).trans_le (ht e)) hδ
    (fun _ ↦ norm_wilsonLoop_le_card hS.isAdjointLink hS.isContraction_U _)
    (fun _ ↦ norm_fermionHopping_le_card hS.isAdjointLink hS.isContraction_U
      (fun v ↦ (hS.isJWString v).mul_self) hS.isSelfAdjointString hS.isAdjointMatter
      hS.norm_ψ_le_one _)
    fun _ ↦ norm_fermionHopping_le_card hS.isAdjointLink hS.isContraction_U
      (fun v ↦ (hS.isJWString v).mul_self) hS.isSelfAdjointString hS.isAdjointMatter
      hS.norm_ψ_le_one _

theorem strength_termBounds (κ : ℝ) :
    (termBounds hS elec helec mass hmass plaq β t T W hg hp hsz hb hr hε hμ hβ ht hδ).strength κ =
      couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ :=
  KogutSusskind.strength_linkHoppingTermBounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ κ

end Bounds

include hS

section Swap

variable (hel : ∀ e, IsSelfAdjoint (S.linkEmb e (elec e)))
  (hma : ∀ v, IsSelfAdjoint (S.matterEmb v (mass v))) {ρ : P → P}
  (hρ : S.IsOrientationReversal plaq β ρ)
include hel hma hρ

/-- **The potential of the Hamiltonian is self-adjoint**: every term is sent to its adjoint by the
exchange of the two directions of every link and of the two orientations of every plaquette. -/
theorem star_gather_linkHopping :
    star (gather (𝕂).vertexSupport ((𝕂).fermionicTerm τ)) =
      gather (𝕂).vertexSupport ((𝕂).fermionicTerm τ) :=
  KogutSusskind.star_gather_linkHopping hρ.involutive hρ.vertices <|
    KogutSusskind.fermionicTerm_linkHoppingSwap _ _ _ _ _ _ _ _ _ hel hma hρ.coupling
      (fun q ↦ (hρ.wilsonLoop q).trans (star_wilsonLoop hS.isAdjointLink _).symm)
      (fun _ ↦ rfl)
      fun _ ↦ star_fermionHopping hS.isSelfAdjointString hS.isAdjointMatter _ _
        fun a b ↦ star_wilsonLine hS.isAdjointLink _ a b

end Swap

/-! ### The Gauss laws of a compact group -/

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [IsProbabilityMeasure ν] (hc : S.IsContinuousAction)
include hc

/-- The Gauss laws `1 - P_v` are localized at the vertices. -/
theorem isGaussLaw : S.IsGaussLaw τ fun v ↦ 1 - S.haarGaussProjector ν v :=
  isGaussLaw_one_sub_haarGaussProjector ν hc fun v ↦ (hS.isJWString v).mem_invariants

/-- **The net over the vertices** of a compact gauge group with fermions, in which the Gauss law
`1 - P_v` is localized at `v`. -/
abbrev net : LocalNet ℂ V 𝒜 :=
  S.vertexNet (fun v ↦ (hS.isJWString v).mul_self) (hS.isGaussLaw ν hc)

variable [ContinuousMul G] [ν.IsMulLeftInvariant]

theorem isStarProjection_gaussLaw (v : V) : IsStarProjection (1 - S.haarGaussProjector ν v) :=
  ⟨(isIdempotentElem_haarGaussProjector ν hc v).one_sub,
    (IsSelfAdjoint.one _).sub (isSelfAdjoint_haarGaussProjector ν hc hS.isUnitaryAction v)⟩

/-- The violations `1 - P_v` are a family of Gauss laws with integer spectrum. -/
theorem isGaussFamily : IsGaussFamily (hS.net ν hc) fun v ↦ 1 - S.haarGaussProjector ν v :=
  (hS.isGaussLaw ν hc).isGaussFamily (fun v ↦ (hS.isJWString v).mul_self)
    (fun v ↦ (hS.isStarProjection_gaussLaw ν hc v).isSelfAdjoint)
    fun v ↦ (hS.isStarProjection_gaussLaw ν hc v).isIdempotentElem.hasIntegerSpectrum

variable (hel : ∀ e, IsSelfAdjoint (S.linkEmb e (elec e)))
  (hma : ∀ v, IsSelfAdjoint (S.matterEmb v (mass v))) {ρ : P → P}
  (hρ : S.IsOrientationReversal plaq β ρ) {J : Type*} [Fintype J] {T : J → Finset V} {W : J → 𝒜}
  (hW : ∀ j, IsSelfAdjoint (W j)) {g p s b r : ℕ} {ε μ β₀ t₀ δ : ℝ≥0}
  (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g) (hp : ∀ x, #{q | x ∈ (plaq q).2.vertices} ≤ p)
  (hsz : ∀ q, #(plaq q).2.vertices ≤ s) (hb : ∀ x, #{j | x ∈ T j} ≤ b) (hr : ∀ j, #(T j) ≤ r)
  (hε : ∀ e, ‖S.linkEmb e (elec e)‖ ≤ ε) (hμ : ∀ v, ‖S.matterEmb v (mass v)‖ ≤ μ)
  (hβ : ∀ q, ‖β q‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀) (hδ : ∀ j, ‖W j‖ ≤ δ)
include hel hma hρ hW hg hp hsz hb hr hε hμ hβ ht hδ

/-- **The penalty `λ Σ_v (1 - P_v)` of a compact gauge group, abelian or not**: for every
self-adjoint perturbation `Σ_j W_j` whose terms belong to nonempty sets `T_j` of vertices, the
number `N = Σ_v (1 - P_v)` of violated Gauss laws satisfies
`‖τ_x(N) - N‖ ≤ 2 |V| J(0) / λ` for all times under `λ N + H₀ + Σ_j W_j`, with
`J(0) = g (ε + 2 t d_U) + μ + p β d_U + b δ` and `d_U` the dimension of the representation. -/
theorem penalty (hT : ∀ j, (T j).Nonempty) {lam : ℝ} (hl : 0 < lam) (x : ℝ) :
    ‖flow (lam • ∑ v, (1 - S.haarGaussProjector ν v) + ((𝕂).fermionicHamiltonian τ + ∑ j, W j)) x
        (∑ v, (1 - S.haarGaussProjector ν v)) - ∑ v, (1 - S.haarGaussProjector ν v)‖ ≤
      Fintype.card V *
        (2 * couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ 0 / lam) := by
  have h1 := KogutSusskind.penalty (hS.termBounds elec helec mass hmass plaq β t T W hg hp
    hsz hb hr hε hμ hβ ht hδ) (fun v ↦ (hS.isJWString v).mul_self) (hS.isGaussLaw ν hc)
    (hS.isGaussFamily ν hc).isSelfAdjoint (hS.isGaussFamily ν hc).hasIntegerSpectrum
    (hS.star_gather_linkHopping hel hma hρ) hW hT hl x
  rw [strength_termBounds] at h1
  simp only [fun v ↦ (hS.isStarProjection_gaussLaw ν hc v).isIdempotentElem.eq] at h1
  exact h1

variable (hτm : ∀ v, Commute (τ v) (mass v)) (hWT : ∀ j, W j ∈ (hS.net ν hc).region (T j))
include hτm hWT

/-- **The effective Hamiltonian of the penalty of a compact gauge group, abelian or not**, at every
order `m ≥ 1` with `λ ≥ m λ₁`, `λ₁ = 60 π e^{-κ'} J(κ₀) / (κ₀ - κ')`:
`Y (λ N + H₀ + Σ_j W_j) Y* = λ N + D̂ + V̂` with `N = Σ_v (1 - P_v)`. The terms of `D̂` preserve the
gauge-invariant states (`LGT.IsGaussFamily.mul_diag_mul_eq_zero`). -/
theorem exists_isEffectiveHamiltonian_penalty (hT : ∀ j, (T j).Nonempty) {κ₀ κ' lam : ℝ} {m : ℕ}
    (hl : 0 < lam) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hm : 0 < m)
    (hlam : m * energyScale (couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ₀) κ₀ κ' ≤
      lam) :
    ∃ Y D' V' K₂, IsSecondOrderEffectiveHamiltonian (hS.net ν hc)
      (∑ v, (1 - S.haarGaussProjector ν v))
      (Sum.elim (𝕂).vertexSupport T) (Sum.elim ((𝕂).fermionicTerm τ) W) lam κ₀ κ'
      (couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ₀) m Y D' V' K₂ := by
  have hB := hS.strength_termBounds (helec := helec) (hmass := hmass) hg hp hsz hb hr hε hμ hβ ht
    hδ κ₀
  have h1 := KogutSusskind.exists_isEffectiveHamiltonian_penalty (m := m) (hS.termBounds elec helec
    mass hmass plaq β t T W hg hp hsz hb hr hε hμ hβ ht hδ)
    (fun v ↦ (hS.isJWString v).mul_self) (hS.isGaussLaw ν hc)
    (hS.star_gather_linkHopping hel hma hρ) hW
    ((𝕂).fermionicTerm_mem_vertexNet hS.isJWString hτm (hS.isGaussLaw ν hc)) hWT hT hl hκ' hκ hm
    (by rwa [hB]) (hS.isGaussFamily ν hc).isSelfAdjoint
    (hS.isGaussFamily ν hc).hasIntegerSpectrum
  rw [hB] at h1
  simp only [fun v ↦ (hS.isStarProjection_gaussLaw ν hc v).isIdempotentElem.eq] at h1
  exact h1

omit hel hma hρ hW hg hp hsz hb hr hε hμ hβ ht hδ hτm in
/-- **The effective Hamiltonian on the gauge-invariant space of a compact gauge group, abelian or
not, to second order**: with `P` the projection onto the gauge-invariant space, the kernel of the
number `N = Σ_v (1 - P_v)` of violated Gauss laws, and `R` the inverse of `N` on its complement, it
is `H₀ + P W P - λ⁻¹ Σ_{j, k} P W_j R W_k P`, with the sum over the pairs of terms whose supports
meet, up to `2^{-m} · 2 J₀ + (5 / 8) m (λ₁ / λ)² J₀` per vertex. -/
theorem norm_conj_mul_proj_sub_le {κ₀ κ' lam J₀ : ℝ} {m : ℕ} {Y : 𝒜} {D' V' K₂ : Finset V → 𝒜}
    (H : IsSecondOrderEffectiveHamiltonian (hS.net ν hc) (∑ v, (1 - S.haarGaussProjector ν v))
      (Sum.elim (𝕂).vertexSupport T) (Sum.elim ((𝕂).fermionicTerm τ) W) lam κ₀ κ' J₀ m Y D' V' K₂)
    {Q R : 𝒜} (hQ : IsReducedResolvent Q (∑ v, (1 - S.haarGaussProjector ν v)) 0 R) :
    ‖Y * (lam • ∑ v, (1 - S.haarGaussProjector ν v) +
          ((𝕂).fermionicHamiltonian τ + ∑ j, W j)) * star Y * Q -
        ((𝕂).fermionicHamiltonian τ * Q + Q * (∑ j, W j) * Q -
          lam⁻¹ • ∑ p : J × J with ¬Disjoint (T p.1) (T p.2), Q * W p.1 * R * W p.2 * Q)‖ ≤
      Fintype.card V * ((1 / 2) ^ m * (2 * J₀) +
        5 / 8 * m * (energyScale J₀ κ₀ κ' / lam) ^ 2 * J₀) := by
  have e : ∑ v, (1 - S.haarGaussProjector ν v) * (1 - S.haarGaussProjector ν v) =
      ∑ v, (1 - S.haarGaussProjector ν v) :=
    sum_congr rfl fun v _ ↦ (hS.isStarProjection_gaussLaw ν hc v).isIdempotentElem.eq
  have h1 := (hS.isGaussFamily ν hc).norm_conj_mul_proj_sub_le (e.symm ▸ H) hWT
    (fun v ↦ (Commute.one_left _).sub_left (commute_haarGaussProjector_of_forall ν hc fun g ↦
      conjAlgEquiv_apply_of_commute ((𝕂).commute_gauge_fermionicHamiltonian τ
        (fun v ↦ (hS.isJWString v).mem_invariants) _)).symm)
    (e.symm ▸ hQ)
  rw [e] at h1
  exact h1

/-- **The linear protection of a compact gauge group, abelian or not, with coefficients that do
not depend on the volume.** Let `Γ` be a graph on the vertices whose balls of radius `R - 1` have
at most `N` vertices and in which the ends of every link are adjacent and the plaquettes and the
sets `T_j` are connected. There are integers `1 ≤ c_v ≤ 2^{N - 1}` such that, for
`ln 2 / 2 ≤ κ' < κ₀` and `λ ≥ κ' (R + 1) λ₁ / ln 2`, `λ₁ = 60 π e^{-κ'} J(κ₀) / (κ₀ - κ')`,
under `λ Σ_v c_v (1 - P_v) + H₀ + Σ_j W_j`
`‖τ_x(P_v) - P_v‖ ≤ 2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |x| J(κ₀) e^{-κ' (R + 1)})`
at every vertex and for all times. -/
theorem exists_linear_protection (Γ : SimpleGraph V) (hloop : ∀ e, Γ.Adj (Λ.src e) (Λ.dst e))
    (hΓp : ∀ q, IsConnectedIn Γ (plaq q).2.vertices)
    (hΓT : ∀ j, IsConnectedIn Γ (T j)) {R N : ℕ} (hR : 1 ≤ R)
    (hN : ∀ x, #(graphBall Γ x (R - 1)) ≤ N) :
    ∃ c : V → ℤ, (∀ v, 1 ≤ c v ∧ c v ≤ 2 ^ (N - 1)) ∧
      ∀ {κ₀ κ' lam : ℝ}, 0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ →
        κ' * (R + 1) / Real.log 2 * energyScale
          (couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ₀) κ₀ κ' ≤ lam →
        ∀ (v : V) (x : ℝ),
        ‖flow (lam • ∑ u, (c u : ℝ) • (1 - S.haarGaussProjector ν u) +
            ((𝕂).fermionicHamiltonian τ + ∑ j, W j)) x (S.haarGaussProjector ν v) -
            S.haarGaussProjector ν v‖ ≤
          2 * (energyScale (couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ₀) κ₀ κ' /
              lam * Real.exp (κ₀ - κ') +
            10 * |x| * couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ₀ *
              Real.exp (-(κ' * (R + 1)))) := by
  obtain ⟨c, hcb, h1⟩ := KogutSusskind.exists_linear_protection (hS.termBounds elec helec mass hmass
    plaq β t T W hg hp hsz hb hr hε hμ hβ ht hδ) (fun v ↦ (hS.isJWString v).mul_self)
    (hS.isGaussLaw ν hc) (hS.isGaussFamily ν hc).isSelfAdjoint
    (hS.isGaussFamily ν hc).hasIntegerSpectrum one_le_two
    (fun v a ha a' ha' ↦ by
      rcases (hS.isStarProjection_gaussLaw ν hc v).isIdempotentElem.spectrum_subset ℝ ha with
          rfl | rfl <;>
        rcases (hS.isStarProjection_gaussLaw ν hc v).isIdempotentElem.spectrum_subset ℝ ha' with
          rfl | rfl <;> norm_num)
    (hS.star_gather_linkHopping hel hma hρ) hW
    ((𝕂).fermionicTerm_mem_vertexNet hS.isJWString hτm (hS.isGaussLaw ν hc)) hWT Γ
    (by
      rintro (e | v | q | i)
      · exact isConnectedIn_pair (hloop e)
      · exact isConnectedIn_singleton Γ v
      · exact hΓp q
      · change IsConnectedIn Γ ((𝕂).hop i).2.2.vertices
        rw [KogutSusskind.vertices_hop_linkHopping]
        exact isConnectedIn_pair (hloop i.1)) hΓT hR hN
  refine ⟨c, hcb, fun {κ₀ κ' lam} hl hκ' hκ hlam v x ↦ ?_⟩
  simp only [strength_termBounds] at h1
  have hJ : 0 ≤ couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ₀ :=
    couplingStrength_nonneg _ _ _ _ _ _ _ _ _ _ _ _
  have hE : 0 ≤ energyScale (couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ₀) κ₀ κ' :=
    div_nonneg (by positivity) (by linarith)
  rw [← norm_flow_one_sub_sub]
  refine (h1 hl hκ' hκ hlam v x).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith [(hS.isStarProjection_gaussLaw ν hc v).norm_le]

end IsUnitaryFermionSystem

end GaugeSystem

end LGT
