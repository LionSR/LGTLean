/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.CenterGroundState
import LGTLean.Reduction.GroundStateSector

/-!
# Visible charges in a compact gauge theory with a gap, without a cutoff

Let `Ω` be the ground state of the Kogut–Susskind Hamiltonian
`H = Σ_e a_e E_e² + Σ_p M_p`, `M_p = β_p tr W_p + h.c.`, of a compact matrix group on a finite
lattice, with a gap `Δ`. Let `T` be a product of translations of the links by central elements, for
example an open 't Hooft line. It commutes with the electric energies and with every plaquette
around which its phase is one. Let `R` be a set of plaquettes that contains the others, its ends.
Then `(H - E₀) T Ω = Σ_{p ∈ R} [M_p, T] Ω`, and the gap gives

`Δ² (1 - |⟨Ω, T Ω⟩|²) ≤ (2 Σ_{p ∈ R} ‖M_p‖)²`

(`LGT.YangMills.IsLinkBasis.mul_one_sub_norm_inner_translationL2_le`). The length of the line, the
size of the lattice, the electric couplings and the other plaquettes do not enter. With the lemma
`LGT.YangMills.IsLinkBasis.norm_inner_centerLine_le` a static charge on which the central element
acts by `ω` is visible on one of the two halves of every annulus around it, by an amount that does
not depend on the annulus (`LGT.YangMills.IsLinkBasis.norm_one_sub_mul_sqrt_le_of_gap`).

**The gap is a hypothesis here**, on all states, for the Hamiltonian with a penalty for static
charges, which follows from a gap on the gauge-invariant states
(`LGT.YangMills.IsLinkBasis.exists_finset_isGappedGroundState`). It is proved at strong coupling on
the square lattice of any size
(`LGT.YangMills.IsLinkBasis.exists_groundVector_square`,
`LGT.YangMills.exists_isGappedGroundState_specialUnitary`). The bound is empty if
`Δ ≤ 2 Σ_{p ∈ R} ‖M_p‖`.
-/

open ManyBody MeasureTheory LGT.FluxTail
open scoped TensorProduct Matrix lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

variable {X : Type*} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ω : ℓ²(X, ℂ)} {E₀ Δ : ℝ}

/-- **The overlap of a gapped ground state with its image under a unitary that nearly commutes with
the Hamiltonian.** Let `U` be an isometry whose matrix elements connect only configurations with the
same value of `d`, and let `‖T U Ω - U T Ω‖ ≤ η`. Then `Δ² (1 - |⟨Ω, U Ω⟩|²) ≤ η²`. The statement
mentions no gauge theory and belongs in QICLean. -/
theorem IsGappedGroundState.sq_mul_one_sub_norm_inner_le (h : IsGappedGroundState d T Ω E₀ Δ)
    (hΔ : 0 ≤ Δ) {U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hU : ∀ ψ, ‖U ψ‖ = ‖ψ‖)
    (hUd : ∀ x y, U (ketL2 y) x ≠ 0 → d x = d y) {η : ℝ} (hη : ‖T (U Ω) - U (T Ω)‖ ≤ η) :
    Δ ^ 2 * (1 - ‖⟪Ω, U Ω⟫_ℂ‖ ^ 2) ≤ η ^ 2 := by
  have hin : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h.norm_eq_one]; simp
  -- the diagonal part commutes with `U`
  set v : ℓ²(X, ℂ) := (E₀ : ℂ) • Ω - T Ω with hv
  have hvx (x : X) : v x = d x * Ω x := by
    have h1 := h.eigen x
    rw [hv]
    change (E₀ : ℂ) * Ω x - T Ω x = _
    linear_combination -h1
  have hUv (x : X) : U v x = d x * U Ω x := by
    have h1 (ψ : ℓ²(X, ℂ)) : U ψ x = ⟪ContinuousLinearMap.adjoint U (ketL2 x), ψ⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left, inner_ketL2]
    rw [h1, h1, lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun y ↦ ?_
    rw [RCLike.inner_apply, RCLike.inner_apply, hvx]
    by_cases h2 : ContinuousLinearMap.adjoint U (ketL2 x) y = 0
    · rw [h2]; simp
    · have h3 : U (ketL2 y) x ≠ 0 := fun h3 ↦ h2 (by
        rw [← inner_ketL2, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_ketL2,
          h3, map_zero])
      rw [hUd x y h3]
      ring
  have heq (x : X) : d x * U Ω x + T (U Ω) x = E₀ * U Ω x + (T (U Ω) - U (T Ω)) x := by
    have h1 := hUv x
    rw [hv, map_sub, map_smul] at h1
    change (E₀ : ℂ) * U Ω x - U (T Ω) x = _ at h1
    change _ = (E₀ : ℂ) * U Ω x + (T (U Ω) x - U (T Ω) x)
    linear_combination -h1
  have h1 := h.mul_norm_sq_le heq
  set a := ⟪Ω, U Ω⟫_ℂ with ha
  set y := U Ω - a • Ω with hy
  have hn : ‖y‖ ^ 2 = 1 - ‖a‖ ^ 2 := by
    have h2 : ⟪Ω, y⟫_ℂ = 0 := by
      rw [hy, inner_sub_right, inner_smul_right, hin, mul_one, sub_self]
    have h3 : ‖U Ω‖ ^ 2 = ‖y‖ ^ 2 + ‖a • Ω‖ ^ 2 := by
      have h4 : U Ω = y + a • Ω := by rw [hy]; abel
      rw [h4, pow_two, pow_two, pow_two]
      refine norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ ?_
      rw [inner_smul_right, ← inner_conj_symm, h2, map_zero, mul_zero]
    rw [hU, h.norm_eq_one, norm_smul, h.norm_eq_one, mul_one, one_pow] at h3
    linarith
  have h5 : Δ * ‖y‖ ^ 2 ≤ ‖y‖ * η :=
    h1.trans ((Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hη (norm_nonneg _))))
  have h6 : Δ * ‖y‖ ≤ η := by
    rcases (norm_nonneg y).eq_or_lt with h7 | h7
    · rw [← h7, mul_zero]; exact (norm_nonneg _).trans hη
    · refine le_of_mul_le_mul_left ?_ h7
      linarith
  rw [← hn, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hΔ (norm_nonneg _)) h6 2

end FluxTail

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c) {Λ : Lattice V E} {P : Type*} [Fintype P]
  {a : E → ℝ} {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x} {s : Finset G} {r : ℝ}
  {Ω : ConfigL2 E κ} {E₀ Δ : ℝ}

include hb

/-- **An 't Hooft line has a mean value near one in modulus if the gap is large**, for a compact
group and without a cutoff. Let `Ω` be a ground state with the gap `Δ` of the Hamiltonian with a
penalty for static charges **(hypothesis)**, and let `T` be the product of the translations by the
central elements `γ_e`, `D(γ_e) = θ_e 1`. Let the phase of `T` be one around the plaquettes that are
not in `R`. Then `Δ² (1 - |⟨Ω, T Ω⟩|²) ≤ (2 Σ_{p ∈ R} ‖M_p‖)²`, where `M_p` is the energy of the
plaquette `p`. -/
theorem IsLinkBasis.mul_one_sub_norm_inner_translationL2_le (hT : IsColourBasis T) {γ : E → G}
    {θ : E → ℂˣ} (hγ : ∀ e, γ e ∈ Subgroup.center G) (hθ : ∀ e, D (γ e) = (θ e : ℂ) • 1)
    {R : Finset P} (hR : ∀ p ∉ R, linePhase θ (plaq p).2.steps = 1) (hΔ : 0 ≤ Δ)
    (hΩ : IsGappedGroundState (fun k ↦ ∑ e, a e * ev (k e))
      (∑ p, hb.magneticOperator (β p) (plaq p).2.steps + penaltyOperator b Λ s r) Ω E₀ Δ) :
    Δ ^ 2 * (1 - ‖⟪Ω, translationL2 b V γ Ω⟫_ℂ‖ ^ 2) ≤
      (2 * ∑ p ∈ R, ‖hb.magneticOperator (β p) (plaq p).2.steps‖) ^ 2 := by
  classical
  refine hΩ.sq_mul_one_sub_norm_inner_le hΔ (hb.norm_translationL2_apply V γ) (fun x y h ↦ ?_) ?_
  · exact Finset.sum_congr rfl fun e _ ↦ by rw [hb.ev_eq_of_translationL2_ne_zero hT h e]
  · set M := fun p ↦ hb.magneticOperator (β p) (plaq p).2.steps with hM
    have h1 : (∑ p, M p + penaltyOperator b Λ s r) (translationL2 b V γ Ω) -
        translationL2 b V γ ((∑ p, M p + penaltyOperator b Λ s r) Ω) =
          ∑ p ∈ R, (M p (translationL2 b V γ Ω) - translationL2 b V γ (M p Ω)) := by
      rw [_root_.add_apply, _root_.add_apply, map_add, hb.translationL2_penaltyOperator hγ,
        add_sub_add_right_eq_sub, _root_.sum_apply, _root_.sum_apply, map_sum,
        ← Finset.sum_sub_distrib]
      refine (Finset.sum_subset (Finset.subset_univ R) fun p _ hp ↦ ?_).symm
      rw [hb.translationL2_magneticOperator hθ (hR p hp), sub_self]
    rw [h1, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ (norm_sub_le _ _).trans ?_)
    have h2 (ψ : ConfigL2 E κ) (hψ : ‖ψ‖ = 1) : ‖M p ψ‖ ≤ ‖M p‖ := by
      simpa [hψ] using (M p).le_opNorm ψ
    rw [hb.norm_translationL2_apply V, two_mul]
    exact add_le_add (h2 _ ((hb.norm_translationL2_apply V γ Ω).trans hΩ.norm_eq_one))
      (h2 _ hΩ.norm_eq_one)

/-- **A gap makes every static charge visible, uniformly in the annulus**, for a compact group and
without a cutoff. Let `Ω` be a gauge-invariant ground state with the gap `Δ > 0` **(hypothesis)**,
and let `ψ ≠ 0` be a state with a static charge at `x ∈ S` on which the central element `z` acts by
`ω`, and no other charge in `S`. Let `A`, `B`, `C` contain the links between `S` and its complement,
and let the expectation values in `Ω` and `ψ` of the operators of norm at most one on `A ∪ B` and on
`B ∪ C` differ by at most `δ₁` and `δ₂`. Let `R` contain the ends of the part on `A` of the 't Hooft
loop around `S`. Then `|1 - ω| (1 - (2 Σ_{p ∈ R} ‖M_p‖ / Δ)²)^{1/2} ≤ δ₁ + δ₂`. -/
theorem IsLinkBasis.norm_one_sub_mul_sqrt_le_of_gap (hT : IsColourBasis T) {z : G}
    (hz : z ∈ Subgroup.center G) {S : Finset V} {x : V} (hx : x ∈ S) {A B C : Finset E}
    (hS : ∀ e, ¬ (Λ.src e ∈ S ↔ Λ.dst e ∈ S) → e ∈ A ∪ B ∪ C) {θ : E → ℂˣ}
    (hθ : ∀ e, D (if e ∈ A then centerField Λ S z e else 1) = (θ e : ℂ) • 1)
    {R : Finset P} (hR : ∀ p ∉ R, linePhase θ (plaq p).2.steps = 1) (hΔ : 0 < Δ)
    (hΩ : IsGappedGroundState (fun k ↦ ∑ e, a e * ev (k e))
      (∑ p, hb.magneticOperator (β p) (plaq p).2.steps + penaltyOperator b Λ s r) Ω E₀ Δ)
    (hΩg : ∀ v ∈ S, vertexGaugeL2 b Λ v z Ω = Ω) {ψ : ConfigL2 E κ} (hψ0 : ψ ≠ 0) {ω : ℂ}
    (hψx : vertexGaugeL2 b Λ x z ψ = ω • ψ) (hψ : ∀ v ∈ S, v ≠ x → vertexGaugeL2 b Λ v z ψ = ψ)
    {δ₁ δ₂ : ℝ}
    (h1 : ∀ X ∈ (configNet E κ).region (A ∪ B), ‖X‖ ≤ 1 → ‖⟪Ω, X Ω⟫_ℂ - ⟪ψ, X ψ⟫_ℂ‖ ≤ δ₁)
    (h2 : ∀ X ∈ (configNet E κ).region (B ∪ C), ‖X‖ ≤ 1 → ‖⟪Ω, X Ω⟫_ℂ - ⟪ψ, X ψ⟫_ℂ‖ ≤ δ₂) :
    ‖1 - ω‖ * √(1 - (2 * (∑ p ∈ R, ‖hb.magneticOperator (β p) (plaq p).2.steps‖) / Δ) ^ 2) ≤
      δ₁ + δ₂ := by
  have hc (e : E) : centerField Λ S z e ∈ Subgroup.center G := by
    unfold centerField
    refine mul_mem ?_ (inv_mem ?_) <;> split_ifs <;> first | exact hz | exact one_mem _
  have h3 := hb.mul_one_sub_norm_inner_translationL2_le hT
    (γ := fun e ↦ if e ∈ A then centerField Λ S z e else 1) (fun e ↦ by
      split_ifs
      exacts [hc e, one_mem _]) hθ hR hΔ.le hΩ
  refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩)
    (norm_nonneg _)) (hb.norm_inner_centerLine_le Λ hz hx hS hΩg hψ0 hψx hψ h1 h2 (O := 1)
      (one_mem _) ContinuousLinearMap.norm_id_le)
  rw [one_apply_eq_self, div_pow, sub_le_comm, le_div_iff₀ (by positivity), mul_comm]
  exact h3

end YangMills

end LGT

end
