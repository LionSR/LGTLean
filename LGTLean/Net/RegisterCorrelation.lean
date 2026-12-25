/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FiniteRangeRegister

/-!
# Real-time correlation functions of a state on a finite register

Let `τ_t` be the dynamics of an infinite system with a potential of finite range
(`ManyBody.IsFiniteRange`), and let `ω` be a linear functional of norm at most one on the
quasi-local operators. If the expectation values of `ω` on the ball of radius `ℓ` are those of a
unit vector `Φ` up to `η ‖O‖`, and the heights of `Φ` are bounded on a register that contains the
ball, then the correlation functions `ω(A τ_t(B))` of local operators are those of the register up
to `‖A‖ ‖B‖ (3 δ₁ + 2 δ₂ + η)`, with the tail `δ₁` of the Lieb–Robinson bound and the error `δ₂` of
the cutoff (`ManyBody.IsFiniteRange.norm_correlation_sub_register_le`). The adjoint of `A` has to
raise the heights by a bounded number; there is no such condition on `B`.

This file mentions no gauge theory and belongs in QICLean.
-/

open LGT
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

namespace IsFiniteRange

variable {𝔼 κ : Type*} [DecidableEq 𝔼] {Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  {ρ : 𝔼 → ℕ} {s q : ℕ} {χ K : ℝ} (h : IsFiniteRange Φ ρ s q χ K) {Λ : Finset 𝔼} {r ℓ : ℕ}
include h

theorem tailError_nonneg (r ℓ : ℕ) (t : ℝ) : 0 ≤ tailError s q χ K r ℓ t := by
  have := h.strength_nonneg
  have := h.growth_nonneg
  rw [tailError]
  positivity

omit h [DecidableEq 𝔼] in
theorem inner_mul_eq (A O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (ψ : ConfigL2 𝔼 κ) :
    ⟪ψ, (A * O) ψ⟫_ℂ = ⟪(star A) ψ, O ψ⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rfl

/-- The correlation function of a state and the one of a vector that approximates the state on the
ball of radius `ℓ`. -/
theorem norm_correlation_sub_inner_le (E : 𝔼 → κ → ℝ)
    {ω : (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) → ℂ}
    (hω : ∀ X ∈ (configNet 𝔼 κ).quasiLocal, ‖ω X‖ ≤ ‖X‖)
    (hωadd : ∀ X ∈ (configNet 𝔼 κ).quasiLocal, ∀ Y ∈ (configNet 𝔼 κ).quasiLocal,
      ω (X + Y) = ω X + ω Y) {ψ : ConfigL2 𝔼 κ} (hψ1 : ‖ψ‖ = 1) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : ∀ O ∈ (configNet 𝔼 κ).region (h.ball ℓ), ‖ω O - ⟪ψ, O ψ⟫_ℂ‖ ≤ η * ‖O‖) {S : Finset 𝔼}
    (hS : ∀ x ∈ S, ρ x ≤ r) (hrℓ : r ≤ ℓ) {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hA : A ∈ (configNet 𝔼 κ).region S) {B : (configNet 𝔼 κ).quasiLocal}
    (hB : (B : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∈ (configNet 𝔼 κ).region S) (t : ℝ) :
    ‖ω (A * (h.isDecayingPotential.dynamics E t B : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) -
        ⟪(star A) ψ,
          (h.isDecayingPotential.dynamics E t B : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ψ⟫_ℂ‖ ≤
      ‖A‖ * ‖(B : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)‖ * (2 * tailError s q χ K r ℓ t + η) := by
  set B' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := B.val with hB'
  set τB : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := (h.isDecayingPotential.dynamics E t B).val with hτB
  set Y := (onSiteFlow E h.star_eq (h.ball ℓ)).conj t B' with hY
  set δ := tailError s q χ K r ℓ t with hδ
  have hSball : S ⊆ h.ball ℓ := fun x hx ↦ h.mem_ball.2 ((hS x hx).trans hrℓ)
  have h1 : ‖τB - Y‖ ≤ δ * ‖B'‖ := h.norm_dynamics_sub_conj_le E subset_rfl hS hrℓ hB t
  have hYmem : Y ∈ (configNet 𝔼 κ).region (h.ball ℓ) :=
    mul_mem (mul_mem (onSiteFlow_mem E h.star_eq h.isLocal _ _)
      ((configNet 𝔼 κ).mono hSball hB)) (onSiteFlow_mem E h.star_eq h.isLocal _ _)
  have hYn : ‖Y‖ ≤ ‖B'‖ := UnitaryFlow.norm_conj_le _ t B'
  have hA' : A ∈ (configNet 𝔼 κ).region (h.ball ℓ) := (configNet 𝔼 κ).mono hSball hA
  have hAY := mul_mem hA' hYmem
  have h2 : ‖ω (A * τB) - ω (A * Y)‖ ≤ ‖A‖ * (δ * ‖B'‖) := by
    have h4 : A * (τB - Y) ∈ (configNet 𝔼 κ).quasiLocal :=
      mul_mem ((configNet 𝔼 κ).region_le_quasiLocal _ hA') (sub_mem
        (h.isDecayingPotential.dynamics E t B).property
        ((configNet 𝔼 κ).region_le_quasiLocal _ hYmem))
    have h3 : A * τB = A * (τB - Y) + A * Y := by rw [mul_sub, sub_add_cancel]
    rw [h3, hωadd _ h4 _ ((configNet 𝔼 κ).region_le_quasiLocal _ hAY), add_sub_cancel_right]
    exact (hω _ h4).trans ((norm_mul_le _ _).trans (by gcongr))
  have h3 : ‖ω (A * Y) - ⟪ψ, (A * Y) ψ⟫_ℂ‖ ≤ η * (‖A‖ * ‖B'‖) :=
    (hη _ hAY).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left hYn (norm_nonneg _))) hη0)
  have h4 : ‖⟪ψ, (A * Y) ψ⟫_ℂ - ⟪(star A) ψ, τB ψ⟫_ℂ‖ ≤ ‖A‖ * (δ * ‖B'‖) := by
    rw [inner_mul_eq, ← inner_sub_right, ← sub_apply]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _))
    · refine ((star A).le_opNorm ψ).trans_eq ?_
      rw [hψ1, mul_one, norm_star]
    · refine ((Y - τB).le_opNorm ψ).trans ?_
      rw [hψ1, mul_one, norm_sub_rev]
      exact h1
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ω (A * Y)) _).trans ((add_le_add h2
    ((norm_sub_le_norm_sub_add_norm_sub _ ⟪ψ, (A * Y) ψ⟫_ℂ _).trans
      (add_le_add h3 h4))).trans (le_of_eq ?_))
  ring

/-- **Real-time correlation functions on a finite register.** Let the unit vector `ψ` have heights
at most `k` on the register with the sites `Λ`, which contains the ball of radius `ℓ`, and let its
expectation values on the ball be those of `ω` up to `η ‖O‖`. Let `A` and `B` be operators on sites
with `ρ ≤ r ≤ ℓ`, and let `A†` map `ψ` to a vector of heights at most `k + j`. Then `ω(A τ_t(B))`
is the matrix element of `B` between the vectors `A† ψ` and `ψ`, evolved on the register with the
heights at most `k + j + m`, up to the error stated. -/
theorem norm_correlation_sub_register_le {f : 𝔼 → κ → ℕ} (hf : IsHeightStep f Φ) (E : 𝔼 → κ → ℝ)
    {ω : (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) → ℂ}
    (hω : ∀ X ∈ (configNet 𝔼 κ).quasiLocal, ‖ω X‖ ≤ ‖X‖)
    (hωadd : ∀ X ∈ (configNet 𝔼 κ).quasiLocal, ∀ Y ∈ (configNet 𝔼 κ).quasiLocal,
      ω (X + Y) = ω X + ω Y) (hΛ : h.ball ℓ ⊆ Λ) {ψ : ConfigL2 𝔼 κ} (hψ1 : ‖ψ‖ = 1) {k j : ℕ}
    (hψ : ψ ∈ registerSpace f Λ k) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : ∀ O ∈ (configNet 𝔼 κ).region (h.ball ℓ), ‖ω O - ⟪ψ, O ψ⟫_ℂ‖ ≤ η * ‖O‖) {S : Finset 𝔼}
    (hS : ∀ x ∈ S, ρ x ≤ r) (hrℓ : r ≤ ℓ) {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hA : A ∈ (configNet 𝔼 κ).region S) (hAψ : (star A) ψ ∈ registerSpace f Λ (k + j))
    {B : (configNet 𝔼 κ).quasiLocal}
    (hB : (B : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∈ (configNet 𝔼 κ).region S) (m : ℕ) (t : ℝ) :
    ‖ω (A * (h.isDecayingPotential.dynamics E t B : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) -
        ⟪registerFlow f E h.star_eq Λ (k + j + m) t ((star A) ψ),
          (B : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
            (registerFlow f E h.star_eq Λ (k + j + m) t ψ)⟫_ℂ‖ ≤
      ‖A‖ * ‖(B : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)‖ *
        (3 * tailError s q χ K r ℓ t + 2 * cutoffError Λ.card (χ * |t|) m + η) := by
  have h1 := h.norm_correlation_sub_inner_le E hω hωadd hψ1 hη0 hη hS hrℓ hA hB t
  have h2 := h.norm_inner_dynamics_sub_register_le_of_ball_subset hf E hΛ hS hrℓ hB hAψ
    (registerSpace_mono f Λ (Nat.le_add_right k j) hψ) m t
  have h3 : ‖(star A) ψ‖ ≤ ‖A‖ := by
    refine ((star A).le_opNorm ψ).trans_eq ?_
    rw [hψ1, mul_one, norm_star]
  have h4 := h.tailError_nonneg r ℓ t
  have h5 := cutoffError_nonneg Λ.card (y := χ * |t|)
    (mul_nonneg h.strength_nonneg (abs_nonneg t)) m
  rw [hψ1, mul_one] at h2
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1
    (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))).trans (le_of_eq ?_))
  ring

end IsFiniteRange

end ManyBody

end
