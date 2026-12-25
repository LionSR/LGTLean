/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.SignStates

/-!
# From the theory of `G × ℤ₂` back to the theory of `G`

The adjoint `J†` of the isometry `J` of `LGTLean/Models/YangMills/SignIsometry.lean` sums over the
auxiliary field `ε`, `(J† φ)(k) = N^{-1/2} Σ_ε φ(k, ε)`, over the `ε` that obey the `ℤ₂` Gauss law.
`LGTLean/Models/YangMills/SignStates.lean` treats it on the functions without flux, on which it
inverts `J`. Here `φ` is any gauge-invariant function of the enlarged theory, with or without flux,
for example a tensor network near `J Ψ`.

* `LGT.YangMills.MatterSites.norm_signCoisometry_le`: `J†` does not increase the norm.
* `LGT.YangMills.MatterSites.gaugeL2_signCoisometry`: `J†` commutes with the gauge transformations
  of `G`, so that `J† φ` is gauge invariant if `φ` is.
* `LGT.YangMills.MatterSites.signCoisometry_apply_of_invariant`: on gauge-invariant functions the
  sum is over all `ε`.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {κ m V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {Λ : Lattice V E}
  {σ : V → ℂ} {q : V → m → ℂ}

omit [Fintype V] in
/-- **The adjoint of `J` does not increase the norm.** -/
theorem norm_signCoisometry_le (φ : ConfigL2 (E ⊕ V) ((κ × Bool) × m)) :
    ‖signCoisometry κ Λ σ q φ‖ ≤ ‖φ‖ := by
  set ψ := signCoisometry κ Λ σ q φ with hψ
  have h0 := inner_signIsometry (signCoisometry_mem κ Λ σ q φ) ψ
  have h1 : ‖signIsometry κ Λ σ q ψ‖ = ‖ψ‖ := by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ]
    exact congrArg (fun x : ℂ ↦ √(RCLike.re x)) h0
  have h2 : ‖ψ‖ ^ 2 ≤ ‖ψ‖ * ‖φ‖ := by
    have h3 : ⟪ψ, ψ⟫_ℂ = ⟪signIsometry κ Λ σ q ψ, φ⟫_ℂ := by rw [inner_signIsometry_left]
    have h4 := norm_inner_le_norm (𝕜 := ℂ) (signIsometry κ Λ σ q ψ) φ
    rw [← h3, h1, inner_self_eq_norm_sq_to_K] at h4
    simpa using h4
  rcases (norm_nonneg ψ).eq_or_lt with h3 | h3
  · rw [← h3]
    exact norm_nonneg φ
  · rw [sq] at h2
    exact le_of_mul_le_mul_left h2 h3

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {h : HasSign D} {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm}
  (hτ : ∀ v, (matter v).IsJWString (τ v)) (hσ : ∀ v, σ v * σ v = 1)
  (hq : ∀ v ν, τ v (bm ν) = q v ν • bm ν) (hτa : ∀ v, IsAdjoint bm (τ v) (τ v))
  (hσr : ∀ v, star (σ v) = σ v) (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))

include hq hτa hσr hl hr hM

/-- **The adjoint of `J` commutes with the gauge transformations of `G`.** -/
theorem gaugeL2_signCoisometry (g : V → G) (φ : ConfigL2 (E ⊕ V) ((κ × Bool) × m)) :
    gaugeL2 b bm Λ matter g (signCoisometry κ Λ σ q φ) =
      signCoisometry κ Λ σ q
        (gaugeL2 (signBasis h b) bm Λ (signMatter hτ hσ) (fun v ↦ (g v, 1)) φ) := by
  refine ext_inner_left ℂ fun ψ ↦ ?_
  have h1 : (fun v ↦ ((g⁻¹) v, (1 : ℤˣ))) = (fun v ↦ (g v, (1 : ℤˣ)))⁻¹ := funext fun v ↦
    Prod.ext rfl inv_one.symm
  rw [← inner_signIsometry_left, ← ContinuousLinearMap.adjoint_inner_left,
    adjoint_gaugeL2 hl hr hM, ← inner_signIsometry_left,
    ← gaugeL2_signIsometry (h := h) hτ hσ hq hτa hσr hl hr hM, h1,
    ← adjoint_gaugeL2 (isAdjoint_leftHom_signBasis h hl) (isAdjoint_rightHom_signBasis h hr)
      (isUnitaryMatter_signMatter hτ hσ hM hτa hσr), ContinuousLinearMap.adjoint_inner_left]

/-- **On gauge-invariant functions the adjoint of `J` is the sum over all `ε`**: such a function
vanishes unless `ε` obeys the `ℤ₂` Gauss law. -/
theorem signCoisometry_apply_of_invariant (hq2 : ∀ v ν, q v ν * q v ν = 1)
    {φ : ConfigL2 (E ⊕ V) ((κ × Bool) × m)}
    (hφ : ∀ g, gaugeL2 (signBasis h b) bm Λ (signMatter hτ hσ) g φ = φ) (k : E ⊕ V → κ × m) :
    signCoisometry κ Λ σ q φ k =
      (((√(closedCard Λ))⁻¹ : ℝ) : ℂ) * ∑ ε : E → Bool, φ (addSign ε k) := by
  classical
  rw [signCoisometry_apply]
  refine congrArg _ (Finset.sum_congr rfl fun ε _ ↦ ?_)
  split_ifs with hk
  · rfl
  · obtain ⟨v, hv⟩ := not_forall.1 hk
    have h1 := gaugeL2_neg_one_apply (Λ := Λ) (h := h) hτ hσ hq hτa hσr hl hr hM v φ (addSign ε k)
    rw [hφ] at h1
    by_contra h0
    have h2 : vertexSign Λ ε v * (σ v * q v (k (.inr v)).2) = 1 :=
      mul_right_cancel₀ (Ne.symm h0) (h1.symm.trans (one_mul _).symm)
    refine hv ?_
    linear_combination (σ v * q v (k (.inr v)).2) * h2 -
      vertexSign Λ ε v * square_sign hσ hq2 v (k (.inr v)).2

end MatterSites

end YangMills

end LGT

end
