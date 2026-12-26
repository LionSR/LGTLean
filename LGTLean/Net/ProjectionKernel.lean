/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GroupLaplacian
import LGTLean.Net.TwistedComparison

/-!
# The heat kernel of the projection on zero flux

For a finite group `G`, `|G| = q`, let `P` be the projection of `ℂ[G]` on the constant functions, that
is on zero flux, and `h = 1 - P = Σ_g q⁻¹ (1 - Θ_g)`. Then `e^{-s h}` has the heat kernel
`p_s(g) = e^{-s} 1(g = 1) + (1 - e^{-s}) / q` (`LGT.ClassHeat.weight_projection`), and for a
commutative group the loop kernel is `K_s(x, y) = 1 - e^{-s} + q e^{-s} 1(x = y)`
(`LGT.ClassHeat.loop_projection`): the weight of a link in the Potts model with `q` colours.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Matrix

noncomputable section

namespace LGT

namespace ClassHeat

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

variable (G) in
/-- The weights `1 / |G|`, for which `Σ_g w(g) (1 - Θ_g)` is one minus the projection on zero
flux. -/
def projectionWeight (_ : G) : ℝ := (Fintype.card G : ℝ)⁻¹

theorem isLaplaceWeight_projectionWeight : IsLaplaceWeight (projectionWeight G) :=
  ⟨fun _ ↦ inv_nonneg.2 (Nat.cast_nonneg _), fun _ _ ↦ rfl, fun _ ↦ rfl⟩

theorem laplace_projectionWeight (g : G) :
    laplace (projectionWeight G) g = (if g = 1 then 1 else 0) - (Fintype.card G : ℝ)⁻¹ := by
  have h1 : ∑ u : G, projectionWeight G u = 1 := by
    simp only [projectionWeight, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  rw [laplace, h1, projectionWeight]

/-- **The heat kernel of the projection on zero flux.** -/
theorem weight_projection (s : ℝ) (g : G) : weight (laplace (projectionWeight G)) s g =
    Real.exp (-s) * (if g = 1 then 1 else 0) + (1 - Real.exp (-s)) * (Fintype.card G : ℝ)⁻¹ := by
  set q : ℝ := (Fintype.card G : ℝ) with hq
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set M : Matrix G G ℝ := -(s • conv (laplace (projectionWeight G))) with hM
  have hMe : ∀ x y, M x y = -(s * ((if x = y then 1 else 0) - q⁻¹)) := fun x y ↦ by
    rw [hM, neg_smul_conv_apply, laplace_projectionWeight, ← hq]
    simp only [mul_inv_eq_one]
  have hcard : ∑ _y : G, (1 : ℝ) = q := by simp [hq]
  -- the constant functions
  have h1 : NormedSpace.exp M *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    refine exp_mulVec_of_mulVec_eq_zero M (funext fun x ↦ ?_)
    simp only [mulVec, dotProduct, hMe, mul_one, Pi.zero_apply, sum_neg_distrib, ← mul_sum,
      sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
    rw [← hq, mul_inv_cancel₀ hq0]
    ring
  -- the functions with the sum zero
  set f : G → ℝ := fun x ↦ (if x = 1 then 1 else 0) - q⁻¹ with hf
  have h2 : NormedSpace.exp M *ᵥ f = Real.exp (-s) • f := by
    have h3 : M = (M + s • 1) + (-s) • 1 := by rw [neg_smul, add_neg_cancel_right]
    rw [h3, exp_add_smul_one, smul_mulVec]
    congr 1
    refine exp_mulVec_of_mulVec_eq_zero _ (funext fun x ↦ ?_)
    have h4 : ∀ y, (M + s • (1 : Matrix G G ℝ)) x y = s * q⁻¹ := fun y ↦ by
      rw [Matrix.add_apply, hMe, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      ring
    simp only [mulVec, dotProduct, h4, ← mul_sum, hf, sum_sub_distrib, sum_ite_eq', mem_univ,
      ite_true, sum_const, card_univ, nsmul_eq_mul, Pi.zero_apply]
    rw [← hq, mul_inv_cancel₀ hq0, sub_self, mul_zero]
  have h3 : NormedSpace.exp M *ᵥ (fun x ↦ if x = 1 then (1 : ℝ) else 0) =
      Real.exp (-s) • f + q⁻¹ • fun _ ↦ 1 := by
    rw [← h2, ← h1, ← mulVec_smul, ← mulVec_add]
    congr 1
    funext x
    simp [hf]
  have h4 := congrFun h3 g
  simp only [mulVec, dotProduct, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf] at h4
  rw [weight, ← hM, h4]
  ring

/-- **The loop kernel of the projection on zero flux**, for a commutative group. -/
theorem loop_projection {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] (s : ℝ) (x y : G) :
    loop (laplace (projectionWeight G)) s x y =
      1 - Real.exp (-s) + Fintype.card G * Real.exp (-s) * if x = y then 1 else 0 := by
  have hq0 : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : ∀ u : G, weight (laplace (projectionWeight G)) s (x * u * y⁻¹ * u⁻¹) =
      Real.exp (-s) * (if x = y then 1 else 0) +
        (1 - Real.exp (-s)) * (Fintype.card G : ℝ)⁻¹ := fun u ↦ by
    have h2 : x * u * y⁻¹ * u⁻¹ = x * y⁻¹ := by
      rw [mul_right_comm x u, mul_inv_cancel_right]
    rw [h2, weight_projection]
    simp only [mul_inv_eq_one]
  rw [loop]
  simp only [h1, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

end ClassHeat

end LGT

end
