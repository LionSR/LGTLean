/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Folded

/-!
# The overlap of a function with its translate after doubling

On the torus `T = (ℝ/ℤ)^ι` with probability Haar measure, the affinity of a density `p` and its
translate by `y` is `affinity p y = ∫ p(x)^{1/2} p(x + y)^{1/2} dx`. Let `v` be a continuous
complex function on `T` such that the image of `|v(x)|² dx` under `x ↦ 2x` has the density `t p`
(`ManyBody.IntegerGaussian.HasDoubledDensity`), with `p` continuous and positive. Then

`|∫ v(x + y) conj v(x) dx| ≤ t · affinity p (2y)`.

This is the statement that the overlap of two amplitudes is at most the affinity of the images of
their squared moduli under a common map. The proof integrates the inequality
`a b ≤ (r a² + r⁻¹ b²) / 2` with the weight `r = (p(2x + 2y) / p(2x))^{1/2}`, which depends on
`2x` only.

## Main definitions

* `ManyBody.IntegerGaussian.affinity`: the affinity of a density and its translate.

## Main results

* `ManyBody.IntegerGaussian.HasDoubledDensity.le_affinity`: the bound on the overlap.
-/

open MeasureTheory UnitAddTorus Matrix ManyBody.GaussianSum
open scoped Real ComplexConjugate

noncomputable section
namespace ManyBody.IntegerGaussian

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

/-- The integral `∫ p(x)^{1/2} p(x + y)^{1/2} dx` over the torus, for a density `p` and a
translation `y`. -/
def affinity (p : UnitAddTorus ι → ℝ) (y : UnitAddTorus ι) : ℝ :=
  ∫ x, √(p x) * √(p (x + y)) ∂torusMeasure ι

theorem affinity_nonneg (p : UnitAddTorus ι → ℝ) (y : UnitAddTorus ι) : 0 ≤ affinity p y :=
  integral_nonneg fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem young {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (a b : ℝ) :
    a * b ≤ (v / u * a ^ 2 + u / v * b ^ 2) / 2 := by
  field_simp
  nlinarith [sq_nonneg (v * a - u * b)]

/-- If the image of `|v|²` under doubling has the density `t p` with `p` continuous and positive,
then `|∫ v(x + y) conj v(x) dx| ≤ t · affinity p (2y)` for every `y`. -/
theorem HasDoubledDensity.le_affinity {v : C(UnitAddTorus ι, ℂ)} {p : UnitAddTorus ι → ℝ}
    {t : ℝ} (h : HasDoubledDensity v p t) (hp : Continuous p) (h0 : ∀ x, 0 < p x)
    (y : UnitAddTorus ι) :
    ‖(∫ x, v (x + y) * conj (v x) ∂torusMeasure ι)‖ ≤ t * affinity p (y + y) := by
  let a := fun x ↦ √(p x)
  have ha : Continuous a := hp.sqrt
  have ha' (x) : 0 < a x := Real.sqrt_pos.mpr (h0 x)
  let F := fun x ↦ a (x + (y + y)) / a x
  let G := fun x ↦ a x / a (x + (y + y))
  have hF : Continuous F :=
    (ha.comp (continuous_id.add continuous_const)).div ha fun x ↦ (ha' x).ne'
  have hG : Continuous G :=
    ha.div (ha.comp (continuous_id.add continuous_const)) fun x ↦ (ha' _).ne'
  have h₁ := h F hF
  have h₂ := h.translate y G hG
  have heF (x) : F x * p x = a x * a (x + (y + y)) := by
    rw [show p x = a x ^ 2 from (Real.sq_sqrt (h0 x).le).symm]
    dsimp only [F]
    field_simp
  have heG (x) : G x * p (x + (y + y)) = a x * a (x + (y + y)) := by
    rw [show p (x + (y + y)) = a (x + (y + y)) ^ 2 from (Real.sq_sqrt (h0 _).le).symm]
    dsimp only [G]
    field_simp
  simp_rw [heF] at h₁
  simp_rw [heG] at h₂
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ (∫ x, (F (x + x) * ‖v x‖ ^ 2 + G (x + x) * ‖v (x + y)‖ ^ 2) / 2
          ∂torusMeasure ι) := by
      apply integral_mono
      · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
      · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
      intro x
      simp only [norm_mul, RCLike.norm_conj]
      rw [mul_comm]
      exact young (ha' _) (ha' _) _ _
    _ = _ := by
      rw [integral_div, integral_add, h₁, h₂, add_self_div_two]
      · rfl
      all_goals
        exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

end ManyBody.IntegerGaussian
