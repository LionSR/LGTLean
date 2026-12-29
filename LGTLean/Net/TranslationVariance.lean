/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HeatBathBarrier

/-!
# A variance bound from commuting translations

Compare a test with configurations obtained by fixed translations.
Two translations are compatible when each leaves the other's increment
of the test and likelihood ratio unchanged. The corresponding Metropolis
currents are orthogonal in the weighted space. Their quadratic forms
therefore add in a lower bound for the variance. The translations may
act on overlapping or even identical sets of coordinates.
-/

noncomputable section

open Finset MeasureTheory

namespace LGT.HeatBath.Weight

variable {E G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  (W : Weight E G) (f : C(E → G, ℝ))

/-- Unnormalized squared displacement, weighted by the lesser density. -/
def displacement (t : E → G) : C(E → G, ℝ) where
  toFun x := min (W.val x) (W.val (x * t)) * (f (x * t) - f x) ^ 2
  continuous_toFun := by fun_prop

theorem displacement_nonneg (t : E → G) : 0 ≤ W.displacement f t := fun x ↦
  mul_nonneg (le_min (W.pos x).le (W.pos _).le) (_root_.sq_nonneg _)

private def flux (t : E → G) : C(E → G, ℝ) where
  toFun x := min (W.val x) (W.val (x * t)) * (f (x * t) - f x)
  continuous_toFun := by fun_prop

private def current (t : E → G) : C(E → G, ℝ) where
  toFun x := (W.flux f t (x * t⁻¹) - W.flux f t x) / W.val x
  continuous_toFun := (((W.flux f t).continuous.comp
    (continuous_id.mul continuous_const)).sub (W.flux f t).continuous).div
      W.val.continuous fun x ↦ (W.pos x).ne'

/-- Two translations have independent likelihood ratios in the sense of
mixed differences, and zero mixed difference of the observable. -/
def Compatible (s t : E → G) : Prop :=
  ∀ x, W.val (x * s * t) * W.val x = W.val (x * s) * W.val (x * t) ∧
    f (x * s * t) - f (x * s) = f (x * t) - f x

variable {W f} {s t : E → G}

private theorem Compatible.current_eq (h : W.Compatible f s t) (x : E → G) :
    W.current f t (x * s) = W.current f t x := by
  have hu (y) :
      W.flux f t (y * s) * W.val y = W.flux f t y * W.val (y * s) := by
    simp only [flux, ContinuousMap.coe_mk, (h y).2, mul_right_comm _ (f _ - f _),
      min_mul_of_nonneg _ _ (W.pos _).le, (h y).1, mul_comm (W.val (y * s))]
  have hu' :
      W.flux f t (x * s * t⁻¹) * W.val x = W.flux f t (x * t⁻¹) * W.val (x * s) := by
    have he := (h (x * t⁻¹)).1
    rw [mul_right_comm x t⁻¹ s, inv_mul_cancel_right, inv_mul_cancel_right] at he
    apply mul_right_cancel₀ (W.pos (x * t⁻¹)).ne'
    rw [mul_right_comm x s t⁻¹, mul_right_comm _ (W.val x), hu, mul_assoc (W.flux f t _),
      mul_assoc (W.flux f t _) (W.val (x * s)), mul_right_comm x t⁻¹ s, ← he]
  simp only [current, ContinuousMap.coe_mk]
  rw [div_eq_div_iff (W.pos _).ne' (W.pos _).ne', sub_mul, sub_mul, hu', hu]

variable [MeasurableSpace G] [Fintype E] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure]
  [IsProbabilityMeasure ν]

omit [T2Space G] in
private theorem mass_current (g : C(E → G, ℝ)) (he : ∀ x, g (x * t) - g x = f (x * t) - f x) :
    W.mass (fun _ ↦ ν) (g * W.current f t) = mean (fun _ ↦ ν) (W.displacement f t) := by
  let u := W.flux f t
  have h : W.val * (g * W.current f t) =
      ((g.comp (translate t) * u).comp (translate t⁻¹)) - g * u := by
    ext x
    change W.val x * (g x * ((u (x * t⁻¹) - u x) / W.val x)) =
      g (x * t⁻¹ * t) * u (x * t⁻¹) - g x * u x
    rw [inv_mul_cancel_right, mul_left_comm, mul_div_cancel₀ _ (W.pos x).ne', mul_sub]
  change mean (fun _ ↦ ν) (W.val * (g * W.current f t)) = _
  rw [h, map_sub, mean_translate, ← map_sub]
  congr 1
  ext x
  simp only [u, sub_apply, mul_apply, ContinuousMap.comp_apply,
    translate, ContinuousMap.coe_mk, flux, displacement, ← sub_mul, he x]
  ring

omit [T2Space G] in
private theorem sq_current :
    W.sq (fun _ ↦ ν) (W.current f t) ≤ 4 * mean (fun _ ↦ ν) (W.displacement f t) := by
  let d := W.displacement f t
  let μ : E → Measure G := fun _ ↦ ν
  have h : W.val * W.current f t ^ 2 ≤ (2 : ℝ) • (d.comp (translate t⁻¹) + d) := by
    intro x
    change W.val x * ((W.flux f t (x * t⁻¹) - W.flux f t x) / W.val x) ^ 2 ≤
      2 * (d (x * t⁻¹) + d x)
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by have := W.pos x; positivity),
      pow_two (W.val x), ← mul_assoc, mul_comm (W.val x)]
    apply mul_le_mul_of_nonneg_right _ (W.pos x).le
    have hb (y) (hy : min (W.val y) (W.val (y * t)) ≤ W.val x) :
        W.flux f t y ^ 2 ≤ d y * W.val x := by
      let b := min (W.val y) (W.val (y * t))
      change (b * (f (y * t) - f y)) ^ 2 ≤ (b * (f (y * t) - f y) ^ 2) * W.val x
      rw [mul_pow, pow_two b, mul_right_comm _ ((f _ - f _) ^ 2)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy
        (le_min (W.pos _).le (W.pos _).le)) (_root_.sq_nonneg _)
    have h₁ := hb x (min_le_left _ _)
    have h₂ := hb (x * t⁻¹) (by rw [inv_mul_cancel_right]; exact min_le_right _ _)
    nlinarith only [h₁, h₂, _root_.sq_nonneg (W.flux f t (x * t⁻¹) + W.flux f t x)]
  refine (mean_mono μ h).trans_eq ?_
  rw [map_smul, map_add, smul_eq_mul, mean_translate]
  unfold d
  ring

variable [DecidableEq E]

/-- Each compatible translation contributes a nonnegative term to the
variance. The factor `1/4` also covers involutions interchanging two values. -/
theorem sum_displacement_le {ι : Type*} (I : Finset ι) (u : ι → E → G)
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → W.Compatible f (u i) (u j)) :
    ∑ i ∈ I, mean (fun _ ↦ ν) (W.displacement f (u i)) ≤
      4 * W.energy (fun _ ↦ ν) univ f := by
  classical
  let μ : E → Measure G := fun _ ↦ ν
  suffices aux : ∀ g : C(E → G, ℝ),
      (∀ i ∈ I, ∀ x, g (x * u i) - g x = f (x * u i) - f x) →
      ∑ i ∈ I, mean μ (W.displacement f (u i)) ≤ 4 * W.sq μ g by
    refine aux (f - W.proj μ univ f) fun i _ x ↦ ?_
    simp only [sub_apply, proj_univ]
    abel
  induction I using Finset.induction_on with
  | empty =>
    intro g _
    simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (W.sq_nonneg μ g)
  | @insert i I hi ih =>
    intro g hg
    let a := W.current f (u i)
    let b := g - (1 / 4 : ℝ) • a
    have hb := ih (fun j hj k hk ↦ h j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)) b
      (fun j hj x ↦ by
        have he := h j (mem_insert_of_mem hj) i (mem_insert_self _ _) (by rintro rfl; contradiction)
        simp only [b, a, sub_apply, smul_apply, he.current_eq]
        rw [sub_sub_sub_cancel_right]
        exact hg j (mem_insert_of_mem hj) x)
    rw [sum_insert hi]
    refine (add_le_add le_rfl hb).trans ?_
    have h₁ := mass_current (W := W) ν g (hg i (mem_insert_self _ _))
    have h₂ := sq_current (W := W) (f := f) (t := u i) ν
    have he : b ^ 2 = g ^ 2 - (1 / 2 : ℝ) • (g * a) + (1 / 16 : ℝ) • (a ^ 2) := by
      ext x
      simp only [b, pow_apply, sub_apply, mul_apply,
        smul_apply, add_apply, smul_eq_mul]
      ring
    change _ + 4 * W.mass μ (b ^ 2) ≤ 4 * W.mass μ (g ^ 2)
    rw [he, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change W.mass μ (g * a) = mean μ (W.displacement f (u i)) at h₁
    change W.mass μ (a ^ 2) ≤ 4 * mean μ (W.displacement f (u i)) at h₂
    linarith only [h₁, h₂]
end LGT.HeatBath.Weight

namespace LGT.HeatBath

variable {E G ι : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [Fintype E] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  (ν : Measure G) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- A choice among finitely many translations need not be measurable.
Only the number of possible translations enters the comparison. -/
theorem mean_le_of_translations {f g : C(E → G, ℝ)} (s : Finset ι) (u : ι → E → G)
    {K : ℝ} (hK : 0 ≤ K) (hg : 0 ≤ g)
    (h : ∀ x, ∃ i ∈ s, f x ≤ K * g (x * u i)) :
    mean (fun _ ↦ ν) f ≤ K * #s * mean (fun _ ↦ ν) g := by
  have hp : f ≤ K • ∑ i ∈ s, g.comp (translate (u i)) := by
    intro x
    obtain ⟨i, hi, hx⟩ := h x
    change f x ≤ K * (∑ i ∈ s, g.comp (translate (u i))) x
    rw [sum_apply]
    exact hx.trans (mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun i ↦ g (x * u i)) (fun _ _ ↦ hg _) hi) hK)
  refine (mean_mono (fun _ ↦ ν) hp).trans_eq ?_
  simp only [map_smul, map_sum, smul_eq_mul, mean_translate, sum_const, nsmul_eq_mul, mul_assoc]

end LGT.HeatBath
