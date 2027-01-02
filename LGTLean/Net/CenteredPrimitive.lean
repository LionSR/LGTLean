/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DrivenEvolution
import LGTLean.Net.PeriodicFunctions

/-!
# The primitive of mean zero of a periodic function

Let `f` be a bounded strongly measurable function of period `T` with values in a C*-algebra. Among
the periodic functions `F` with `F' = f - T⁻¹ ∫₀ᵀ f` almost everywhere there is exactly one of mean
zero. It is the convolution
```
F(t) = ∫₀ᵀ (s / T - 1 / 2) f(t + s) ds
```
(`ManyBody.PeriodicFunction.centeredPrimitive_apply_eq_integral`). Hence `‖F‖ ≤ (T / 4) ‖f‖`
(`ManyBody.PeriodicFunction.norm_centeredPrimitive_le`), half of the bound for the primitive that
vanishes at `0`, and `F` depends on `f` in a way that commutes with translations in time and with
homomorphisms of the algebra of values (`ManyBody.PeriodicFunction.centeredPrimitive_shift`,
`ManyBody.PeriodicFunction.centeredPrimitive_map`).

The constant `T / 4` is attained by `f = 1` on the first half of the period and `f = -1` on the
second half, for which `F(0) = -T / 4`.

This file mentions no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.PeriodicFunction.shift` — the translation `f(· + τ)`.
* `ManyBody.PeriodicFunction.map` — a homomorphism applied to the values.
* `ManyBody.PeriodicFunction.centeredPrimitive` — the primitive of mean zero.
-/

open MeasureTheory Set intervalIntegral

namespace ManyBody

namespace PeriodicFunction

variable {T : ℝ} {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-! ### Translations in time and homomorphisms of the values -/

/-- **The translation in time** `f ↦ f(· + τ)`. -/
noncomputable def shift (τ : ℝ) : PeriodicFunction T A →⋆ₐ[ℂ] PeriodicFunction T A where
  toFun f := ofFun (fun t ↦ f (t + τ))
    (f.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume τ).quasiMeasurePreserving)
    (fun t ↦ (congrArg f (add_right_comm t T τ)).trans (f.periodic _)) ‖f‖ fun _ ↦ f.norm_apply_le _
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

@[simp]
theorem shift_apply (τ : ℝ) (f : PeriodicFunction T A) (t : ℝ) : shift τ f t = f (t + τ) := rfl

/-- A star homomorphism between C⋆-algebras is continuous. -/
theorem continuous_starAlgHom {B B' : Type*} [CStarAlgebra B] [CStarAlgebra B']
    (φ : B →⋆ₐ[ℂ] B') : Continuous φ :=
  AddMonoidHomClass.continuous_of_bound φ 1 fun X ↦
    (NonUnitalStarAlgHom.norm_apply_le φ X).trans_eq (one_mul _).symm

/-- **A homomorphism of C*-algebras applied to the values** of a periodic function. -/
noncomputable def map (β : A →⋆ₐ[ℂ] B) : PeriodicFunction T A →⋆ₐ[ℂ] PeriodicFunction T B where
  toFun f := ofFun (fun t ↦ β (f t))
    ((continuous_starAlgHom β).comp_aestronglyMeasurable f.aestronglyMeasurable)
    (fun t ↦ congrArg β (f.periodic t)) ‖f‖
    fun _ ↦ (NonUnitalStarAlgHom.norm_apply_le β _).trans (f.norm_apply_le _)
  map_one' := ext fun _ ↦ map_one β
  map_mul' _ _ := ext fun _ ↦ map_mul β _ _
  map_zero' := ext fun _ ↦ map_zero β
  map_add' _ _ := ext fun _ ↦ map_add β _ _
  commutes' c := ext fun _ ↦ AlgHomClass.commutes β c
  map_star' _ := ext fun _ ↦ map_star β _

@[simp]
theorem map_apply (β : A →⋆ₐ[ℂ] B) (f : PeriodicFunction T A) (t : ℝ) : map β f t = β (f t) := rfl

private theorem comp_add_left_eq_shift (f : PeriodicFunction T A) (t : ℝ) :
    (fun s ↦ f (t + s)) = shift t f :=
  funext fun s ↦ congrArg f (add_comm t s)

theorem shift_const (τ : ℝ) (a : A) : shift τ (const a : PeriodicFunction T A) = const a := rfl

theorem map_const (β : A →⋆ₐ[ℂ] B) (a : A) :
    map β (const a : PeriodicFunction T A) = const (β a) := rfl

/-- The average is invariant under translations. -/
theorem mean_shift (τ : ℝ) (f : PeriodicFunction T A) : mean (shift τ f) = mean f := by
  have h : (shift τ f).integral T = f.integral T := by
    have h1 := f.periodic.intervalIntegral_add_eq τ 0
    rw [zero_add] at h1
    rw [integral, integral, ← h1, add_comm τ T]
    simp only [shift_apply]
    rw [intervalIntegral.integral_comp_add_right (fun x ↦ f x), zero_add]
  rw [mean_apply, mean_apply, h]

/-- A homomorphism of the values commutes with integrals. -/
theorem map_intervalIntegral (β : A →⋆ₐ[ℂ] B) {g : ℝ → A} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) : β (∫ s in a..b, g s) = ∫ s in a..b, β (g s) := by
  let L : A →L[ℂ] B := ⟨β.toAlgHom.toLinearMap, continuous_starAlgHom β⟩
  exact (L.intervalIntegral_comp_comm hg).symm

theorem mean_map (β : A →⋆ₐ[ℂ] B) (f : PeriodicFunction T A) :
    mean (map β f) = β (mean f) := by
  rw [mean_apply, mean_apply, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, integral, integral,
    map_intervalIntegral β (f.intervalIntegrable _ _)]
  rfl

/-! ### The primitive of mean zero -/

variable (hT : 0 < T)

/-- **The primitive of mean zero** of `f - T⁻¹ ∫₀ᵀ f`. -/
noncomputable def centeredPrimitive : PeriodicFunction T A →ₗ[ℂ] PeriodicFunction T A :=
  primitive hT - (const : A →⋆ₐ[ℂ] PeriodicFunction T A).toLinearMap ∘ₗ mean ∘ₗ primitive hT

theorem centeredPrimitive_apply (f : PeriodicFunction T A) (t : ℝ) :
    centeredPrimitive hT f t = primitive hT f t - mean (primitive hT f) := rfl

theorem mean_centeredPrimitive (f : PeriodicFunction T A) :
    mean (centeredPrimitive hT f) = 0 := by
  have h : centeredPrimitive hT f = primitive hT f - const (mean (primitive hT f)) :=
    ext fun _ ↦ rfl
  rw [h, map_sub, mean_const hT, sub_self]

/-- The derivative is `f - T⁻¹ ∫₀ᵀ f` at almost every time. -/
theorem ae_hasDerivAt_centeredPrimitive (f : PeriodicFunction T A) :
    ∀ᵐ t : ℝ, HasDerivAt (fun t ↦ centeredPrimitive hT f t) (f t - mean f) t := by
  filter_upwards [ae_hasDerivAt_primitive hT f] with t ht
  exact ht.sub_const _

theorem lipschitzWith_centeredPrimitive (f : PeriodicFunction T A) :
    LipschitzWith (2 * ‖f‖₊) fun t ↦ centeredPrimitive hT f t :=
  LipschitzWith.of_dist_le_mul fun t s ↦ by
    have h : dist (centeredPrimitive hT f t) (centeredPrimitive hT f s) =
        dist (primitive hT f t) (primitive hT f s) := by
      rw [dist_eq_norm, dist_eq_norm, centeredPrimitive_apply, centeredPrimitive_apply,
        sub_sub_sub_cancel_right]
    rw [h]
    exact (lipschitzWith_primitive hT f).dist_le_mul t s

theorem star_centeredPrimitive (f : PeriodicFunction T A) :
    star (centeredPrimitive hT f) = centeredPrimitive hT (star f) := by
  ext t
  rw [PeriodicFunction.star_apply, centeredPrimitive_apply, centeredPrimitive_apply, star_sub,
    star_mean, star_primitive, ← star_primitive, PeriodicFunction.star_apply]

omit hT in
private theorem integral_weight (T a b : ℝ) :
    ∫ s in a..b, (s / T - 1 / 2) = (b ^ 2 - a ^ 2) / 2 / T - (b - a) / 2 := by
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun s : ℝ ↦ s / T).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_div, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem intervalIntegrable_weight (f : PeriodicFunction T A) (t a b : ℝ) :
    IntervalIntegrable (fun s ↦ (s / T - 1 / 2) • f (t + s)) volume a b := by
  have h := (shift t f).intervalIntegrable a b
  rw [← comp_add_left_eq_shift] at h
  exact h.continuousOn_smul (by fun_prop)

/-- **The primitive of mean zero as a convolution**: `F(t) = ∫₀ᵀ (s / T - 1 / 2) f(t + s) ds`. -/
theorem centeredPrimitive_apply_eq_integral (f : PeriodicFunction T A) (t : ℝ) :
    centeredPrimitive hT f t = ∫ s in (0 : ℝ)..T, (s / T - 1 / 2) • f (t + s) := by
  set p := primitive hT f with hp
  have hT' : T ≠ 0 := hT.ne'
  -- integration by parts for `(s / T - 1 / 2) p(t + s)`
  have hw : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ s / T - 1 / 2) T⁻¹ s := fun s ↦ by
    simpa using ((hasDerivAt_id' s).div_const T).sub_const (1 / 2)
  have h1 : LocallyLipschitz fun s ↦ (s / T - 1 / 2) • p (t + s) := by
    have h2 : LocallyLipschitz fun s : ℝ ↦ (s / T - 1 / 2, p (t + s)) := by
      refine LocallyLipschitz.prodMk ?_ ?_
      · exact ContDiff.locallyLipschitz (𝕂 := ℝ) (by fun_prop)
      · exact (lipschitzWith_primitive hT f).locallyLipschitz.comp
          (LipschitzWith.locallyLipschitz (K := 1) (LipschitzWith.of_dist_le_mul fun x y ↦ by simp))
    exact (ContDiff.locallyLipschitz (𝕂 := ℝ)
      (f := fun x : ℝ × A ↦ x.1 • x.2) (by fun_prop)).comp h2
  have hpm : AEStronglyMeasurable (fun s ↦ p (t + s)) volume := by
    rw [comp_add_left_eq_shift]
    exact (shift t p).aestronglyMeasurable
  have hfm : AEStronglyMeasurable (fun s ↦ f (t + s)) volume := by
    rw [comp_add_left_eq_shift]
    exact (shift t f).aestronglyMeasurable
  have h2 : ∀ᵐ s : ℝ, HasDerivAt (fun s ↦ (s / T - 1 / 2) • p (t + s))
      ((s / T - 1 / 2) • (f (t + s) - mean f) + T⁻¹ • p (t + s)) s := by
    filter_upwards [(measurePreserving_add_left volume t).quasiMeasurePreserving.ae
      (ae_hasDerivAt_primitive hT f)] with s hs
    exact (hw s).smul (hs.comp_const_add t s)
  have hwc : Continuous fun s : ℝ ↦ s / T - 1 / 2 := by fun_prop
  have h3 := sub_eq_integral_of_ae_hasDerivAt
    (g := fun s ↦ (s / T - 1 / 2) • (f (t + s) - mean f) + T⁻¹ • p (t + s))
    (u := fun s ↦ |s / T - 1 / 2| * (‖f‖ + ‖mean f‖) + T⁻¹ * ‖p‖) h1
    ((hwc.aestronglyMeasurable.smul (hfm.sub aestronglyMeasurable_const)).add
      (hpm.const_smul (T⁻¹))) (by fun_prop) (fun s ↦ ?_) h2 0 T
  · have hpT : p (t + T) = p t := p.periodic t
    have hi : IntervalIntegrable (fun s ↦ p (t + s)) volume 0 T := by
      rw [comp_add_left_eq_shift]
      exact (shift t p).intervalIntegrable 0 T
    have h4 : ∫ s in (0 : ℝ)..T, T⁻¹ • p (t + s) = mean p := by
      rw [← mean_shift t p, mean_apply, integral, intervalIntegral.integral_smul,
        ← comp_add_left_eq_shift]
    have h5 : ∫ s in (0 : ℝ)..T, (s / T - 1 / 2) • mean f = 0 := by
      rw [intervalIntegral.integral_smul_const]
      have : ∫ s in (0 : ℝ)..T, (s / T - 1 / 2) = 0 := by
        rw [integral_weight]
        field_simp
        ring
      rw [this, zero_smul]
    have h6 : IntervalIntegrable (fun s : ℝ ↦ (s / T - 1 / 2) • mean f) volume 0 T :=
      (by fun_prop : Continuous fun s : ℝ ↦ (s / T - 1 / 2) • mean f).intervalIntegrable _ _
    simp only [smul_sub (_ - _ : ℝ)] at h3
    have hi' : IntervalIntegrable (fun s ↦ T⁻¹ • p (t + s)) volume 0 T := hi.smul _
    rw [intervalIntegral.integral_add ((intervalIntegrable_weight f t 0 T).sub h6) hi',
      h4, intervalIntegral.integral_sub (intervalIntegrable_weight f t 0 T) h6, h5, sub_zero, hpT,
      add_zero, div_self hT', zero_div, ← sub_smul] at h3
    have h7 : (1 - 1 / 2 - (0 - 1 / 2) : ℝ) = 1 := by norm_num
    rw [h7, one_smul] at h3
    rw [centeredPrimitive_apply, ← hp, h3, add_sub_cancel_right]
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add_left (f.norm_apply_le _) _)
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      gcongr
      exact p.norm_apply_le _

/-- **The norm of the primitive of mean zero** is at most `(T / 4) ‖f‖`. -/
theorem norm_centeredPrimitive_le (f : PeriodicFunction T A) :
    ‖centeredPrimitive hT f‖ ≤ T / 4 * ‖f‖ := by
  refine norm_le (by positivity) fun t ↦ ?_
  have h0 : (0 : ℝ) ≤ T / 2 := by positivity
  have h1 : T / 2 ≤ T := by linarith
  have hb : ∀ s, ‖(s / T - 1 / 2) • f (t + s)‖ ≤ |s / T - 1 / 2| * ‖f‖ := fun s ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    exact f.norm_apply_le _
  have h2 : ‖∫ s in (0 : ℝ)..T / 2, (s / T - 1 / 2) • f (t + s)‖ ≤ T / 8 * ‖f‖ := by
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun s ↦ (1 / 2 - s / T) * ‖f‖) h0
      (Filter.Eventually.of_forall fun s hs ↦ (hb s).trans_eq ?_) (by
        exact (by fun_prop : Continuous fun s : ℝ ↦ (1 / 2 - s / T) * ‖f‖).intervalIntegrable _ _)
      ).trans_eq ?_
    · rw [abs_of_nonpos, neg_sub]
      rw [sub_nonpos, div_le_iff₀ hT]
      linarith [hs.2]
    · have h4 : ∀ s : ℝ, 1 / 2 - s / T = -(s / T - 1 / 2) := fun s ↦ by ring
      simp only [h4]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg, integral_weight]
      field_simp
      ring
  have h3 : ‖∫ s in T / 2..T, (s / T - 1 / 2) • f (t + s)‖ ≤ T / 8 * ‖f‖ := by
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun s ↦ (s / T - 1 / 2) * ‖f‖) h1
      (Filter.Eventually.of_forall fun s hs ↦ (hb s).trans_eq ?_) (by
        exact (by fun_prop : Continuous fun s : ℝ ↦ (s / T - 1 / 2) * ‖f‖).intervalIntegrable _ _)
      ).trans_eq ?_
    · rw [abs_of_nonneg]
      rw [sub_nonneg, le_div_iff₀ hT]
      linarith [hs.1]
    · rw [intervalIntegral.integral_mul_const, integral_weight]
      field_simp
      ring
  rw [centeredPrimitive_apply_eq_integral, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_weight f t 0 (T / 2)) (intervalIntegrable_weight f t (T / 2) T)]
  linarith [norm_add_le (∫ s in (0 : ℝ)..T / 2, (s / T - 1 / 2) • f (t + s))
    (∫ s in T / 2..T, (s / T - 1 / 2) • f (t + s))]

/-- **The primitive of mean zero commutes with translations in time.** -/
theorem centeredPrimitive_shift (τ : ℝ) (f : PeriodicFunction T A) :
    centeredPrimitive hT (shift τ f) = shift τ (centeredPrimitive hT f) := by
  ext t
  rw [shift_apply, centeredPrimitive_apply_eq_integral, centeredPrimitive_apply_eq_integral]
  simp only [shift_apply, add_right_comm]

/-- The primitive of mean zero commutes with homomorphisms of the values. -/
theorem centeredPrimitive_map (β : A →⋆ₐ[ℂ] B) (f : PeriodicFunction T A) :
    centeredPrimitive hT (map β f) = map β (centeredPrimitive hT f) := by
  ext t
  rw [map_apply, centeredPrimitive_apply_eq_integral, centeredPrimitive_apply_eq_integral,
    map_intervalIntegral β (intervalIntegrable_weight f t 0 T)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [map_apply, ← Complex.coe_smul, map_smul]

end PeriodicFunction

namespace LocalNet

open PeriodicFunction

/-- The primitive of mean zero of a local function is local. -/
theorem centeredPrimitive_mem {T : ℝ} {A V : Type*} [CStarAlgebra A] {𝔄 : LocalNet ℂ V A}
    {Z : Finset V} (hcl : IsClosed (𝔄.region Z : Set A)) (hT : 0 < T) {f : PeriodicFunction T A}
    (hf : f ∈ (𝔄.periodic T).region Z) :
    centeredPrimitive hT f ∈ (𝔄.periodic T).region Z :=
  sub_mem (primitive_mem hcl hT hf) (const_mem (mean_mem hcl (primitive_mem hcl hT hf)))

end LocalNet

end ManyBody
