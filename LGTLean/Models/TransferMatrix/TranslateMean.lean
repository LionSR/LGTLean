/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TransferMatrix.TranslationModulus

/-!
# Averages over left translations of square-integrable functions

On a group with a bi-invariant probability measure let `translateMean p h U = ∫ p(Z) h(Z⁻¹ U)` for a
bounded probability density `p`. It differs from `h` in `L²` by at most the modulus of continuity of
`h` on the support of `p` (`LGT.TransferMatrix.integral_sq_translateMean_sub_le`), and it does not
raise the quadratic form `∫ W(V) shiftSq h V` if `W` is a class function
(`LGT.TransferMatrix.integral_mul_shiftSq_translateMean_le`).

The statements mention no gauge theory; they are to be moved to QICLean.
-/

open MeasureTheory Filter

noncomputable section

namespace LGT.TransferMatrix

/-! ### Jensen's inequality for averages of functions of two variables -/

/-- The square integral of a weighted average is at most the weighted average of the square
integrals. -/
theorem integral_sq_mean_le {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
    {μ : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure μ] {p : Ω → ℝ}
    (hp : Measurable p) (hp0 : ∀ z, 0 ≤ p z) {M : ℝ} (hpM : ∀ z, p z ≤ M) (hp1 : ∫ z, p z ∂P = 1)
    {F : Ω × X → ℝ} (hF : Measurable F) (hF2 : Integrable (fun q ↦ F q ^ 2) (P.prod μ)) :
    ∫ x, (∫ z, p z * F (z, x) ∂P) ^ 2 ∂μ ≤ ∫ z, p z * ∫ x, F (z, x) ^ 2 ∂μ ∂P := by
  have hM0 : ∀ z, ‖p z‖ ≤ M := fun z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hp0 z)]; exact hpM z
  have hpF2 : Integrable (fun q : Ω × X ↦ p q.1 * F q ^ 2) (P.prod μ) :=
    hF2.bdd_mul (c := M) (hp.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ hM0 _)
  have hswap : ∫ z, p z * ∫ x, F (z, x) ^ 2 ∂μ ∂P = ∫ x, ∫ z, p z * F (z, x) ^ 2 ∂P ∂μ := by
    simp only [← integral_const_mul]
    exact integral_integral_swap hpF2
  rw [hswap]
  have hpi : Integrable p P := Integrable.of_bound hp.aestronglyMeasurable M
    (Eventually.of_forall hM0)
  refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦ sq_nonneg _)
    hpF2.integral_prod_right ?_
  filter_upwards [hpF2.prod_left_ae] with x hx
  change (∫ z, p z * F (z, x) ∂P) ^ 2 ≤ ∫ z, p z * F (z, x) ^ 2 ∂P
  have hx1 : Integrable (fun z ↦ p z * F (z, x)) P := by
    refine (hpi.add hx).mono' (hp.mul (hF.comp measurable_prodMk_right)).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 z)]
    change p z * |F (z, x)| ≤ p z + p z * F (z, x) ^ 2
    have : |F (z, x)| ≤ 1 + F (z, x) ^ 2 := by
      rw [← sq_abs]; nlinarith [sq_nonneg (|F (z, x)| - 1), abs_nonneg (F (z, x))]
    calc _ ≤ p z * (1 + F (z, x) ^ 2) := mul_le_mul_of_nonneg_left this (hp0 z)
      _ = _ := by ring
  set c := ∫ z, p z * F (z, x) ∂P with hc
  have h0 : 0 ≤ ∫ z, (p z * F (z, x) ^ 2 + (-(2 * c) * (p z * F (z, x)) + c ^ 2 * p z)) ∂P :=
    integral_nonneg fun z ↦ by
      change 0 ≤ p z * F (z, x) ^ 2 + (-(2 * c) * (p z * F (z, x)) + c ^ 2 * p z)
      have e : p z * F (z, x) ^ 2 + (-(2 * c) * (p z * F (z, x)) + c ^ 2 * p z) =
          p z * (F (z, x) - c) ^ 2 := by ring
      rw [e]; exact mul_nonneg (hp0 z) (sq_nonneg _)
  have i1 : Integrable (fun z ↦ -(2 * c) * (p z * F (z, x))) P := hx1.const_mul _
  have i2 : Integrable (fun z ↦ c ^ 2 * p z) P := hpi.const_mul _
  have i3 : Integrable (fun z ↦ -(2 * c) * (p z * F (z, x)) + c ^ 2 * p z) P := i1.add i2
  rw [integral_add hx i3, integral_add i1 i2, integral_const_mul, integral_const_mul, hp1,
    ← hc] at h0
  linarith

/-! ### Averages over translations -/

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {h p : G → ℝ} {M : ℝ}

variable (μ) in
/-- The average of the translates `h (Z⁻¹ U)` with density `p`. -/
def translateMean (p h : G → ℝ) (U : G) : ℝ := ∫ Z, p Z * h (Z⁻¹ * U) ∂μ

omit [MeasurableInv G] [IsProbabilityMeasure μ] in
theorem integral_translate_sub_sq (a b : G) :
    ∫ U, (h (a * U) - h (b * U)) ^ 2 ∂μ = shiftSq μ h (a * b⁻¹) := by
  rw [← integral_sub_sq (a * b⁻¹) b]
  simp only [← mul_assoc, inv_mul_cancel_right]

theorem integrable_translate_prod (hh : Measurable h) (hh2 : Integrable (fun U ↦ h U ^ 2) μ)
    {α β : G → G} (hα : Measurable α) (hβ : Measurable β) :
    Integrable (fun q : G × G ↦ (h (α q.1 * q.2) - h (β q.1 * q.2)) ^ 2) (μ.prod μ) := by
  have hm : Measurable fun q : G × G ↦ (h (α q.1 * q.2) - h (β q.1 * q.2)) ^ 2 :=
    ((hh.comp ((hα.comp measurable_fst).mul measurable_snd)).sub
      (hh.comp ((hβ.comp measurable_fst).mul measurable_snd))).pow_const 2
  have hm2 : Measurable fun Z ↦ shiftSq μ h (α Z * (β Z)⁻¹) :=
    (measurable_shiftSq hh).comp (hα.mul hβ.inv)
  have hb : Integrable (fun Z ↦ shiftSq μ h (α Z * (β Z)⁻¹)) μ :=
    Integrable.of_bound hm2.aestronglyMeasurable (4 * ∫ U, h U ^ 2 ∂μ)
      (Eventually.of_forall fun Z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (shiftSq_nonneg _)]
        exact shiftSq_le hh hh2 _)
  have hs : ∀ Z, Integrable (fun U ↦ (h (α Z * U) - h (β Z * U)) ^ 2) μ := fun Z ↦
    integrable_sub_sq hh hh2 (α Z) (β Z)
  have he : (fun Z ↦ ∫ U, ‖(h (α Z * U) - h (β Z * U)) ^ 2‖ ∂μ) =
      fun Z ↦ shiftSq μ h (α Z * (β Z)⁻¹) := funext fun Z ↦ by
    rw [← integral_translate_sub_sq]
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    exact Real.norm_of_nonneg (sq_nonneg _)
  exact (integrable_prod_iff hm.aestronglyMeasurable).2
    ⟨Eventually.of_forall hs, by rw [he]; exact hb⟩

/-- The average of the differences under two translations. -/
theorem integral_sq_mean_translate_le (hp : Measurable p) (hp0 : ∀ z, 0 ≤ p z)
    (hpM : ∀ z, p z ≤ M) (hp1 : ∫ z, p z ∂μ = 1) (hh : Measurable h)
    (hh2 : Integrable (fun U ↦ h U ^ 2) μ) {α β : G → G} (hα : Measurable α)
    (hβ : Measurable β) :
    ∫ U, (∫ Z, p Z * (h (α Z * U) - h (β Z * U)) ∂μ) ^ 2 ∂μ ≤
      ∫ Z, p Z * shiftSq μ h (α Z * (β Z)⁻¹) ∂μ := by
  have hm : Measurable fun q : G × G ↦ h (α q.1 * q.2) - h (β q.1 * q.2) :=
    (hh.comp ((hα.comp measurable_fst).mul measurable_snd)).sub
      (hh.comp ((hβ.comp measurable_fst).mul measurable_snd))
  have h1 := integral_sq_mean_le (P := μ) (μ := μ) hp hp0 hpM hp1 hm
    (integrable_translate_prod hh hh2 hα hβ)
  simpa only [integral_translate_sub_sq] using h1

variable [μ.IsMulRightInvariant] [μ.IsInvInvariant]

theorem integrable_mul_translate (hp : Measurable p) (hp0 : ∀ z, 0 ≤ p z) (hpM : ∀ z, p z ≤ M)
    (hh : Integrable h μ) (V : G) : Integrable (fun Z ↦ p Z * h (Z⁻¹ * V)) μ := by
  have h3 := ((measurePreserving_mul_right μ V).comp
    (Measure.measurePreserving_inv μ)).integrable_comp_of_integrable hh
  refine h3.bdd_mul (c := M) hp.aestronglyMeasurable (Eventually.of_forall fun Z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hp0 Z)]
  exact hpM Z

omit [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] in
variable (μ) in
theorem integral_mul_inv_translate (k h : G → ℝ) (U : G) :
    ∫ V, k (U * V⁻¹) * h V ∂μ = ∫ Z, k Z * h (Z⁻¹ * U) ∂μ := by
  have h1 := integral_mul_right_eq_self (μ := μ) (fun V ↦ k (U * V⁻¹) * h V) U
  have h2 := integral_inv_eq_self (fun V ↦ k (U * (V * U)⁻¹) * h (V * U)) μ
  rw [← h1, ← h2]
  simp only [mul_inv_rev, inv_inv, mul_inv_cancel_left]

omit [IsProbabilityMeasure μ] [μ.IsInvInvariant] [MeasurableInv G] in
variable (μ) in
theorem integral_mul_inv_conj (k : G → ℝ) (hk : ∀ a U, k (a * U * a⁻¹) = k U) (a b : G)
    (hh : ∀ V, h (a * V * b⁻¹) = h V) (U : G) :
    ∫ V, k (a * U * b⁻¹ * V⁻¹) * h V ∂μ = ∫ V, k (U * V⁻¹) * h V ∂μ := by
  have h1 := integral_mul_right_eq_self (μ := μ) (fun V ↦ k (a * U * b⁻¹ * V⁻¹) * h V) b⁻¹
  have h2 := integral_mul_left_eq_self (μ := μ)
    (fun V ↦ k (a * U * b⁻¹ * (V * b⁻¹)⁻¹) * h (V * b⁻¹)) a
  rw [← h1, ← h2]
  refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
  have e : a * U * b⁻¹ * (a * V * b⁻¹)⁻¹ = a * (U * V⁻¹) * a⁻¹ := by group
  simp only [hh, e, hk]

omit [MeasurableMul₂ G] [MeasurableInv G] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  [μ.IsInvInvariant] in
theorem integrable_of_sq (hh : Measurable h) (hh2 : Integrable (fun U ↦ h U ^ 2) μ) :
    Integrable h μ := by
  refine ((integrable_const (1 : ℝ)).add hh2).mono' hh.aestronglyMeasurable
    (Eventually.of_forall fun U ↦ ?_)
  rw [Real.norm_eq_abs]
  change |h U| ≤ 1 + h U ^ 2
  rw [← sq_abs]; nlinarith [sq_nonneg (|h U| - 1), abs_nonneg (h U)]

/-- **The average is close to the function** in terms of its modulus of continuity. -/
theorem integral_sq_translateMean_sub_le (hp : Measurable p) (hp0 : ∀ z, 0 ≤ p z)
    (hpM : ∀ z, p z ≤ M) (hp1 : ∫ z, p z ∂μ = 1) (hh : Measurable h)
    (hh2 : Integrable (fun U ↦ h U ^ 2) μ) {c : ℝ} (hc : ∀ Z, p Z ≠ 0 → shiftSq μ h Z ≤ c) :
    ∫ U, (translateMean μ p h U - h U) ^ 2 ∂μ ≤ c := by
  have hpi : Integrable p μ := Integrable.of_bound hp.aestronglyMeasurable M
    (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hp0 z)]; exact hpM z)
  have h1 := integral_sq_mean_translate_le hp hp0 hpM hp1 hh hh2 (α := fun Z ↦ Z⁻¹)
    (β := fun _ ↦ 1) measurable_inv measurable_const
  have e : ∀ U, translateMean μ p h U - h U =
      ∫ Z, p Z * (h (Z⁻¹ * U) - h (1 * U)) ∂μ := fun U ↦ by
    simp only [one_mul, mul_sub]
    rw [integral_sub (integrable_mul_translate hp hp0 hpM (integrable_of_sq hh hh2) U)
      (hpi.mul_const _), integral_mul_const, hp1, one_mul, translateMean]
  simp only [e]
  refine h1.trans ?_
  calc _ ≤ ∫ Z, p Z * c ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun Z ↦
          mul_nonneg (hp0 Z) (shiftSq_nonneg _)) (hpi.mul_const _)
          (Eventually.of_forall fun Z ↦ ?_)
        change p Z * shiftSq μ h (Z⁻¹ * 1⁻¹) ≤ p Z * c
        by_cases hZ : p Z = 0
        · rw [hZ, zero_mul, zero_mul]
        · rw [inv_one, mul_one, shiftSq_inv]
          exact mul_le_mul_of_nonneg_left (hc Z hZ) (hp0 Z)
    _ = c := by rw [integral_mul_const, hp1, one_mul]

/-- **The average does not raise a quadratic form `∫ W(V) shiftSq h V`** with a class function
`W ≥ 0`. -/
theorem integral_mul_shiftSq_translateMean_le (hp : Measurable p) (hp0 : ∀ z, 0 ≤ p z)
    (hpM : ∀ z, p z ≤ M) (hp1 : ∫ z, p z ∂μ = 1) (hh : Measurable h)
    (hh2 : Integrable (fun U ↦ h U ^ 2) μ) {W : G → ℝ} (hW : Measurable W) (hW0 : ∀ V, 0 ≤ W V)
    {K : ℝ} (hWK : ∀ V, W V ≤ K) (hconj : ∀ g V, W (g * V * g⁻¹) = W V) :
    ∫ V, W V * shiftSq μ (translateMean μ p h) V ∂μ ≤ ∫ V, W V * shiftSq μ h V ∂μ := by
  set s := shiftSq μ h with hs
  have hsm : Measurable s := measurable_shiftSq hh
  have hs0 : ∀ V, 0 ≤ s V := fun V ↦ shiftSq_nonneg V
  -- one translation
  have h1 : ∀ V, shiftSq μ (translateMean μ p h) V ≤
      ∫ Z, p Z * s (Z⁻¹ * V * (Z⁻¹)⁻¹) ∂μ := fun V ↦ by
    refine le_trans (le_of_eq ?_) (integral_sq_mean_translate_le hp hp0 hpM hp1 hh hh2
      (α := fun Z ↦ Z⁻¹ * V) (β := fun Z ↦ Z⁻¹) (measurable_inv.mul_const _) measurable_inv)
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    have i1 := integrable_mul_translate hp hp0 hpM (integrable_of_sq hh hh2) (V * U)
    have i2 := integrable_mul_translate hp hp0 hpM (integrable_of_sq hh hh2) U
    simp only [translateMean, mul_sub, mul_assoc]
    rw [integral_sub i1 i2]
  set N := 4 * ∫ U, h U ^ 2 ∂μ with hN
  have hsN : ∀ V, s V ≤ N := shiftSq_le hh hh2
  have hN0 : 0 ≤ N := (hs0 1).trans (hsN 1)
  have hK0 : 0 ≤ K := (hW0 1).trans (hWK 1)
  have hM0 : 0 ≤ M := (hp0 1).trans (hpM 1)
  have hj : Integrable (fun q : G × G ↦ W q.1 * (p q.2 * s (q.2⁻¹ * q.1 * (q.2⁻¹)⁻¹)))
      (μ.prod μ) := by
    refine Integrable.of_bound ((hW.comp measurable_fst).mul ((hp.comp measurable_snd).mul
      (hsm.comp ((measurable_snd.inv.mul measurable_fst).mul
        measurable_snd.inv.inv)))).aestronglyMeasurable (K * (M * N))
          (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW0 _) (mul_nonneg (hp0 _) (hs0 _)))]
    exact mul_le_mul (hWK _) (mul_le_mul (hpM _) (hsN _) (hs0 _) hM0)
      (mul_nonneg (hp0 _) (hs0 _)) hK0
  have hc : ∀ Z, ∫ V, W V * s (Z⁻¹ * V * (Z⁻¹)⁻¹) ∂μ = ∫ V, W V * s V ∂μ := fun Z ↦ by
    have e1 := integral_mul_right_eq_self (μ := μ) (fun V ↦ W V * s V) (Z⁻¹)⁻¹
    have e2 := integral_mul_left_eq_self (μ := μ)
      (fun V ↦ W (V * (Z⁻¹)⁻¹) * s (V * (Z⁻¹)⁻¹)) Z⁻¹
    rw [← e1, ← e2]
    refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
    simp only [hconj Z⁻¹ V]
  calc _ ≤ ∫ V, ∫ Z, W V * (p Z * s (Z⁻¹ * V * (Z⁻¹)⁻¹)) ∂μ ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun V ↦
          mul_nonneg (hW0 V) (integral_nonneg fun _ ↦ sq_nonneg _)) hj.integral_prod_left
          (Eventually.of_forall fun V ↦ ?_)
        simp only [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (h1 V) (hW0 V)
    _ = ∫ Z, ∫ V, W V * (p Z * s (Z⁻¹ * V * (Z⁻¹)⁻¹)) ∂μ ∂μ := integral_integral_swap hj
    _ = ∫ Z, p Z * ∫ V, W V * s V ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun Z ↦ ?_)
        simp only [mul_left_comm (W _), integral_const_mul, hc]
    _ = _ := by rw [integral_mul_const, hp1, one_mul]

end LGT.TransferMatrix
