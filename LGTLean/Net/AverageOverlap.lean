/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DensityForm

/-!
# An average that leaves a set and a function on this set

Let the transformations `act k` of `X` preserve the measure, let `k` have a probability law `κ`, and
let the mean product `∫ dk ∫ dx H(x) G(act k x)` be symmetric in `H` and `G`, for instance for a
group and a law that is invariant under `k ↦ k⁻¹` (`LGT.averageSymm_of_inv`). Let `S ⊆ X` be a set
such that from every point the transformation leads into `S` with a probability of at most `θ`.

`LGT.averageGain_add_le`: **the mean product of `F ≥ 0` with its transforms and the integral of `F²`
over `S` have at most the sum `(1 + 2 √θ) ∫ F²`.** So a function cannot be nearly invariant and
nearly supported on `S`. The average need not be a projection or a positive operator.

*Proof.* Write `F = u + v`, `u` the part on `S`. By the inequality of Cauchy and Schwarz the mean
product of any `H` with the transforms of `u` is at most `√θ ‖H‖ ‖u‖`, and that of `v` with its own
transforms is at most `‖v‖²`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LGT

variable {K X : Type*} [MeasurableSpace K] [MeasurableSpace X] {π : Measure X} {κ : Measure K}
  {act : K → X → X}

/-- **The mean product is symmetric.** -/
def AverageSymm (π : Measure X) (κ : Measure K) (act : K → X → X) : Prop :=
  ∀ {H G : X → ℝ≥0∞}, Measurable H → Measurable G →
    ∫⁻ k, ∫⁻ x, H x * G (act k x) ∂π ∂κ = ∫⁻ k, ∫⁻ x, G x * H (act k x) ∂π ∂κ

/-- Transformations by a group, with a law that is invariant under the inversion. -/
theorem averageSymm_of_inv [SFinite π] [Group K] (hact : ∀ k, MeasurePreserving (act k) π π)
    (hm : Measurable fun p : K × X ↦ act p.1 p.2) (hinv : ∀ k x, act k⁻¹ (act k x) = x)
    (hκ : ∀ {φ : K → ℝ≥0∞}, Measurable φ → ∫⁻ k, φ k⁻¹ ∂κ = ∫⁻ k, φ k ∂κ) :
    AverageSymm π κ act := fun {H G} hH hG ↦ by
  have h1 : Measurable fun k ↦ ∫⁻ x, G x * H (act k x) ∂π :=
    ((hG.comp measurable_snd).mul (hH.comp hm)).lintegral_prod_right'
  rw [← hκ h1]
  refine lintegral_congr fun k ↦ ?_
  have h2 : Measurable fun x ↦ G x * H (act k⁻¹ x) := hG.mul (hH.comp (hact _).measurable)
  rw [← (hact k).lintegral_comp h2]
  refine lintegral_congr fun x ↦ ?_
  rw [hinv, mul_comm]

/-- The average with a density, by a law. -/
theorem densityAverageGain_eq_averageGain [SFinite π] {ν : K → ℝ≥0∞} (hν : Measurable ν)
    (hm : Measurable fun p : K × X ↦ act p.1 p.2) {F : X → ℝ≥0∞} (hF : Measurable F) :
    densityAverageGain π κ ν act F = averageGain π (κ.withDensity ν) act F := by
  have h1 : Measurable fun k ↦ ∫⁻ x, F x * F (act k x) ∂π :=
    ((hF.comp measurable_snd).mul (hF.comp hm)).lintegral_prod_right'
  rw [averageGain, lintegral_withDensity_eq_lintegral_mul _ hν h1]
  rfl

section Overlap

variable [SFinite π] [IsProbabilityMeasure κ] (hact : ∀ k, MeasurePreserving (act k) π π)
  (hm : Measurable fun p : K × X ↦ act p.1 p.2) {S : Set X} (hS : MeasurableSet S) {θ : ℝ≥0∞}
  (hθ : ∀ x, κ {k | act k x ∈ S} ≤ θ)

include hact hm hS hθ in
/-- A function and the transforms of a function with support in `S`. -/
theorem lintegral_mul_act_supported_le {H u : X → ℝ≥0∞} (hH : Measurable H) (hu : Measurable u)
    (hu0 : ∀ x ∉ S, u x = 0) : ∫⁻ k, ∫⁻ x, H x * u (act k x) ∂π ∂κ ≤
      (θ * ∫⁻ x, H x ^ 2 ∂π) ^ (1 / 2 : ℝ) * (∫⁻ x, u x ^ 2 ∂π) ^ (1 / 2 : ℝ) := by
  have hmS : MeasurableSet {p : K × X | act p.1 p.2 ∈ S} := hm hS
  set I : K × X → ℝ≥0∞ := {p : K × X | act p.1 p.2 ∈ S}.indicator 1 with hI
  have hIm : Measurable I := measurable_one.indicator hmS
  have h1 : Measurable fun p : K × X ↦ H p.2 * I p := (hH.comp measurable_snd).mul hIm
  have h2 : Measurable fun p : K × X ↦ u (act p.1 p.2) := hu.comp hm
  have h3 : ∀ p : K × X, H p.2 * u (act p.1 p.2) = H p.2 * I p * u (act p.1 p.2) := fun p ↦ by
    by_cases hp : act p.1 p.2 ∈ S
    · rw [hI, Set.indicator_of_mem (show p ∈ {p : K × X | act p.1 p.2 ∈ S} from hp), Pi.one_apply,
        mul_one]
    · rw [hu0 _ hp, mul_zero, mul_zero]
  have h4 : ∫⁻ k, ∫⁻ x, H x * u (act k x) ∂π ∂κ =
      ∫⁻ p, H p.2 * I p * u (act p.1 p.2) ∂κ.prod π := by
    have h5 : Measurable fun p : K × X ↦ H p.2 * I p * u (act p.1 p.2) := h1.mul h2
    rw [lintegral_prod _ h5.aemeasurable]
    exact lintegral_congr fun k ↦ lintegral_congr fun x ↦ h3 (k, x)
  rw [h4]
  refine (lintegral_mul_le_sqrt h1.aemeasurable h2.aemeasurable).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by norm_num)) (le_of_eq ?_))
  · rw [lintegral_prod_symm _ (h1.pow_const 2).aemeasurable, ← lintegral_const_mul _
      (hH.pow_const 2)]
    refine lintegral_mono fun x ↦ ?_
    have h5 : ∀ k, (H x * I (k, x)) ^ 2 = H x ^ 2 * {k | act k x ∈ S}.indicator 1 k := fun k ↦ by
      by_cases hk : act k x ∈ S <;> simp [hI, Set.indicator, hk]
    have h6 : MeasurableSet {k | act k x ∈ S} := measurable_prodMk_right hmS
    simp only [h5]
    rw [lintegral_const_mul _ (measurable_one.indicator h6), lintegral_indicator_one h6, mul_comm]
    exact mul_le_mul_left (hθ x) _
  · congr 1
    rw [lintegral_prod _ (h2.pow_const 2).aemeasurable]
    have h5 : ∀ k, ∫⁻ x, u (act k x) ^ 2 ∂π = ∫⁻ x, u x ^ 2 ∂π := fun k ↦
      (hact k).lintegral_comp (hu.pow_const 2)
    simp only [h5, lintegral_const, measure_univ, mul_one]

include hact hm hS hθ in
/-- **A function is not both nearly invariant and nearly supported on `S`.** -/
theorem averageGain_add_le (hsymm : AverageSymm π κ act) (hθt : θ ≠ ∞) {F : X → ℝ≥0∞}
    (hF : Measurable F) (hN : ∫⁻ x, F x ^ 2 ∂π ≠ ∞) :
    (averageGain π κ act F).toReal + (∫⁻ x in S, F x ^ 2 ∂π).toReal ≤
      (1 + 2 * √θ.toReal) * (∫⁻ x, F x ^ 2 ∂π).toReal := by
  set u := S.indicator F with hu
  set v := Sᶜ.indicator F with hv
  have hum : Measurable u := hF.indicator hS
  have hvm : Measurable v := hF.indicator hS.compl
  have hu0 : ∀ x ∉ S, u x = 0 := fun x hx ↦ Set.indicator_of_notMem hx _
  have hFuv : ∀ x, F x = u x + v x := fun x ↦ (congrFun (S.indicator_self_add_compl F) x).symm
  have hsq : ∀ (T : Set X) x, T.indicator F x ^ 2 = T.indicator (fun x ↦ F x ^ 2) x := fun T x ↦ by
    by_cases hx : x ∈ T <;> simp [hx]
  have hU : ∫⁻ x, u x ^ 2 ∂π = ∫⁻ x in S, F x ^ 2 ∂π := by
    simp only [hu, hsq]
    exact lintegral_indicator hS _
  have hV : ∫⁻ x, v x ^ 2 ∂π = ∫⁻ x in Sᶜ, F x ^ 2 ∂π := by
    simp only [hv, hsq]
    exact lintegral_indicator hS.compl _
  have hsum := lintegral_add_compl (μ := π) (fun x ↦ F x ^ 2) hS
  rw [← hU, ← hV] at hsum
  rw [← hU]
  set a := ∫⁻ x, u x ^ 2 ∂π with ha
  set b := ∫⁻ x, v x ^ 2 ∂π with hb
  have hat : a ≠ ∞ := ne_top_of_le_ne_top hN (hsum ▸ le_self_add)
  have hbt : b ≠ ∞ := ne_top_of_le_ne_top hN (hsum ▸ le_add_self)
  -- the four parts
  have hmul : ∀ {H G : X → ℝ≥0∞}, Measurable H → Measurable G →
      (∀ k, Measurable fun x ↦ H x * G (act k x)) ∧
        Measurable fun k ↦ ∫⁻ x, H x * G (act k x) ∂π := fun hH hG ↦
    ⟨fun k ↦ hH.mul (hG.comp (hact k).measurable),
      ((hH.comp measurable_snd).mul (hG.comp hm)).lintegral_prod_right'⟩
  have hsplit : averageGain π κ act F = (∫⁻ k, ∫⁻ x, u x * u (act k x) ∂π ∂κ +
      ∫⁻ k, ∫⁻ x, v x * u (act k x) ∂π ∂κ) + (∫⁻ k, ∫⁻ x, u x * v (act k x) ∂π ∂κ +
        ∫⁻ k, ∫⁻ x, v x * v (act k x) ∂π ∂κ) := by
    have m1 : Measurable fun k ↦ ∫⁻ x, u x * u (act k x) ∂π + ∫⁻ x, v x * u (act k x) ∂π :=
      (hmul hum hum).2.add (hmul hvm hum).2
    have m2 : ∀ k, Measurable fun x ↦ u x * u (act k x) + v x * u (act k x) := fun k ↦
      ((hmul hum hum).1 k).add ((hmul hvm hum).1 k)
    rw [← lintegral_add_left (hmul hum hum).2, ← lintegral_add_left (hmul hum hvm).2,
      ← lintegral_add_left m1, averageGain]
    refine lintegral_congr fun k ↦ ?_
    rw [← lintegral_add_left ((hmul hum hum).1 k), ← lintegral_add_left ((hmul hum hvm).1 k),
      ← lintegral_add_left (m2 k)]
    refine lintegral_congr fun x ↦ ?_
    simp only [hFuv]
    ring
  have h1 := lintegral_mul_act_supported_le hact hm hS hθ hum hum hu0
  have h2 := lintegral_mul_act_supported_le hact hm hS hθ hvm hum hu0
  have h3 : ∫⁻ k, ∫⁻ x, v x * v (act k x) ∂π ∂κ ≤ b := by
    refine (lintegral_mono fun k ↦ lintegral_mul_act_le hact hvm k).trans (le_of_eq ?_)
    rw [lintegral_const, measure_univ, mul_one]
  rw [hsymm hum hvm] at hsplit
  have hroot : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)).toReal = √x.toReal := fun x ↦ by
    rw [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]
  have hfin : ∀ x : ℝ≥0∞, x ≠ ∞ → (θ * x) ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) ≠ ∞ := fun x hx ↦
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top hθt hx))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hat)
  have h1' := ENNReal.toReal_mono (hfin a hat) h1
  have h2' := ENNReal.toReal_mono (hfin b hbt) h2
  have h3' := ENNReal.toReal_mono hbt h3
  rw [ENNReal.toReal_mul, hroot, hroot, ENNReal.toReal_mul, Real.sqrt_mul ENNReal.toReal_nonneg]
    at h1' h2'
  have t1 := ne_top_of_le_ne_top (hfin a hat) h1
  have t2 := ne_top_of_le_ne_top (hfin b hbt) h2
  have t3 := ne_top_of_le_ne_top hbt h3
  rw [hsplit, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨t1, t2⟩) (ENNReal.add_ne_top.2 ⟨t2, t3⟩),
    ENNReal.toReal_add t1 t2, ENNReal.toReal_add t2 t3, ← hsum, ENNReal.toReal_add hat hbt]
  have ra := Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := a))
  have rb := Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := b))
  have rt := Real.sqrt_nonneg θ.toReal
  nlinarith [mul_nonneg rt (sq_nonneg (√a.toReal - √b.toReal)),
    mul_nonneg rt (ENNReal.toReal_nonneg (a := b)), mul_nonneg rt (ENNReal.toReal_nonneg (a := a))]

end Overlap

/-- **Two families of numbers with a lower bound for the sums of neighbours**: every `p` has `r`
neighbours and every `i` has `k`, so the means have the same lower bound. -/
theorem le_mean_add_mean {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [Nonempty ι]
    [Nonempty κ] {S : κ → Finset ι} {r k : ℕ} (hr : 0 < r) (hS : ∀ p, (S p).card = r)
    (hk : ∀ i, (Finset.univ.filter fun p ↦ i ∈ S p).card = k) {x : ι → ℝ} {y : κ → ℝ} {t : ℝ}
    (h : ∀ p, ∀ i ∈ S p, t ≤ x i + y p) :
    t ≤ (∑ i, x i) / Fintype.card ι + (∑ p, y p) / Fintype.card κ := by
  have hsum : ∀ (A : κ → ℝ) (B : ι → ℝ),
      ∑ p, ∑ i ∈ S p, (B i + A p) = r * ∑ p, A p + k * ∑ i, B i := fun A B ↦ by
    simp only [Finset.sum_add_distrib, Finset.sum_const, hS, nsmul_eq_mul]
    rw [← Finset.mul_sum, add_comm]
    congr 1
    have h1 : ∀ p, ∑ i ∈ S p, B i = ∑ i, if i ∈ S p then B i else 0 := fun p ↦ by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp only [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, hk, nsmul_eq_mul]
  have hcard : (r * Fintype.card κ : ℝ) = k * Fintype.card ι := by
    have h1 := hsum (fun _ ↦ 1) fun _ ↦ 0
    have h2 := hsum (fun _ ↦ 0) fun _ ↦ 1
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_zero, add_zero,
      zero_add] at h1 h2
    linarith
  have h1 : ∑ p, ∑ _i ∈ S p, t ≤ ∑ p, ∑ i ∈ S p, (x i + y p) :=
    Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun i hi ↦ h p i hi
  rw [hsum] at h1
  simp only [Finset.sum_const, hS, Finset.card_univ, nsmul_eq_mul] at h1
  have hκ : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hι : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rw [div_add_div _ _ hι.ne' hκ.ne', le_div_iff₀ (mul_pos hι hκ)]
  refine le_of_mul_le_mul_left ?_ hr0
  calc (r : ℝ) * (t * (Fintype.card ι * Fintype.card κ)) =
        Fintype.card ι * (Fintype.card κ * (r * t)) := by ring
    _ ≤ Fintype.card ι * (r * ∑ p, y p + k * ∑ i, x i) := mul_le_mul_of_nonneg_left h1 hι.le
    _ = Fintype.card ι * r * ∑ p, y p + (k * Fintype.card ι) * ∑ i, x i := by ring
    _ = _ := by rw [← hcard]; ring

end LGT

end
