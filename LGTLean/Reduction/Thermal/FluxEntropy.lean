/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Thermal.MutualInformation
import QICLean.Entropy.Classical.ProbabilityEntropyConcentration

/-!
# The entropy of an integer label

The mutual information of a Gibbs state with a constraint is the entropy of the label up to the
energy across the cut (`LGT.Thermal.mutualInformation_constrainedGibbs_le`). This file bounds the
entropy of a label that is a family of integers `d_u`, or of elements of a finite group, of which
only those with `u` in a finite set `∂` vary.

* `LGT.Thermal.labelEntropy_le`: the classical variational principle,
  `H(p) ≤ ⟨E⟩ + log ∑_q e^{-E q}` for every function `E` of the label.
* `LGT.Thermal.labelEntropy_le_sum_log`: **for integer labels**
  `H(p) ≤ ∑_{u ∈ ∂} (1 + log (3 + 2 ⟨|d_u|⟩))`, which grows with the logarithm of the mean absolute
  value of the label only.
* `LGT.Thermal.labelEntropy_le_card_mul_log`: for labels in a finite group, `H(p) ≤ |∂| log |G|`.

The file mentions no gauge theory and moves to QICLean with the other files on the entropy of
sectors.
-/

open scoped Matrix ComplexOrder MatrixOrder
open Matrix

noncomputable section

namespace LGT

namespace Thermal

/-- **The classical variational principle**: `H(p) ≤ ∑ p E + log ∑ e^{-E}`. -/
theorem sum_negMulLog_le {Q : Type*} {s : Finset Q} {p : Q → ℝ} (hp : ∀ q ∈ s, 0 ≤ p q)
    (hp1 : ∑ q ∈ s, p q = 1) (E : Q → ℝ) :
    ∑ q ∈ s, Real.negMulLog (p q) ≤
      ∑ q ∈ s, p q * E q + Real.log (∑ q ∈ s, Real.exp (-E q)) := by
  set Z := ∑ q ∈ s, Real.exp (-E q)
  have hs : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hp1
  have hZ : 0 < Z := Finset.sum_pos (fun q _ ↦ Real.exp_pos _) hs
  have h1 (q : Q) (hq : q ∈ s) : Real.negMulLog (p q) ≤
      p q * E q + p q * Real.log Z + (Real.exp (-E q) / Z - p q) := by
    rcases (hp q hq).eq_or_lt with h0 | h0
    · rw [← h0]
      simp only [Real.negMulLog_zero, zero_mul, zero_add, sub_zero]
      positivity
    · have h2 := Real.log_le_sub_one_of_pos (x := Real.exp (-E q) / Z / p q) (by positivity)
      rw [Real.log_div (by positivity) h0.ne', Real.log_div (Real.exp_pos _).ne' hZ.ne',
        Real.log_exp] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 h0.le
      have h4 : p q * (Real.exp (-E q) / Z / p q - 1) = Real.exp (-E q) / Z - p q := by
        field_simp
      rw [h4] at h3
      rw [Real.negMulLog]
      linarith
  refine (Finset.sum_le_sum h1).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_div, hp1, div_self hZ.ne', one_mul, sub_self, add_zero]

/-- A finite sum of a geometric series on the integers: `∑_n e^{-a|n|} ≤ 1 + 2 / a`. -/
theorem sum_exp_neg_abs_le {a : ℝ} (ha : 0 < a) (T : Finset ℤ) :
    ∑ n ∈ T, Real.exp (-(a * |(n : ℝ)|)) ≤ 1 + 2 / a := by
  set r := Real.exp (-a) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h (n : ℕ) : Real.exp (-(a * n)) = r ^ n := by
    rw [hr, ← Real.exp_nat_mul]
    ring_nf
  have h1 : HasSum (fun n : ℕ ↦ Real.exp (-(a * |((n : ℤ) : ℝ)|))) (1 - r)⁻¹ := by
    refine (hasSum_geometric_of_lt_one hr0.le hr1).congr_fun fun n ↦ ?_
    rw [Int.cast_natCast, Nat.abs_cast, h]
  have h2 : HasSum (fun n : ℕ ↦ Real.exp (-(a * |((-((n : ℤ) + 1) : ℤ) : ℝ)|)))
      (r * (1 - r)⁻¹) := by
    refine ((hasSum_geometric_of_lt_one hr0.le hr1).mul_left r).congr_fun fun n ↦ ?_
    have h' : |((-((n : ℤ) + 1) : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
      rw [Int.cast_neg, abs_neg]
      push_cast
      exact abs_of_nonneg (by positivity)
    rw [h', h, pow_succ']
  have h3 := sum_le_hasSum (f := fun n : ℤ ↦ Real.exp (-(a * |(n : ℝ)|))) T
    (fun n _ ↦ (Real.exp_pos _).le) (HasSum.of_nat_of_neg_add_one h1 h2)
  refine h3.trans ?_
  have h4 : r * (1 + a) ≤ 1 := by
    have := Real.add_one_le_exp a
    calc r * (1 + a) ≤ r * Real.exp a := by gcongr; linarith
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h5 : 0 < 1 - r := by linarith
  rw [← one_add_mul, ← div_eq_mul_inv, div_le_iff₀ h5]
  have h6 : (1 + 2 / a) * (1 - r) = 1 + r + (2 / a) * (1 - r * (1 + a)) := by
    field_simp
    ring
  rw [h6]
  nlinarith [mul_nonneg (div_pos two_pos ha).le (by linarith : 0 ≤ 1 - r * (1 + a))]

section Label

variable {a b Q : Type*} [Fintype a] [Fintype b] [DecidableEq Q] {f : a → Q}
  {ρ : Matrix (a × b) (a × b) ℂ}

theorem labelProb_nonneg (hρ : ρ.PosSemidef) (q : Q) : 0 ≤ labelProb f ρ q :=
  Finset.sum_nonneg fun x _ ↦ (Complex.nonneg_iff.1 (hρ.partialTraceRight.diag_nonneg (i := x))).1

/-- **The mean value of a function of the label.** -/
theorem sum_labelProb_mul (E : Q → ℝ) :
    ∑ q ∈ Finset.univ.image f, labelProb f ρ q * E q = ∑ z, (ρ z z).re * E (f z.1) := by
  have h (x : a) :
      (partialTraceRight ρ x x).re * E (f x) = ∑ y, (ρ (x, y) (x, y)).re * E (f x) := by
    rw [← Finset.sum_mul, ← Complex.re_sum]
    rfl
  rw [Fintype.sum_prod_type]
  simp only [← h, labelProb, Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ.image f)
    fun x _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ x)]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
  rw [(Finset.mem_filter.1 hx).2]

theorem sum_labelProb (htr : ρ.trace = 1) : ∑ q ∈ Finset.univ.image f, labelProb f ρ q = 1 := by
  have h := sum_labelProb_mul (f := f) (ρ := ρ) fun _ ↦ 1
  simp only [mul_one] at h
  rw [h, ← Complex.re_sum]
  exact congrArg Complex.re htr

/-- The labels that occur. -/
def labelSupport (f : a → Q) (ρ : Matrix (a × b) (a × b) ℂ) : Finset Q :=
  (Finset.univ.image f).filter fun q ↦ labelProb f ρ q ≠ 0

theorem sum_labelSupport (F : Q → ℝ → ℝ) (hF : ∀ q, F q 0 = 0) :
    ∑ q ∈ labelSupport f ρ, F q (labelProb f ρ q) =
      ∑ q ∈ Finset.univ.image f, F q (labelProb f ρ q) :=
  Finset.sum_filter_of_ne fun q _ h h0 ↦ h (by rw [h0, hF])

theorem labelSupport_nonempty (htr : ρ.trace = 1) : (labelSupport f ρ).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h0
  have h := sum_labelProb (f := f) htr
  rw [← sum_labelSupport (fun _ p ↦ p) fun _ ↦ rfl, h0, Finset.sum_empty] at h
  exact zero_ne_one h

/-- A label that occurs is the label of a pair of basis vectors that occurs. -/
theorem exists_of_mem_labelSupport {q : Q} (hq : q ∈ labelSupport f ρ) :
    ∃ x y, f x = q ∧ ρ (x, y) (x, y) ≠ 0 := by
  obtain ⟨x, hx, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Finset.mem_filter.1 hq).2
  by_contra h'
  push Not at h'
  refine h ?_
  rw [partialTraceRight_apply, Finset.sum_eq_zero fun y _ ↦ h' x y (Finset.mem_filter.1 hx).2]
  exact Complex.zero_re

/-- **The entropy of the label is at most `⟨E⟩ + log ∑_q e^{-E q}`** for every function `E` of the
label. The sum is over the labels that occur. -/
theorem labelEntropy_le (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (E : Q → ℝ) :
    labelEntropy f ρ ≤ ∑ z, (ρ z z).re * E (f z.1) +
      Real.log (∑ q ∈ labelSupport f ρ, Real.exp (-E q)) := by
  rw [← sum_labelProb_mul, labelEntropy, ← sum_labelSupport (fun _ ↦ Real.negMulLog)
    fun _ ↦ Real.negMulLog_zero, ← sum_labelSupport (fun q p ↦ p * E q) fun _ ↦ zero_mul _]
  refine sum_negMulLog_le (fun q _ ↦ labelProb_nonneg hρ q) ?_ E
  rw [sum_labelSupport (fun _ p ↦ p) fun _ ↦ rfl]
  exact sum_labelProb htr

end Label

/-- A sum over functions of which only the values on `R` vary. -/
theorem sum_prod_le_of_eqOn {U G : Type*} [DecidableEq G] {R : Finset U} {T : Finset (U → G)}
    (hR : ∀ u ∉ R, ∀ q ∈ T, ∀ q' ∈ T, q u = q' u) {w : U → G → ℝ} (hw : ∀ u g, 0 ≤ w u g) :
    ∑ q ∈ T, ∏ u ∈ R, w u (q u) ≤ ∏ u ∈ R, ∑ g ∈ T.image fun q ↦ q u, w u g := by
  classical
  have hinj : Set.InjOn (fun (q : U → G) (u : U) (_ : u ∈ R) ↦ q u) T := by
    intro q hq q' hq' h
    funext u
    by_cases hu : u ∈ R
    · exact congrFun (congrFun h u) hu
    · exact hR u hu q hq q' hq'
  rw [Finset.prod_sum]
  calc ∑ q ∈ T, ∏ u ∈ R, w u (q u)
      = ∑ p ∈ T.image fun (q : U → G) (u : U) (_ : u ∈ R) ↦ q u,
          ∏ u ∈ R.attach, w u.1 (p u.1 u.2) := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl fun q _ ↦ (Finset.prod_attach R fun u ↦ w u (q u)).symm
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p _ _ ↦
          Finset.prod_nonneg fun u _ ↦ hw _ _
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
        exact Finset.mem_pi.2 fun u _ ↦ Finset.mem_image_of_mem _ hq

section Family

variable {a b U G : Type*} [Fintype a] [Fintype b] [Fintype U] [DecidableEq G]
  {f : a → U → G} {ρ : Matrix (a × b) (a × b) ℂ} {R : Finset U}

/-- **The entropy of a label with values in a finite group** is at most `log |G|` for every
component that varies. -/
theorem labelEntropy_le_card_mul_log [Fintype G] (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hR : ∀ u ∉ R, ∀ q ∈ labelSupport f ρ, ∀ q' ∈ labelSupport f ρ, q u = q' u) :
    labelEntropy f ρ ≤ R.card * Real.log (Fintype.card G) := by
  have h1 := sum_prod_le_of_eqOn hR (w := fun _ _ ↦ (1 : ℝ)) fun _ _ ↦ zero_le_one
  simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  have h2 : ∏ u ∈ R, (((labelSupport f ρ).image fun q ↦ q u).card : ℝ) ≤
      (Fintype.card G : ℝ) ^ R.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun u _ ↦
      Nat.cast_le.2 (Finset.card_le_univ _)
  have h3 := labelEntropy_le hρ htr (f := f) fun _ ↦ 0
  simp only [mul_zero, Finset.sum_const_zero, zero_add, neg_zero, Real.exp_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one] at h3
  refine h3.trans ?_
  rw [← Real.log_pow]
  exact Real.log_le_log (Nat.cast_pos.2 (labelSupport_nonempty htr).card_pos) (h1.trans h2)

end Family

section Integer

variable {a b U : Type*} [Fintype a] [Fintype b] [Fintype U] {f : a → U → ℤ}
  {ρ : Matrix (a × b) (a × b) ℂ} {R : Finset U}

/-- **The mean absolute value of the component `u` of the label**, `⟨|d_u|⟩`. -/
def labelAbs (f : a → U → ℤ) (ρ : Matrix (a × b) (a × b) ℂ) (u : U) : ℝ :=
  ∑ z, (ρ z z).re * |(f z.1 u : ℝ)|

omit [Fintype U] in
theorem labelAbs_nonneg (hρ : ρ.PosSemidef) (u : U) : 0 ≤ labelAbs f ρ u :=
  Finset.sum_nonneg fun z _ ↦
    mul_nonneg (Complex.nonneg_iff.1 (hρ.diag_nonneg (i := z))).1 (abs_nonneg _)

/-- The entropy of an integer label with a free parameter `t u > 0` for every component. -/
theorem labelEntropy_le_sum (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hR : ∀ u ∉ R, ∀ q ∈ labelSupport f ρ, ∀ q' ∈ labelSupport f ρ, q u = q' u) {t : U → ℝ}
    (ht : ∀ u, 0 < t u) :
    labelEntropy f ρ ≤ ∑ u ∈ R, (t u * labelAbs f ρ u + Real.log (1 + 2 / t u)) := by
  have h1 := labelEntropy_le hρ htr (f := f) fun q ↦ ∑ u ∈ R, t u * |(q u : ℝ)|
  have h2 : ∑ z, (ρ z z).re * ∑ u ∈ R, t u * |(f z.1 u : ℝ)| =
      ∑ u ∈ R, t u * labelAbs f ρ u := by
    simp only [labelAbs, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
  have h3 : ∑ q ∈ labelSupport f ρ, Real.exp (-∑ u ∈ R, t u * |(q u : ℝ)|) ≤
      ∏ u ∈ R, (1 + 2 / t u) := by
    simp only [← Finset.sum_neg_distrib, Real.exp_sum]
    exact (sum_prod_le_of_eqOn hR (w := fun u n ↦ Real.exp (-(t u * |(n : ℝ)|)))
      fun _ _ ↦ (Real.exp_pos _).le).trans (Finset.prod_le_prod₀
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
        fun u _ ↦ sum_exp_neg_abs_le (ht u) _)
  have h4 := labelSupport_nonempty (f := f) htr
  have h5 (u : U) : 0 < 1 + 2 / t u := by
    have := div_pos two_pos (ht u)
    linarith
  rw [h2] at h1
  rw [Finset.sum_add_distrib, ← Real.log_prod fun u _ ↦ (h5 u).ne']
  exact h1.trans (by gcongr)

/-- **The entropy of an integer label** is at most `∑_u (1 + log (3 + 2 ⟨|d_u|⟩))`, summed over the
components that vary: it grows with the logarithm of the mean absolute value only. -/
theorem labelEntropy_le_sum_log (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hR : ∀ u ∉ R, ∀ q ∈ labelSupport f ρ, ∀ q' ∈ labelSupport f ρ, q u = q' u) :
    labelEntropy f ρ ≤ ∑ u ∈ R, (1 + Real.log (3 + 2 * labelAbs f ρ u)) := by
  have h0 (u : U) : 0 < 1 + labelAbs f ρ u := by
    linarith [labelAbs_nonneg (f := f) hρ u]
  refine (labelEntropy_le_sum hρ htr hR (t := fun u ↦ (1 + labelAbs f ρ u)⁻¹)
    fun u ↦ inv_pos.2 (h0 u)).trans (Finset.sum_le_sum fun u _ ↦ add_le_add ?_ (le_of_eq ?_))
  · rw [inv_mul_le_iff₀ (h0 u)]
    linarith
  · rw [div_inv_eq_mul, show 1 + 2 * (1 + labelAbs f ρ u) = 3 + 2 * labelAbs f ρ u by ring]

end Integer

end Thermal

end LGT
