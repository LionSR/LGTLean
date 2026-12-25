/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GaussianForm
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Poisson summation for Gaussian sums over `ℤ^g`

Let `A` be a complex symmetric matrix of size `g` whose real part is positive definite
(`ManyBody.GaussianSum.IsGaussian`) and `z` a complex vector. Then
`Σ_n exp(-π n·An + 2πi n·z) = c Σ_m exp(-π (z + m)·A⁻¹(z + m))`, both sums over `ℤ^g`, where `c` is
a square root of `1 / det A` that does not depend on `z`
(`ManyBody.GaussianSum.IsGaussian.exists_tsum_eq`). For a real positive definite form
`c = 1 / √(det A)` (`ManyBody.GaussianSum.tsum_eq_of_posDef`). With `A = -iΩ` this is the modular
relation of the Riemann theta function (`ManyBody.GaussianSum.IsGaussian.exists_tsum_wave_eq`).

The proof is an induction on `g`. The sum over the first variable is replaced by its dual sum with
the formula for one variable of Mathlib (`Complex.tsum_exp_neg_quadratic`), the two sums are
exchanged, and the remaining sum has the Schur complement of the first variable in place of `A`. The
sums also converge absolutely with any exponential factor `e^{C Σ_i |n_i|}`
(`ManyBody.GaussianSum.IsGaussian.summable_wave_mul_exp`).

This file mentions no gauge theory and belongs in QICLean.
-/

open Complex Matrix
open scoped Real

noncomputable section

namespace ManyBody

namespace GaussianSum

variable {ι : Type*} [Fintype ι]

/-- An integer vector as a complex vector. -/
def intVec (n : ι → ℤ) : ι → ℂ := fun i ↦ n i

/-- The size `Σ_i |n_i|` of an integer vector. -/
def size (n : ι → ℤ) : ℝ := ∑ i, |(n i : ℝ)|

omit [Fintype ι] in
theorem intVec_add (m n : ι → ℤ) : intVec (m + n) = intVec m + intVec n := by
  ext i; simp [intVec]

theorem size_nonneg (n : ι → ℤ) : 0 ≤ size n := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem norm_dotProduct_le (n : ι → ℤ) (z : ι → ℂ) :
    ‖intVec n ⬝ᵥ z‖ ≤ (∑ i, ‖z i‖) * size n := by
  rw [size, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_mul, intVec, Complex.norm_intCast, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun i ↦ ‖z i‖) (fun _ _ ↦ norm_nonneg _) hi) (abs_nonneg _)

/-! ### Summability -/

theorem summable_prod_fin : ∀ (k : ℕ) (f : Fin k → ℤ → ℝ), (∀ i n, 0 ≤ f i n) →
    (∀ i, Summable (f i)) → Summable fun n : Fin k → ℤ ↦ ∏ i, f i (n i)
  | 0, _, _, _ => (hasSum_fintype _).summable
  | k + 1, f, h0, hs => by
    refine ((Fin.consEquiv fun _ : Fin (k + 1) ↦ ℤ).summable_iff).mp ?_
    refine ((hs 0).mul_of_nonneg (summable_prod_fin k (fun i ↦ f i.succ) (fun i ↦ h0 _)
      fun i ↦ hs _) (fun _ ↦ h0 _ _) fun _ ↦ Finset.prod_nonneg fun _ _ ↦ h0 _ _).congr
        fun p ↦ ?_
    rw [Function.comp_apply, Fin.prod_univ_succ]
    rfl

theorem summable_prod (f : ι → ℤ → ℝ) (h0 : ∀ i n, 0 ≤ f i n) (hs : ∀ i, Summable (f i)) :
    Summable fun n : ι → ℤ ↦ ∏ i, f i (n i) := by
  let e := (Fintype.equivFin ι).symm
  refine ((e.arrowCongr (Equiv.refl ℤ)).summable_iff).mp ?_
  refine (summable_prod_fin _ (fun i ↦ f (e i)) (fun i ↦ h0 _) fun i ↦ hs _).congr fun n ↦ ?_
  exact Fintype.prod_equiv e _ _ fun i ↦ by simp

/-- A continuous function that is homogeneous of degree two and positive away from the origin is at
least a positive multiple of `Σ_i x_i²`. -/
theorem exists_pos_mul_le {q : (ι → ℝ) → ℝ} (hc : Continuous q)
    (hh : ∀ (t : ℝ) x, q (t • x) = t ^ 2 * q x) (hq : ∀ x, x ≠ 0 → 0 < q x) :
    ∃ c, 0 < c ∧ ∀ x, c * ∑ i, x i ^ 2 ≤ q x := by
  have hs : IsCompact {x : ι → ℝ | ∑ i, x i ^ 2 = 1} := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_eq (by fun_prop) continuous_const) (isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩)
    intro x hx
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ abs_le_one_iff_mul_self_le_one.mpr ?_
    rw [← pow_two, ← (show ∑ i, x i ^ 2 = 1 from hx)]
    exact Finset.single_le_sum (f := fun i ↦ x i ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  obtain ⟨c, hc0, hc1⟩ : ∃ c, 0 < c ∧ ∀ x : ι → ℝ, ∑ i, x i ^ 2 = 1 → c ≤ q x := by
    rcases {x : ι → ℝ | ∑ i, x i ^ 2 = 1}.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx ↦ (h.subset hx).elim⟩
    · obtain ⟨y, hy, hy1⟩ := hs.exists_isMinOn h hc.continuousOn
      refine ⟨q y, hq y ?_, fun x hx ↦ hy1 hx⟩
      rintro rfl
      simp at hy
  refine ⟨c, hc0, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (by simpa using hh 0 0 : q 0 = 0).ge
  · have hr : 0 < ∑ i, x i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    have h1 := hc1 ((√(∑ i, x i ^ 2))⁻¹ • x) (by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hr.le]
      rw [← Finset.mul_sum, inv_mul_cancel₀ hr.ne'])
    rw [hh, inv_pow, Real.sq_sqrt hr.le, inv_mul_eq_div, le_div_iff₀ hr] at h1
    exact h1

/-- **Gaussian sums converge**, also with any linear growth in the exponent. -/
theorem summable_exp {q : (ι → ℝ) → ℝ} (hc : Continuous q)
    (hh : ∀ (t : ℝ) x, q (t • x) = t ^ 2 * q x) (hq : ∀ x, x ≠ 0 → 0 < q x) (C : ℝ) :
    Summable fun n : ι → ℤ ↦ Real.exp (-π * q (fun i ↦ n i) + C * size n) := by
  obtain ⟨c, hc0, hc1⟩ := exists_pos_mul_le hc hh hq
  have h1 := summable_pow_mul_jacobiTheta₂_term_bound (C / (2 * π)) hc0 0
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_)
    (summable_prod (fun _ : ι ↦ _) (fun _ n ↦ by positivity) fun _ ↦ h1)
  simp only [pow_zero, one_mul]
  rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, show ∑ i, ((|n i| : ℤ) : ℝ) = size n by simp [size]]
  have h2 := mul_le_mul_of_nonneg_left (hc1 fun i ↦ n i) Real.pi_pos.le
  have h3 : π * (2 * (C / (2 * π)) * size n) = C * size n := by field_simp
  nlinarith

/-! ### The two sums -/

/-- The terms `exp(-π n·An + 2πi n·z)` of the sum over the flux. -/
def wave (A : Matrix ι ι ℂ) (z : ι → ℂ) (n : ι → ℤ) : ℂ :=
  cexp (-π * (intVec n ⬝ᵥ A *ᵥ intVec n) + 2 * π * I * (intVec n ⬝ᵥ z))

/-- The terms `exp(-π (z + m)·A⁻¹(z + m))` of the dual sum. -/
def dual [DecidableEq ι] (A : Matrix ι ι ℂ) (z : ι → ℂ) (m : ι → ℤ) : ℂ :=
  cexp (-π * ((z + intVec m) ⬝ᵥ A⁻¹ *ᵥ (z + intVec m)))

theorem summable_of_norm_le {q : (ι → ℝ) → ℝ} (hc : Continuous q)
    (hh : ∀ (t : ℝ) x, q (t • x) = t ^ 2 * q x) (hq : ∀ x, x ≠ 0 → 0 < q x) (K C : ℝ)
    {f : (ι → ℤ) → ℂ}
    (hf : ∀ n, ‖f n‖ ≤ Real.exp (K + -π * q (fun i ↦ n i) + C * size n)) : Summable f :=
  ((summable_exp hc hh hq C).mul_left (Real.exp K)).of_norm_bounded fun n ↦ by
    rw [← Real.exp_add, ← add_assoc]; exact hf n

theorem norm_wave_mul_exp_le (A : Matrix ι ι ℂ) (z : ι → ℂ) (C : ℝ) (n : ι → ℤ) :
    ‖wave A z n‖ * Real.exp (C * size n) ≤ Real.exp (0 +
      -π * ((fun i ↦ ((n i : ℝ) : ℂ)) ⬝ᵥ A *ᵥ fun i ↦ ((n i : ℝ) : ℂ)).re +
        (2 * π * (∑ i, ‖z i‖) + C) * size n) := by
  have h1 : (fun i ↦ ((n i : ℝ) : ℂ)) = intVec n := by ext i; simp [intVec]
  have h2 : (2 * π * I * (intVec n ⬝ᵥ z)).re ≤ 2 * π * ((∑ i, ‖z i‖) * size n) := by
    refine (re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_I, Complex.norm_ofNat, norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_dotProduct_le n z) (by positivity)
  rw [h1, wave, norm_exp, ← Real.exp_add, Real.exp_le_exp, add_re, ← ofReal_neg, re_ofReal_mul]
  linarith

/-- The sum over the flux converges, also with any linear growth. -/
theorem IsGaussian.summable_wave_mul_exp {A : Matrix ι ι ℂ} (hA : IsGaussian A) (z : ι → ℂ)
    (C : ℝ) : Summable fun n ↦ ‖wave A z n‖ * Real.exp (C * size n) := by
  have hc : Continuous fun x : ι → ℝ ↦
      ((fun i ↦ (x i : ℂ)) ⬝ᵥ A *ᵥ fun i ↦ (x i : ℂ)).re := by
    simp only [dotProduct, mulVec]
    fun_prop
  have hh : ∀ (t : ℝ) (x : ι → ℝ),
      ((fun i ↦ ((t • x) i : ℂ)) ⬝ᵥ A *ᵥ fun i ↦ ((t • x) i : ℂ)).re =
        t ^ 2 * ((fun i ↦ (x i : ℂ)) ⬝ᵥ A *ᵥ fun i ↦ (x i : ℂ)).re := fun t x ↦ by
    have h : (fun i ↦ ((t • x) i : ℂ)) = (t : ℂ) • fun i ↦ (x i : ℂ) := by ext i; simp
    rw [h, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul, ← ofReal_mul,
      re_ofReal_mul, pow_two]
  have h := summable_of_norm_le hc hh hA.pos 0 (2 * π * (∑ i, ‖z i‖) + C)
    (f := fun n ↦ ((‖wave A z n‖ * Real.exp (C * size n) : ℝ) : ℂ)) fun n ↦ by
      rw [norm_real, Real.norm_of_nonneg (by positivity)]
      exact norm_wave_mul_exp_le A z C n
  exact Complex.summable_ofReal.mp h

theorem dual_eq [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : IsGaussian A) (z : ι → ℂ)
    (m : ι → ℤ) :
    dual A z m = cexp (-π * (z ⬝ᵥ A⁻¹ *ᵥ z)) * wave A⁻¹ (I • A⁻¹ *ᵥ z) m := by
  rw [dual, wave, ← Complex.exp_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_mulVec_comm hA.inv.symm z (intVec m), dotProduct_smul, smul_eq_mul]
  congr 1
  linear_combination (-2 * π * (intVec m ⬝ᵥ A⁻¹ *ᵥ z)) * I_sq

theorem IsGaussian.summable_dual_mul_exp [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : IsGaussian A)
    (z : ι → ℂ) (C : ℝ) : Summable fun m ↦ ‖dual A z m‖ * Real.exp (C * size m) := by
  simp only [dual_eq hA, norm_mul, mul_assoc]
  exact (hA.inv.summable_wave_mul_exp _ C).mul_left _

theorem IsGaussian.summable_wave {A : Matrix ι ι ℂ} (hA : IsGaussian A) (z : ι → ℂ) :
    Summable (wave A z) :=
  Summable.of_norm (by simpa using hA.summable_wave_mul_exp z 0)

theorem IsGaussian.summable_dual [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : IsGaussian A)
    (z : ι → ℂ) : Summable (dual A z) :=
  Summable.of_norm (by simpa using hA.summable_dual_mul_exp z 0)

/-! ### The functional equation -/

section Induction

variable {A : Matrix (Option ι) (Option ι) ℂ}

/-- The terms after the sum over the first variable has been replaced by the dual sum. -/
def mixed (A : Matrix (Option ι) (Option ι) ℂ) (z : Option ι → ℂ) (p : ℤ × (ι → ℤ)) : ℂ :=
  cexp (-π * ((A none none)⁻¹ * (z none + p.1 + I * (column A ⬝ᵥ intVec p.2)) ^ 2 +
    intVec p.2 ⬝ᵥ A.submatrix some some *ᵥ intVec p.2) + 2 * π * I * (intVec p.2 ⬝ᵥ (z ∘ some)))

omit [Fintype ι] in
theorem intVec_symm_comp (p : ℤ × (ι → ℤ)) :
    intVec ((Equiv.piOptionEquivProd (β := fun _ : Option ι ↦ ℤ)).symm p) ∘ some = intVec p.2 :=
  rfl

theorem tsum_wave_none (hA : IsGaussian A) (z : Option ι → ℂ) (n : ι → ℤ) :
    ∑' k : ℤ, wave A z ((Equiv.piOptionEquivProd (β := fun _ : Option ι ↦ ℤ)).symm (k, n)) =
      1 / A none none ^ (1 / 2 : ℂ) * ∑' l : ℤ, mixed A z (l, n) := by
  set a := A none none
  set β := column A ⬝ᵥ intVec n
  set c := cexp (-π * (intVec n ⬝ᵥ A.submatrix some some *ᵥ intVec n) +
    2 * π * I * (intVec n ⬝ᵥ (z ∘ some)))
  have h1 : ∀ k : ℤ, wave A z ((Equiv.piOptionEquivProd (β := fun _ : Option ι ↦ ℤ)).symm (k, n)) =
      c * cexp (-π * a * k ^ 2 + 2 * π * (I * z none - β) * k) := fun k ↦ by
    have h2 : intVec ((Equiv.piOptionEquivProd (β := fun _ : Option ι ↦ ℤ)).symm (k, n)) ⬝ᵥ z =
        k * z none + intVec n ⬝ᵥ (z ∘ some) := by
      rw [dotProduct, Fintype.sum_option]; rfl
    rw [wave, dotProduct_mulVec_option hA.symm, intVec_symm_comp, h2, ← Complex.exp_add]
    congr 1
    change -π * (a * (k : ℂ) ^ 2 + 2 * k * β + _) + _ = _
    ring
  have h3 : ∀ l : ℤ, mixed A z (-l, n) = c * cexp (-π / a * (l + I * (I * z none - β)) ^ 2) :=
    fun l ↦ by
      rw [mixed, ← Complex.exp_add]
      congr 1
      have h4 : (l : ℂ) + I * (I * z none - β) = -(z none + ((-l : ℤ) : ℂ) + I * β) := by
        push_cast
        linear_combination z none * I_mul_I
      rw [h4]
      ring
  rw [← (Equiv.neg ℤ).tsum_eq fun l ↦ mixed A z (l, n)]
  simp only [Equiv.neg_apply, h1, h3, tsum_mul_left]
  rw [Complex.tsum_exp_neg_quadratic hA.re_none_pos]
  ring

theorem summable_mixed (hA : IsGaussian A) (z : Option ι → ℂ) : Summable (mixed A z) := by
  set a := A none none with ha
  let q : (Option ι → ℝ) → ℝ := fun x ↦
    (a⁻¹ * (x none + I * (column A ⬝ᵥ fun i ↦ (x (some i) : ℂ))) ^ 2 +
      (fun i ↦ (x (some i) : ℂ)) ⬝ᵥ A.submatrix some some *ᵥ fun i ↦ (x (some i) : ℂ)).re
  have hc : Continuous q := by
    simp only [q, dotProduct, mulVec]
    fun_prop
  have hh : ∀ (t : ℝ) x, q (t • x) = t ^ 2 * q x := fun t x ↦ by
    have h : (fun i : ι ↦ ((t • x) (some i) : ℂ)) = (t : ℂ) • fun i ↦ (x (some i) : ℂ) := by
      ext i; simp
    simp only [q]
    rw [h, mulVec_smul, dotProduct_smul, dotProduct_smul, smul_dotProduct, ← re_ofReal_mul]
    congr 1
    simp only [smul_eq_mul, Pi.smul_apply]
    push_cast
    ring
  have hq : ∀ x, x ≠ 0 → 0 < q x := fun x hx ↦ hA.re_mixed_pos _ _ <| by
    by_contra! h
    refine hx (funext fun o ↦ ?_)
    cases o with
    | none => exact h.1
    | some i => exact congrFun h.2 i
  let v : Option ι → ℂ := fun o ↦ o.elim (-2 * π * a⁻¹ * z none)
    fun i ↦ -2 * π * a⁻¹ * z none * I * column A i + 2 * π * I * z (some i)
  rw [← (Equiv.piOptionEquivProd (β := fun _ : Option ι ↦ ℤ)).summable_iff]
  refine summable_of_norm_le hc hh hq (-π * (a⁻¹ * z none ^ 2)).re (∑ o, ‖v o‖) fun n ↦ ?_
  have h1 : mixed A z (Equiv.piOptionEquivProd n) = cexp (-π * (a⁻¹ * z none ^ 2) +
      -π * (a⁻¹ * (((n none : ℝ) : ℂ) + I * (column A ⬝ᵥ fun i ↦ ((n (some i) : ℝ) : ℂ))) ^ 2 +
        (fun i ↦ ((n (some i) : ℝ) : ℂ)) ⬝ᵥ A.submatrix some some *ᵥ
          fun i ↦ ((n (some i) : ℝ) : ℂ)) + intVec n ⬝ᵥ v) := by
    have h2 : intVec n ⬝ᵥ v = n none * (-2 * π * a⁻¹ * z none) +
        (-2 * π * a⁻¹ * z none * I * (column A ⬝ᵥ fun i ↦ (n (some i) : ℂ)) +
          2 * π * I * ((fun i ↦ (n (some i) : ℂ)) ⬝ᵥ (z ∘ some))) := by
      rw [dotProduct, Fintype.sum_option, dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [v, intVec, Option.elim_some, Function.comp_apply]
      ring
    rw [mixed, h2]
    congr 1
    simp only [ofReal_intCast]
    change -π * (a⁻¹ * (z none + n none + I * (column A ⬝ᵥ fun i ↦ (n (some i) : ℂ))) ^ 2 +
      (fun i ↦ (n (some i) : ℂ)) ⬝ᵥ A.submatrix some some *ᵥ fun i ↦ (n (some i) : ℂ)) +
        2 * π * I * ((fun i ↦ (n (some i) : ℂ)) ⬝ᵥ (z ∘ some)) = _
    ring
  rw [Function.comp_apply, h1, norm_exp, Real.exp_le_exp, add_re, add_re]
  refine add_le_add (add_le_add le_rfl (le_of_eq ?_))
    ((re_le_norm _).trans (norm_dotProduct_le n v))
  rw [← ofReal_neg, re_ofReal_mul]

theorem tsum_mixed [DecidableEq ι] (hA : IsGaussian A) (z : Option ι → ℂ) {c : ℂ}
    (hc : ∀ w, ∑' n, wave (schur A) w n = c * ∑' m, dual (schur A) w m) (l : ℤ) :
    ∑' n, mixed A z (l, n) =
      c * ∑' m, dual A z ((Equiv.piOptionEquivProd (β := fun _ : Option ι ↦ ℤ)).symm (l, m)) := by
  set a := A none none with ha
  have h0 : a ≠ 0 := fun h ↦ by simpa [← ha, h] using hA.re_none_pos
  set e := cexp (-π * (a⁻¹ * (z none + l) ^ 2))
  set w := z ∘ some - (a⁻¹ * (z none + l)) • column A with hw
  have h1 : ∀ n, mixed A z (l, n) = e * wave (schur A) w n := fun n ↦ by
    rw [mixed, wave, ← Complex.exp_add, dotProduct_schur, hw, dotProduct_sub, dotProduct_smul,
      dotProduct_comm (intVec n) (column A), smul_eq_mul]
    congr 1
    linear_combination (-π * a⁻¹ * (column A ⬝ᵥ intVec n) ^ 2) * I_sq
  have h2 : ∀ m, dual A z ((Equiv.piOptionEquivProd (β := fun _ : Option ι ↦ ℤ)).symm (l, m)) =
      e * dual (schur A) w m := fun m ↦ by
    rw [dual, dual, ← Complex.exp_add, dotProduct_inv_option hA.symm hA.isUnit_det h0
      hA.schur.isUnit_det]
    have h3 : (z + intVec ((Equiv.piOptionEquivProd (β := fun _ : Option ι ↦ ℤ)).symm (l, m))) ∘
        some - (a⁻¹ * (z + intVec ((Equiv.piOptionEquivProd (β := fun _ : Option ι ↦ ℤ)).symm
          (l, m))) none) • column A = w + intVec m := by
      ext i
      simp [hw, intVec]
      ring
    rw [h3]
    change cexp (-π * (a⁻¹ * (z none + l) ^ 2 + _)) = _
    congr 1
    ring
  simp only [h1, h2, tsum_mul_left, hc]
  ring

/-- The step of the induction. -/
theorem exists_tsum_option [DecidableEq ι] (hA : IsGaussian A)
    (h : ∃ c : ℂ, c ^ 2 * (schur A).det = 1 ∧
      ∀ w, ∑' n, wave (schur A) w n = c * ∑' m, dual (schur A) w m) :
    ∃ c : ℂ, c ^ 2 * A.det = 1 ∧ ∀ z, ∑' n, wave A z n = c * ∑' m, dual A z m := by
  obtain ⟨c, hc, h⟩ := h
  have h0 : A none none ≠ 0 := fun h ↦ by simpa [h] using hA.re_none_pos
  let e := (Equiv.piOptionEquivProd (β := fun _ : Option ι ↦ ℤ)).symm
  refine ⟨1 / A none none ^ (1 / 2 : ℂ) * c, ?_, fun z ↦ ?_⟩
  · have h1 : (A none none ^ (1 / 2 : ℂ)) ^ 2 = A none none := by
      simp
    rw [det_option hA.symm h0, mul_pow, div_pow, h1]
    field_simp
    linear_combination hc
  · have hw : Summable fun p : ℤ × (ι → ℤ) ↦ wave A z (e p) :=
      e.summable_iff.mpr (hA.summable_wave z)
    have hd : Summable fun p : ℤ × (ι → ℤ) ↦ dual A z (e p) :=
      e.summable_iff.mpr (hA.summable_dual z)
    calc ∑' n, wave A z n = ∑' p, wave A z (e p) := (e.tsum_eq _).symm
      _ = ∑' n, ∑' k, wave A z (e (k, n)) := by
        rw [hw.tsum_prod, Summable.tsum_comm (f := fun k n ↦ wave A z (e (k, n))) hw]
      _ = 1 / A none none ^ (1 / 2 : ℂ) * ∑' l, ∑' n, mixed A z (l, n) := by
        rw [tsum_congr fun n ↦ tsum_wave_none hA z n, tsum_mul_left,
          Summable.tsum_comm (f := fun l n ↦ mixed A z (l, n)) (summable_mixed hA z)]
      _ = 1 / A none none ^ (1 / 2 : ℂ) * c * ∑' m, dual A z m := by
        rw [tsum_congr fun l ↦ tsum_mixed hA z h l, tsum_mul_left, ← hd.tsum_prod, e.tsum_eq,
          mul_assoc]

end Induction

theorem exists_tsum_of_submatrix [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) {B : Matrix ι ι ℂ} (h : ∃ c : ℂ, c ^ 2 * (B.submatrix e e).det = 1 ∧
      ∀ z, ∑' n, wave (B.submatrix e e) z n = c * ∑' m, dual (B.submatrix e e) z m) :
    ∃ c : ℂ, c ^ 2 * B.det = 1 ∧ ∀ z, ∑' n, wave B z n = c * ∑' m, dual B z m := by
  obtain ⟨c, hc, h⟩ := h
  rw [det_submatrix_equiv_self] at hc
  refine ⟨c, hc, fun z ↦ ?_⟩
  let E : (ι → ℤ) ≃ (κ → ℤ) := (Equiv.arrowCongr e (Equiv.refl ℤ)).symm
  have hE : ∀ n, intVec (E n) = intVec n ∘ e := fun n ↦ rfl
  have h1 : ∀ n, wave B z n = wave (B.submatrix e e) (z ∘ e) (E n) := fun n ↦ by
    rw [wave, wave, hE, dotProduct_submatrix_mulVec, comp_equiv_dotProduct_comp_equiv]
  have h2 : ∀ m, dual B z m = dual (B.submatrix e e) (z ∘ e) (E m) := fun m ↦ by
    rw [dual, dual, hE, inv_submatrix_equiv, ← dotProduct_submatrix_mulVec e]
    rfl
  rw [tsum_congr h1, tsum_congr h2, E.tsum_eq (wave _ _), E.tsum_eq (dual _ _), h]

/-- **Poisson summation for a Gaussian on `ℤ^g`** with a complex symmetric matrix `A` whose real
part is positive definite, and a complex shift `z`:
`Σ_n exp(-π n·An + 2πi n·z) = c Σ_m exp(-π (z + m)·A⁻¹(z + m))`, where the constant `c` is a square
root of `1 / det A` and does not depend on `z`. -/
theorem IsGaussian.exists_tsum_eq [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : IsGaussian A) :
    ∃ c : ℂ, c ^ 2 * A.det = 1 ∧ ∀ z, ∑' n, wave A z n = c * ∑' m, dual A z m := by
  have hfin : ∀ (k : ℕ) {B : Matrix (Fin k) (Fin k) ℂ}, IsGaussian B →
      ∃ c : ℂ, c ^ 2 * B.det = 1 ∧ ∀ z, ∑' n, wave B z n = c * ∑' m, dual B z m := by
    intro k
    induction k with
    | zero =>
      refine fun _ ↦ ⟨1, by simp, fun z ↦ ?_⟩
      simp [wave, dual]
    | succ k ih =>
      intro B hB
      exact exists_tsum_of_submatrix (finSuccEquiv k).symm
        (exists_tsum_option (hB.submatrix _) (ih (hB.submatrix _).schur))
  exact exists_tsum_of_submatrix (Fintype.equivFin ι).symm (hfin _ (hA.submatrix _))

/-- **The modular relation of the Riemann theta function**, with `A = -iΩ`: the dual sum is the same
kind of sum for `A⁻¹`, with the factor `exp(-π z·A⁻¹z)`. -/
theorem IsGaussian.exists_tsum_wave_eq [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : IsGaussian A) :
    ∃ c : ℂ, c ^ 2 * A.det = 1 ∧ ∀ z, ∑' n, wave A z n =
      c * cexp (-π * (z ⬝ᵥ A⁻¹ *ᵥ z)) * ∑' m, wave A⁻¹ (I • A⁻¹ *ᵥ z) m := by
  obtain ⟨c, hc, h⟩ := hA.exists_tsum_eq
  refine ⟨c, hc, fun z ↦ ?_⟩
  rw [h, tsum_congr (dual_eq hA z), tsum_mul_left, mul_assoc]

/-- The sum without a shift is positive for a real form. -/
theorem exists_tsum_wave_zero {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ s : ℝ, 0 < s ∧ ∑' n, wave (A.map ((↑) : ℝ → ℂ)) 0 n = s := by
  have h1 : ∀ n, wave (A.map ((↑) : ℝ → ℂ)) 0 n =
      ((Real.exp (-π * ((fun i ↦ (n i : ℝ)) ⬝ᵥ A *ᵥ fun i ↦ (n i : ℝ))) : ℝ) : ℂ) := fun n ↦ by
    simp [wave, dotProduct, mulVec, intVec]
  have h2 := (IsGaussian.of_posDef hA).summable_wave 0
  rw [summable_congr h1, Complex.summable_ofReal] at h2
  exact ⟨_, h2.tsum_pos (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _), by
    rw [tsum_congr h1, ofReal_tsum]⟩

/-- **Poisson summation for a real positive definite form**: the constant is `1 / √(det A)`. -/
theorem tsum_eq_of_posDef [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) (z : ι → ℂ) :
    ∑' n, wave (A.map ((↑) : ℝ → ℂ)) z n =
      ((√A.det)⁻¹ : ℝ) * ∑' m, dual (A.map ((↑) : ℝ → ℂ)) z m := by
  obtain ⟨c, hc, h⟩ := (IsGaussian.of_posDef hA).exists_tsum_eq
  have hu : A * A⁻¹ = 1 := mul_nonsing_inv _ hA.det_pos.ne'.isUnit
  have h1 : (A.map ((↑) : ℝ → ℂ))⁻¹ = A⁻¹.map ((↑) : ℝ → ℂ) := inv_eq_right_inv <| by
    have h2 := congrArg (fun B : Matrix ι ι ℝ ↦ B.map ofRealHom) hu
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h2
    exact h2
  have hdet : (A.map ((↑) : ℝ → ℂ)).det = (A.det : ℂ) := (ofRealHom.map_det A).symm
  obtain ⟨s, hs, hs1⟩ := exists_tsum_wave_zero hA
  obtain ⟨s', hs', hs1'⟩ := exists_tsum_wave_zero hA.inv
  have h3 := h 0
  rw [tsum_congr (dual_eq (IsGaussian.of_posDef hA) 0), tsum_mul_left, h1, mulVec_zero, smul_zero,
    hs1, hs1', dotProduct_zero, mul_zero, Complex.exp_zero, one_mul] at h3
  have h4 : c = ((s / s' : ℝ) : ℂ) := by
    rw [ofReal_div, h3, mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hs'.ne')]
  have h5 : (s / s') ^ 2 * A.det = 1 := by
    rw [hdet, h4] at hc
    exact_mod_cast hc
  have h6 : s / s' = (√A.det)⁻¹ := by
    rw [← Real.sqrt_inv, eq_comm, Real.sqrt_eq_iff_mul_self_eq (inv_nonneg.mpr hA.det_pos.le)
      (div_pos hs hs').le, ← pow_two]
    exact (eq_inv_of_mul_eq_one_left h5).symm
  rw [h z, h4, h6]

end GaussianSum

end ManyBody

end
