/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Sums of quadratic phases without resonances

For a unitary element `θ` of a C*-algebra the sum `Σ_{i<k} θ^i` may have norm `k`, and so may
`Σ_{i<k} ζ^i θ^i` for every phase `ζ`: the phase `ζ` moves the resonance from `θ = 1` to `θ = ζ⁻¹`.
With phases that are quadratic in `i` there is no resonance. For real `β ≠ 0` with
`4 |β| n ≤ 1` and `k ≤ n`
```
‖Σ_{i<k} e^{2πi β i²} θ^i‖² ≤ n + (1 + ln n) / (2 |β|)
```
for **every** unitary `θ` (`ManyBody.norm_sq_sum_quadraticPhase_le`). If `|β|` is of the order
`1 / n`, the sum of `n` terms is of the order `√(n ln n)`.

*Proof.* In `S* S` the terms with the difference `h` of the indices add up to `θ^h` times a
geometric sum with the ratio `e^{4πi β h}`, whatever `θ` is. This is the differencing argument for
exponential sums, for elements of a C*-algebra in place of numbers of absolute value one.

This file mentions no gauge theory and belongs in QICLean.

## Main results

* `ManyBody.norm_sq_sum_smul_pow_le` — the differencing argument for any phases.
* `ManyBody.norm_sq_sum_quadraticPhase_le`.
-/

open Finset

namespace ManyBody

section Differencing

variable {A : Type*} [CStarAlgebra A]

/-- Sums over pairs `j < i` ordered by the difference. -/
theorem sum_range_lt_eq_sum_diff {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (k : ℕ) :
    ∑ i ∈ range k, ∑ j ∈ range i, f i j =
      ∑ h ∈ Ico 1 k, ∑ j ∈ range (k - h), f (j + h) j := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x ↦ ⟨x.1 - x.2, x.2⟩) (fun x ↦ ⟨x.2 + x.1, x.2⟩) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨i, j⟩ h
    simp only [mem_sigma, mem_range, mem_Ico] at h ⊢
  · omega
  · omega
  · simp only [Sigma.mk.injEq, heq_eq_eq, and_true]; omega
  · simp only [Sigma.mk.injEq, heq_eq_eq, and_true]; omega
  · rw [Nat.add_sub_cancel' (by omega)]

/-- **Differencing.** For a unitary element `θ` and numbers `a_i` of absolute value one,
`‖Σ_{i<k} a_i θ^i‖² ≤ k + 2 Σ_{0<h<k} |Σ_{j<k-h} a_{j+h} \bar a_j|`. -/
theorem norm_sq_sum_smul_pow_le {θ : A} (hθ : θ ∈ unitary A) {a : ℕ → ℂ} (ha : ∀ i, ‖a i‖ = 1)
    (k : ℕ) :
    ‖∑ i ∈ range k, a i • θ ^ i‖ ^ 2 ≤
      k + 2 * ∑ h ∈ Ico 1 k, ‖∑ j ∈ range (k - h), a (j + h) * star (a j)‖ := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim (∑ i ∈ range k, a i • θ ^ i) 0, norm_zero,
      zero_pow two_ne_zero]
    positivity
  have hpow : ∀ i j, star (θ ^ j) * θ ^ (j + i) = θ ^ i := fun i j ↦ by
    rw [pow_add, ← mul_assoc, (Unitary.mem_iff.mp (pow_mem hθ j)).1, one_mul]
  have hn : ∀ i, ‖θ ^ i‖ ≤ 1 := fun i ↦ CStarRing.norm_of_mem_unitary (pow_mem hθ i) |>.le
  have key : ∀ k, star (∑ i ∈ range k, a i • θ ^ i) * ∑ i ∈ range k, a i • θ ^ i =
      (k : ℂ) • 1 + (∑ i ∈ range k, ∑ j ∈ range i, (a i * star (a j)) • θ ^ (i - j) +
        star (∑ i ∈ range k, ∑ j ∈ range i, (a i * star (a j)) • θ ^ (i - j))) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : star (a k • θ ^ k) * (a k • θ ^ k) = 1 := by
        rw [star_smul, smul_mul_smul_comm, (Unitary.mem_iff.mp (pow_mem hθ k)).1,
          Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ha]
        simp
      have h2 : star (∑ i ∈ range k, a i • θ ^ i) * (a k • θ ^ k) =
          ∑ j ∈ range k, (a k * star (a j)) • θ ^ (k - j) := by
        rw [star_sum, sum_mul]
        refine sum_congr rfl fun j hj ↦ ?_
        rw [star_smul, smul_mul_smul_comm, mul_comm]
        congr 1
        have := hpow (k - j) j
        rwa [Nat.add_sub_cancel' (mem_range.mp hj).le] at this
      have h3 : star (a k • θ ^ k) * ∑ i ∈ range k, a i • θ ^ i =
          star (∑ j ∈ range k, (a k * star (a j)) • θ ^ (k - j)) := by
        rw [← h2, star_mul, star_star]
      rw [sum_range_succ, star_add, add_mul, mul_add, mul_add, ih, h1, h2, h3,
        sum_range_succ (fun i ↦ ∑ j ∈ range i, (a i * star (a j)) • θ ^ (i - j)), star_add]
      push_cast
      rw [add_smul, one_smul]
      abel
  have h1 : ‖∑ i ∈ range k, ∑ j ∈ range i, (a i * star (a j)) • θ ^ (i - j)‖ ≤
      ∑ h ∈ Ico 1 k, ‖∑ j ∈ range (k - h), a (j + h) * star (a j)‖ := by
    rw [sum_range_lt_eq_sum_diff fun i j ↦ (a i * star (a j)) • θ ^ (i - j)]
    refine (norm_sum_le _ _).trans (sum_le_sum fun h _ ↦ ?_)
    simp only [Nat.add_sub_cancel_left, ← sum_smul]
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hn h)
  rw [pow_two, ← CStarRing.norm_star_mul_self, key]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans ?_))
  · rw [norm_smul, CStarRing.norm_one, mul_one, Complex.norm_natCast]
  · rw [norm_star]
    linarith

end Differencing

/-! ### Quadratic phases -/

/-- A geometric sum of a phase `e^{2πi x}`, `0 < |x| ≤ 1/2`, is at most `1 / (2 |x|)`. -/
theorem norm_sum_exp_pow_le {x : ℝ} (hx : x ≠ 0) (hx' : |x| ≤ 1 / 2) (k : ℕ) :
    ‖∑ j ∈ range k, Complex.exp (Complex.I * (2 * Real.pi * x : ℝ)) ^ j‖ ≤ 1 / (2 * |x|) := by
  set q := Complex.exp (Complex.I * (2 * Real.pi * x : ℝ)) with hq
  have hπ := Real.pi_pos
  have hx0 : 0 < |x| := abs_pos.mpr hx
  have h1 : 4 * |x| ≤ ‖q - 1‖ := by
    rw [hq, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_two, show 2 * Real.pi * x / 2 = Real.pi * x by ring]
    have h2 : |Real.pi * x| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hπ]
      nlinarith
    have h3 := Real.mul_abs_le_abs_sin h2
    rw [abs_mul, abs_of_pos hπ, ← mul_assoc, div_mul_cancel₀ _ hπ.ne'] at h3
    linarith
  have h2 : ‖q ^ k - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, hq, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_pow, norm_one]
    norm_num
  have h3 := congrArg norm (geom_sum_mul q k)
  rw [norm_mul] at h3
  rw [le_div_iff₀ (by positivity)]
  have h4 := norm_nonneg (∑ j ∈ range k, q ^ j)
  nlinarith

/-- **A sum of quadratic phases has no resonance.** For a unitary element `θ` of a C*-algebra, real
`β ≠ 0`, `4 |β| n ≤ 1` and `k ≤ n`,
`‖Σ_{i<k} e^{2πi β i²} θ^i‖² ≤ n + (1 + ln n) / (2 |β|)`. -/
theorem norm_sq_sum_quadraticPhase_le {A : Type*} [CStarAlgebra A] {θ : A} (hθ : θ ∈ unitary A)
    {β : ℝ} (hβ : β ≠ 0) {k n : ℕ} (hk : k ≤ n) (hn : 4 * |β| * n ≤ 1) :
    ‖∑ i ∈ range k, Complex.exp (Complex.I * (2 * Real.pi * (β * i ^ 2) : ℝ)) • θ ^ i‖ ^ 2 ≤
      n + (1 + Real.log n) / (2 * |β|) := by
  have hβ0 : 0 < |β| := abs_pos.mpr hβ
  have hnorm : ∀ x : ℝ, ‖Complex.exp (Complex.I * (x : ℝ))‖ = 1 := fun x ↦ by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  refine (norm_sq_sum_smul_pow_le hθ (fun i ↦ hnorm _) k).trans ?_
  have h1 : ∀ h ∈ Ico 1 k, ‖∑ j ∈ range (k - h),
      Complex.exp (Complex.I * (2 * Real.pi * (β * (j + h : ℕ) ^ 2) : ℝ)) *
        star (Complex.exp (Complex.I * (2 * Real.pi * (β * j ^ 2) : ℝ)))‖ ≤
      1 / (4 * |β|) * (h : ℝ)⁻¹ := fun h hh ↦ by
    obtain ⟨hh1, hh2⟩ := mem_Ico.mp hh
    have hh0 : (0 : ℝ) < h := by exact_mod_cast hh1
    have h2 : ∀ j : ℕ, Complex.exp (Complex.I * (2 * Real.pi * (β * (j + h : ℕ) ^ 2) : ℝ)) *
        star (Complex.exp (Complex.I * (2 * Real.pi * (β * j ^ 2) : ℝ))) =
        Complex.exp (Complex.I * (2 * Real.pi * (β * h ^ 2) : ℝ)) *
          Complex.exp (Complex.I * (2 * Real.pi * (2 * β * h) : ℝ)) ^ j := fun j ↦ by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_natCast_mul, ← Complex.exp_add,
        ← Complex.exp_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 1
      push_cast
      ring
    simp only [h2]
    rw [← mul_sum, norm_mul, hnorm, one_mul]
    have h3 : |2 * β * h| = 2 * |β| * h := by
      rw [abs_mul, abs_mul, abs_two, abs_of_pos hh0]
    have h4 : (h : ℝ) ≤ n := by exact_mod_cast (hh2.le.trans hk)
    refine (norm_sum_exp_pow_le (by positivity) ?_ _).trans_eq ?_
    · rw [h3]
      nlinarith
    · rw [h3]
      field_simp
      ring
  have h2 : ∑ h ∈ Ico 1 k, (h : ℝ)⁻¹ ≤ 1 + Real.log n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · obtain rfl : k = 0 := by omega
      simp
    have h3 := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc] at h3
    push_cast at h3
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦ by positivity) h3
    rw [mem_Ico] at hi
    exact mem_Icc.mpr ⟨hi.1, by omega⟩
  have h3 := (sum_le_sum h1).trans_eq (mul_sum _ _ _).symm
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (4 * |β|))
  have h5 : (k : ℝ) ≤ n := by exact_mod_cast hk
  calc _ ≤ (n : ℝ) + 2 * (1 / (4 * |β|) * (1 + Real.log n)) := by
        gcongr
        exact h3.trans h4
    _ = _ := by
        field_simp
        ring

end ManyBody
