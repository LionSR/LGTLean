/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.ToeplitzPainleve

/-!
# Reflection coefficients as ratios of Toeplitz determinants

For a symmetric sequence `a` none of whose Toeplitz determinants `D n` vanishes, the reflection
coefficient of the orthogonal polynomials is `γ_n = (-1)^{n-1} E n / D n`, and the norms are
`h_n = D (n+1) / D n`.  This turns the recursion for `γ` into the discrete Painlevé II equation for
`α n = E n / D n` (`LGT.OneLink.toepAlpha_painleve`).

The module mentions no gauge theory; it moves to QICLean when its interface is settled.
-/

open Finset Matrix

open scoped LaurentPolynomial

namespace LGT.OneLink

open LaurentPolynomial (T C invert)

variable {K : Type*} [Field K] {a : ℤ → K}

theorem coeff_eq_zero_of_expo {m n : ℤ} {f : K[T;T⁻¹]} (hf : f ∈ expo K m n) {j : ℤ}
    (hj : j < m ∨ n < j) : f.coeff j = 0 := by
  induction hf using Submodule.span_induction with
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx]
  | mem x hx =>
    obtain ⟨k, k1, k2, rfl⟩ := hx
    rw [LaurentPolynomial.T_apply, ite_eq_right (by omega)]

theorem eq_sum_of_expo {n : ℕ} {f : K[T;T⁻¹]} (hf : f ∈ expo K 0 n) :
    f = ∑ j : Fin (n + 1), f.coeff (j : ℕ) • T ((j : ℕ) : ℤ) := by
  induction hf using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    conv_lhs => rw [hx, hy]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by simp [add_smul]
  | smul r x _ hx =>
    conv_lhs => rw [hx]
    rw [smul_sum]
    exact sum_congr rfl fun j _ ↦ by simp [mul_smul]
  | mem x hx =>
    obtain ⟨k, k1, k2, rfl⟩ := hx
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le k1
    rw [sum_eq_single (⟨k, by omega⟩ : Fin (n + 1))]
    · simp
    · intro j _ hj
      rw [LaurentPolynomial.T_apply, ite_eq_right, zero_smul]
      exact fun h ↦ hj (Fin.ext (by exact_mod_cast h.symm))
    · simp

/-- The norms and the reflection coefficients as ratios of Toeplitz determinants. -/
theorem orthoNorm_mul_toepD (hs : ∀ k, a (-k) = a k) (hD : ∀ n, toepD a n ≠ 0) (n : ℕ) :
    orthoNorm a n * toepD a n = toepD a (n + 1) ∧ orthoNorm a n ≠ 0 ∧
      reflCoeff a n * toepD a n = -(-1) ^ n * toepE a n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨o1, o2⟩ := moment_ortho hs (n := n) fun k hk ↦ (ih k hk).2.1
    obtain ⟨-, s2, s3⟩ := ortho_expo (a := a) n
    set p := ortho a n
    have hp : p ∈ expo K 0 n := by
      have := Submodule.add_mem _ (expo_mono (le_refl _) (by omega) s2)
        (T_mem_expo (K := K) (m := 0) (n := n) (k := n) (by omega) le_rfl)
      rwa [sub_add_cancel] at this
    set M : Matrix (Fin (n + 1)) (Fin (n + 1)) K := of fun i j ↦ a ((i : ℤ) - j) with hM
    have hMD : M.det = toepD a (n + 1) := rfl
    let v : Fin (n + 1) → K := fun j ↦ p.coeff (j : ℕ)
    have hv0 : v 0 = -reflCoeff a n := by
      have h := coeff_eq_zero_of_expo s3 (j := 0) (Or.inl one_pos)
      have h1 : (C (reflCoeff a n) : K[T;T⁻¹]).coeff 0 = reflCoeff a n := by
        have : (C (reflCoeff a n) : K[T;T⁻¹]) = reflCoeff a n • T 0 := by
          rw [LaurentPolynomial.smul_eq_C_mul, LaurentPolynomial.T_zero, mul_one]
        rw [this]; simp
      have h2 : p.coeff 0 + (C (reflCoeff a n) : K[T;T⁻¹]).coeff 0 = 0 := h
      rw [h1] at h2
      exact eq_neg_of_add_eq_zero_left h2
    have hvl : v (Fin.last n) = 1 := by
      have h := coeff_eq_zero_of_expo s2 (j := n) (Or.inr (by omega))
      have h2 : p.coeff n - (T (n : ℤ) : K[T;T⁻¹]).coeff n = 0 := h
      rw [LaurentPolynomial.T_apply, ite_eq_left rfl, sub_eq_zero] at h2
      simpa [v] using h2
    have hMv : M *ᵥ v = Pi.single (Fin.last n) (orthoNorm a n) := by
      ext i
      have h1 : (M *ᵥ v) i = moment a (T (-(i : ℤ)) * p) := by
        conv_rhs => rw [eq_sum_of_expo hp]
        rw [mul_sum, map_sum]
        change ∑ j, M i j * v j = _
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_smul_comm, ← LaurentPolynomial.T_add, map_smul, moment_T, smul_eq_mul, mul_comm,
          ← hs, hM, of_apply]
        congr 2
        ring
      rw [h1]
      rcases eq_or_ne i (Fin.last n) with rfl | hi
      · rw [Pi.single_eq_same, ← o2, Fin.val_last]
      · rw [Pi.single_eq_of_ne hi]
        have := Fin.val_lt_last hi
        exact o1 _ (by omega) (by omega)
    have hadj : ∀ i, M.adjugate i (Fin.last n) * orthoNorm a n = toepD a (n + 1) * v i :=
      fun i ↦ by
        have h1 : M.adjugate *ᵥ (M *ᵥ v) = toepD a (n + 1) • v := by
          rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, hMD]
        have h2 := congrFun h1 i
        rwa [hMv, mulVec_single, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          MulOpposite.smul_eq_mul_unop] at h2
    have hl := hadj (Fin.last n)
    have h0 := hadj 0
    rw [adjugate_fin_succ_eq_det_submatrix] at hl h0
    have d1 : (M.submatrix (Fin.last n).succAbove (Fin.last n).succAbove).det = toepD a n := by
      rw [toepD]; congr 1; ext i j; simp [hM]
    have d2 : (M.submatrix (Fin.last n).succAbove (Fin.succAbove 0)).det = toepE a n := by
      rw [toepE, ← det_transpose]
      congr 1; ext i j
      simp only [transpose_apply, submatrix_apply, hM, of_apply, Fin.succAbove_last,
        Fin.val_castSucc, Fin.zero_succAbove, Fin.val_succ]
      rw [← hs]; congr 1; push_cast; ring
    rw [d1, hvl, mul_one, Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at hl
    rw [d2, hv0, Fin.val_last, Fin.val_zero, add_zero] at h0
    have hn : orthoNorm a n ≠ 0 := fun h ↦ hD (n + 1) (by rw [← hl, h, mul_zero])
    refine ⟨by rw [mul_comm]; exact hl, hn, mul_right_cancel₀ hn ?_⟩
    rw [← hl] at h0
    linear_combination h0

/-- `α n = E n / D n`. -/
def toepAlpha (a : ℤ → K) (n : ℕ) : K := toepE a n / toepD a n

theorem toepAlpha_zero : toepAlpha a 0 = 1 := by simp [toepAlpha, toepE, toepD]

/-- `D (n+2) D n = D (n+1)² (1 - α (n+1)²)`. -/
theorem toepD_mul_eq (hs : ∀ k, a (-k) = a k) (hD : ∀ n, toepD a n ≠ 0) (n : ℕ) :
    toepD a (n + 2) * toepD a n = toepD a (n + 1) ^ 2 * (1 - toepAlpha a (n + 1) ^ 2) := by
  rw [toepD_mul hs, toepAlpha]
  have := hD (n + 1)
  field_simp

/-- **Discrete Painlevé II**: `(n + 1) α (n+1) = c (1 - α (n+1)²)(α (n+2) + α n)`. -/
theorem toepAlpha_painleve {c : K} (hs : ∀ k, a (-k) = a k)
    (hr : ∀ k : ℤ, k * a k = c * (a (k - 1) - a (k + 1))) (hD : ∀ n, toepD a n ≠ 0) (n : ℕ) :
    ((n : K) + 1) * toepAlpha a (n + 1) =
      c * ((1 - toepAlpha a (n + 1) ^ 2) * (toepAlpha a (n + 2) + toepAlpha a n)) := by
  have hα : ∀ n, toepAlpha a n = -(-1) ^ n * reflCoeff a n := fun n ↦ by
    have h := (orthoNorm_mul_toepD hs hD n).2.2
    have h1 : ((-1) ^ n : K) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    rw [toepAlpha, div_eq_iff (hD n), mul_assoc, h]
    linear_combination -toepE a n * h1
  have h := reflCoeff_painleve hs hr (fun k ↦ (orthoNorm_mul_toepD hs hD k).2.1) n
  have h1 : ((-1) ^ n : K) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [hα, hα, hα]
  have e : (-(-1 : K) ^ (n + 1) * reflCoeff a (n + 1)) ^ 2 = reflCoeff a (n + 1) ^ 2 := by
    rw [pow_succ]; linear_combination reflCoeff a (n + 1) ^ 2 * h1
  rw [e, pow_succ, pow_succ, pow_succ]
  linear_combination (-1) ^ n * h

end LGT.OneLink
