/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.HankelToda
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Toeplitz determinants of a sequence with the recursion of the Bessel functions

Let `a : ℤ → K` be a sequence in a field of characteristic zero with `a (-k) = a k` and
`k a_k = c (a_{k-1} - a_{k+1})`, `c ≠ 0`, as the modified Bessel functions `I_k(x)` with `c = x/2`.
Let `D n = det (a_{i-j})`, `E n = det (a_{i-j+1})`, `i, j < n`. Then

* `D (n+2) D n = D (n+1)² - E (n+1)²` (`LGT.OneLink.toepD_mul`), for every symmetric `a`;
* two consecutive determinants do not vanish together, if `a_0`, `a_1` do not
  (`LGT.OneLink.toepD_consecutive`);
* if `K = ℂ` and the conjugate of `a_k` is `(-1)^k a_k`, as for `I_k(i y)`, `y` real, then
  `D (2 n)` is real and positive (`LGT.OneLink.toepD_even_pos`).

For the second statement, a null vector `u` of the matrix of size `n + 1`, when
`D (n+1) = E (n+1) = 0` and `D n ≠ 0`, is orthogonal to one more row on each side. By the recursion
`(j u_j)` is then a null vector too, so that `u` has one nonzero entry only, while its first and
last entries do not vanish.

The module mentions no gauge theory; it moves to QICLean when its interface is settled.
-/

open Finset Matrix

namespace LGT.OneLink

variable {K : Type*} [Field K]

/-- `det (a_{i-j})`, `i, j < n`. -/
def toepD (a : ℤ → K) (n : ℕ) : K := (of fun i j : Fin n ↦ a ((i : ℤ) - j)).det

/-- `det (a_{i-j+1})`, `i, j < n`. -/
def toepE (a : ℤ → K) (n : ℕ) : K := (of fun i j : Fin n ↦ a ((i : ℤ) - j + 1)).det

variable {a : ℤ → K}

@[simp] theorem toepD_zero : toepD a 0 = 1 := by simp [toepD]

/-! ### The Desnanot–Jacobi identity -/

private theorem sq_det_submatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (M : Matrix m m K) (e₁ e₂ : n ≃ m) :
    (M.submatrix e₁ e₂).det ^ 2 = M.det ^ 2 := by
  have h : M.submatrix e₁ e₂ = (M.submatrix e₂ e₂).submatrix (e₁.trans e₂.symm) id := by
    ext i j; simp
  rw [h, det_permute, det_submatrix_equiv_self, mul_pow]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e₁.trans e₂.symm)) with h | h <;> simp [h]

/-- The middle indices `1, …, n`, then `0` and `n + 1`. -/
private def idx (n : ℕ) : Fin n ⊕ Fin 2 → ℤ :=
  Sum.elim (fun i ↦ (i : ℤ) + 1) ![0, (n : ℤ) + 1]

private def low (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique Unit (Fin 1))).trans
    ((Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr (add_comm 1 n))))

private def high (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv

private theorem low_val (n : ℕ) (i : Fin n ⊕ Unit) :
    ((low n i : Fin (n + 1)) : ℤ) = idx n (Sum.map id (fun _ ↦ 0) i) := by
  rcases i with i | i <;> simp [low, idx]

private theorem high_val (n : ℕ) (i : Fin n ⊕ Unit) :
    ((high n i : Fin (n + 1)) : ℤ) + 1 = idx n (Sum.map id (fun _ ↦ 1) i) := by
  rcases i with i | i <;> simp [high, idx]

private def full (n : ℕ) : Fin n ⊕ Fin 2 ≃ Fin (n + 2) :=
  ((Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv (m := 1) (n := 1)).symm).trans
    ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr
      ((Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr (add_comm 1 n))))
      (Equiv.refl _)))).trans finSumFinEquiv

private theorem full_val (n : ℕ) (i : Fin n ⊕ Fin 2) :
    ((full n i : Fin (n + 2)) : ℤ) = idx n i := by
  rcases i with i | i
  · simp [full, idx]
  · fin_cases i
    · have : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := by decide
      simp [full, idx, this]
    · have : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := by decide
      simp [full, idx, this]

/-- **The Desnanot–Jacobi identity** for a symmetric sequence. -/
theorem toepD_mul (hs : ∀ k, a (-k) = a k) (n : ℕ) :
    toepD a (n + 2) * toepD a n = toepD a (n + 1) ^ 2 - toepE a (n + 1) ^ 2 := by
  let M : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) K := of fun i j ↦ a (idx n i - idx n j)
  have h := M.det_mul_det_toBlocks₁₁
  have h0 : M.det = toepD a (n + 2) := by
    rw [toepD, ← det_submatrix_equiv_self (full n)]
    congr 1
    ext i j
    simp [M, full_val]
  have h1 : M.toBlocks₁₁.det = toepD a n := by
    rw [toepD]; congr 1; ext i j; simp [M, toBlocks₁₁, idx]
  have h00 : M.borderedDet 0 0 = toepD a (n + 1) := by
    rw [toepD, ← det_submatrix_equiv_self (low n), borderedDet]
    congr 1
    ext i j
    simp only [submatrix_apply, of_apply, M, low_val]
  have h11 : M.borderedDet 1 1 = toepD a (n + 1) := by
    rw [toepD, ← det_submatrix_equiv_self (high n), borderedDet]
    congr 1
    ext i j
    simp only [submatrix_apply, of_apply, M, ← high_val]
    congr 1; ring
  have h01 : M.borderedDet 0 1 = M.borderedDet 1 0 := by
    rw [borderedDet, borderedDet, ← det_transpose]
    congr 1
    ext i j
    simp only [transpose_apply, submatrix_apply, of_apply, M]
    rw [← hs, neg_sub]
  have h10 : M.borderedDet 1 0 ^ 2 = toepE a (n + 1) ^ 2 := by
    rw [toepE, ← sq_det_submatrix _ (high n) (low n), borderedDet]
    congr 2
    ext i j
    simp only [submatrix_apply, of_apply, M, low_val, ← high_val]
    congr 1; ring
  rw [h0, h1, h00, h11, h01, ← sq, ← sq, h10] at h
  exact h

/-! ### Null vectors -/

/-- A vector with first entry zero, orthogonal to the rows `1, …, n`, is zero if `D n ≠ 0`. -/
private theorem eq_zero_of_rows {n : ℕ} (hD : toepD a n ≠ 0) {z : Fin (n + 1) → K} (h0 : z 0 = 0)
    (h : ∀ i : ℤ, 1 ≤ i → i ≤ n → ∑ j : Fin (n + 1), a (i - j) * z j = 0) : z = 0 := by
  have h1 : (of fun i j : Fin n ↦ a ((i : ℤ) - j)) *ᵥ (fun j ↦ z j.succ) = 0 := by
    funext i
    have h2 := h ((i : ℤ) + 1) (by omega) (by have := i.2; omega)
    rw [Fin.sum_univ_succ, h0, mul_zero, zero_add] at h2
    simp only [mulVec, dotProduct, of_apply, Pi.zero_apply]
    rw [← h2]
    refine sum_congr rfl fun j _ ↦ ?_
    congr 2; push_cast [Fin.val_succ]; ring
  have h2 := eq_zero_of_mulVec_eq_zero hD h1
  funext j
  refine Fin.cases h0 (fun j ↦ congrFun h2 j) j

/-- **No common zero** of `D (n+1)` and `E (n+1)` when `D n ≠ 0`. -/
theorem not_toepD_toepE_eq_zero [CharZero K] {c : K} (hs : ∀ k, a (-k) = a k)
    (hr : ∀ k : ℤ, (k : K) * a k = c * (a (k - 1) - a (k + 1)))
    (h01 : ¬ (a 0 = 0 ∧ a 1 = 0)) {n : ℕ}
    (hD : toepD a n ≠ 0) : ¬ (toepD a (n + 1) = 0 ∧ toepE a (n + 1) = 0) := by
  rintro ⟨hD1, hE1⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact h01 ⟨by simpa [toepD] using hD1, by simpa [toepE] using hE1⟩
  obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 hD1
  obtain ⟨w, hw, hw0⟩ := exists_mulVec_eq_zero_iff.2 hE1
  -- the rows orthogonal to `v` and `w`
  have rv : ∀ i : ℤ, 0 ≤ i → i ≤ n → ∑ j : Fin (n + 1), a (i - j) * v j = 0 := by
    intro i h0 h1
    lift i to ℕ using h0
    simpa [mulVec, dotProduct] using congrFun hv0 ⟨i, by omega⟩
  have rw' : ∀ i : ℤ, 1 ≤ i → i ≤ n + 1 → ∑ j : Fin (n + 1), a (i - j) * w j = 0 := by
    intro i h0 h1
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 1 := ⟨(i - 1).toNat, by omega⟩
    have h2 := congrFun hw0 ⟨k, by omega⟩
    simp only [mulVec, dotProduct, of_apply, Pi.zero_apply] at h2
    rw [← h2]
    exact sum_congr rfl fun j _ ↦ by congr 2; ring
  have hv1 : v 0 ≠ 0 := fun h ↦
    hv (eq_zero_of_rows hD h fun i h1 h2 ↦ rv i (by omega) h2)
  -- a vector orthogonal to the rows `1, …, n` is a multiple of `v`
  have prop : ∀ z : Fin (n + 1) → K,
      (∀ i : ℤ, 1 ≤ i → i ≤ n → ∑ j : Fin (n + 1), a (i - j) * z j = 0) →
      ∃ s : K, z = s • v := by
    intro z hz
    refine ⟨z 0 / v 0, sub_eq_zero.1 (eq_zero_of_rows hD (z := z - (z 0 / v 0) • v)
      (by simp [hv1]) fun i h1 h2 ↦ ?_)⟩
    have h3 := rv i (by omega) h2
    have h4 := hz i h1 h2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib, h4, zero_sub]
    rw [neg_eq_zero, ← mul_zero (z 0 / v 0), ← h3, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  -- the row `n + 1`
  obtain ⟨s, rfl⟩ := prop w fun i h1 h2 ↦ rw' i h1 (by omega)
  have hs0 : s ≠ 0 := fun h ↦ hw (by simp [h])
  have r1 : ∑ j : Fin (n + 1), a ((n : ℤ) + 1 - j) * v j = 0 := by
    have h1 := rw' ((n : ℤ) + 1) (by omega) le_rfl
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ s, ← mul_sum] at h1
    exact (mul_eq_zero.1 h1).resolve_left hs0
  -- the reversed vector and the row `-1`
  have rev : ∀ i : ℤ, ∑ j : Fin (n + 1), a (i - j) * v (Fin.rev j) =
      ∑ j : Fin (n + 1), a ((n : ℤ) - i - j) * v j := by
    intro i
    rw [← Equiv.sum_comp Fin.revPerm]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev]
    rw [← hs]
    congr 2
    have := j.2
    rw [Fin.val_rev]
    omega
  obtain ⟨s', hs'⟩ := prop (fun j ↦ v (Fin.rev j)) fun i h1 h2 ↦ by
    rw [rev]; exact rv _ (by omega) (by omega)
  have hs'0 : s' ≠ 0 := fun h ↦ hv (by
    funext j
    have := congrFun hs' (Fin.rev j)
    simpa [h] using this)
  have r2 : ∑ j : Fin (n + 1), a (-1 - j) * v j = 0 := by
    have h1 := rev (-1)
    rw [show (n : ℤ) - -1 = n + 1 by ring, r1] at h1
    have h2 : ∀ j, v (Fin.rev j) = s' * v j := fun j ↦ congrFun hs' j
    simp only [h2, mul_left_comm _ s', ← mul_sum] at h1
    exact (mul_eq_zero.1 h1).resolve_left hs'0
  have rall : ∀ i : ℤ, -1 ≤ i → i ≤ n + 1 → ∑ j : Fin (n + 1), a (i - j) * v j = 0 := by
    intro i h1 h2
    rcases h1.eq_or_lt with h | h
    · rw [← h]; exact r2
    rcases h2.eq_or_lt with h' | h'
    · rw [h']; exact r1
    exact rv i (by omega) (by omega)
  -- the vector `j v_j`
  have h1 : (fun j : Fin (n + 1) ↦ ((j : ℕ) : K) * v j) = 0 := by
    refine eq_zero_of_rows hD (by simp) fun i h1 h2 ↦ ?_
    have e : ∀ j : Fin (n + 1), a (i - j) * (((j : ℕ) : K) * v j) =
        (i : K) * (a (i - j) * v j) - c * (a (i - 1 - j) * v j) + c * (a (i + 1 - j) * v j) := by
      intro j
      have h3 := hr (i - j)
      push_cast at h3
      rw [show i - (j : ℤ) - 1 = i - 1 - j by ring, show i - (j : ℤ) + 1 = i + 1 - j by ring] at h3
      linear_combination -(v j) * h3
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [rall i (by omega) (by omega), rall (i - 1) (by omega) (by omega),
      rall (i + 1) (by omega) (by omega)]
    ring
  have h2 := congrFun h1 (Fin.last n)
  simp only [Fin.val_last, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at h2
  have h3 : v (Fin.last n) = 0 := h2.resolve_left (by omega)
  have h4 := congrFun hs' 0
  simp only [Fin.rev_zero, h3, Pi.smul_apply, smul_eq_mul] at h4
  exact hv1 ((mul_eq_zero.1 h4.symm).resolve_left hs'0)

/-- **Two consecutive determinants do not vanish together.** -/
theorem toepD_consecutive [CharZero K] {c : K} (hs : ∀ k, a (-k) = a k)
    (hr : ∀ k : ℤ, (k : K) * a k = c * (a (k - 1) - a (k + 1)))
    (h01 : ¬ (a 0 = 0 ∧ a 1 = 0)) (n : ℕ) :
    ¬ (toepD a n = 0 ∧ toepD a (n + 1) = 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rintro ⟨h1, h2⟩
    have hD : toepD a n ≠ 0 := fun h ↦ ih ⟨h, h1⟩
    have h3 := toepD_mul hs n
    rw [h1, h2] at h3
    have h4 : toepE a (n + 1) ^ 2 = 0 := by linear_combination h3
    exact not_toepD_toepE_eq_zero hs hr h01 hD ⟨h1, pow_eq_zero_iff two_ne_zero |>.1 h4⟩

/-! ### Positivity -/

section Positive

open ComplexConjugate

variable {a : ℤ → ℂ}

private theorem conj_det (hc : ∀ k, conj (a k) = (-1) ^ k * a k) (n : ℕ) (s : ℤ) :
    conj (of fun i j : Fin n ↦ a ((i : ℤ) - j + s)).det =
      ((-1) ^ s) ^ n * (of fun i j : Fin n ↦ a ((i : ℤ) - j + s)).det := by
  have h1 : (-1 : ℂ) ≠ 0 := by norm_num
  rw [RingHom.map_det]
  have e : (starRingEnd ℂ).mapMatrix (of fun i j : Fin n ↦ a ((i : ℤ) - j + s)) =
      ((-1 : ℂ) ^ s) • (diagonal (fun i : Fin n ↦ (-1 : ℂ) ^ (i : ℤ)) *
        (of fun i j : Fin n ↦ a ((i : ℤ) - j + s)) *
          diagonal fun i : Fin n ↦ (-1 : ℂ) ^ (i : ℤ)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, map_apply, of_apply, hc, Matrix.smul_apply, mul_diagonal,
      diagonal_mul, smul_eq_mul]
    rw [zpow_add₀ h1, zpow_sub₀ h1]
    have : ((-1 : ℂ) ^ (j : ℤ))⁻¹ = (-1) ^ (j : ℤ) := by
      rw [← inv_zpow]; norm_num
    rw [div_eq_mul_inv, this]; ring
  rw [e, det_smul, det_mul, det_mul, det_diagonal, Fintype.card_fin]
  have h2 : (∏ i : Fin n, (-1 : ℂ) ^ (i : ℤ)) * ∏ i : Fin n, (-1 : ℂ) ^ (i : ℤ) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun i _ ↦ ?_
    rw [← mul_zpow]; norm_num
  linear_combination ((-1 : ℂ) ^ s) ^ n * (of fun i j : Fin n ↦ a ((i : ℤ) - j + s)).det * h2

/-- **Positivity** of the determinants of even size for a sequence with `conj a_k = (-1)^k a_k`. -/
theorem toepD_even_pos {c : ℂ} (hs : ∀ k, a (-k) = a k)
    (hr : ∀ k : ℤ, (k : ℂ) * a k = c * (a (k - 1) - a (k + 1))) (h01 : ¬ (a 0 = 0 ∧ a 1 = 0))
    (hc : ∀ k, conj (a k) = (-1) ^ k * a k) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ toepD a (2 * n) = r := by
  induction n with
  | zero => exact ⟨1, one_pos, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr0, hrn⟩ := ih
    have hD : toepD a (2 * n) ≠ 0 := by rw [hrn]; exact_mod_cast hr0.ne'
    have h1 := toepD_mul hs (2 * n)
    have h2 := conj_det hc (2 * n + 1) 0
    have h3 := conj_det hc (2 * n + 1) 1
    simp only [add_zero, zpow_zero, one_pow, one_mul, zpow_one] at h2 h3
    rw [Odd.neg_one_pow ⟨n, rfl⟩] at h3
    change conj (toepD a (2 * n + 1)) = toepD a (2 * n + 1) at h2
    change conj (toepE a (2 * n + 1)) = -1 * toepE a (2 * n + 1) at h3
    have h4 : toepD a (2 * n + 1) ^ 2 - toepE a (2 * n + 1) ^ 2 =
        ((Complex.normSq (toepD a (2 * n + 1)) +
          Complex.normSq (toepE a (2 * n + 1)) : ℝ) : ℂ) := by
      push_cast
      rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self, h2, h3]; ring
    have h5 : 0 < Complex.normSq (toepD a (2 * n + 1)) + Complex.normSq (toepE a (2 * n + 1)) := by
      have h6 := not_toepD_toepE_eq_zero hs hr h01 hD
      have h7 := Complex.normSq_nonneg (toepD a (2 * n + 1))
      have h8 := Complex.normSq_nonneg (toepE a (2 * n + 1))
      by_contra h
      exact h6 ⟨Complex.normSq_eq_zero.1 (by linarith), Complex.normSq_eq_zero.1 (by linarith)⟩
    refine ⟨_ / r, div_pos h5 hr0, ?_⟩
    rw [h4, hrn] at h1
    rw [Complex.ofReal_div, eq_div_iff (by exact_mod_cast hr0.ne'), ← h1]
    rfl

end Positive

end LGT.OneLink
