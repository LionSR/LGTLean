/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.EqualCharge

/-!
# Log-concavity in the charge

The term of charge `q` of the `SU(N)` one-link integral of arXiv:2008.00773 at `μ = 0`,
`T_N(q) = (N h / 2)^{q N} A_N(q) H_N(h, q)` (`LGT.OneLink.chargeTerm`), satisfies
`T_N(q) T_N(q + 2) ≤ T_N(q + 1)²` (`LGT.OneLink.chargeTerm_logConcave`). This is the
Desnanot–Jacobi identity for the first and last rows and columns of the Toeplitz matrix
`I_{q + 1 + i - j}`, in which all minors are positive. Hence `log T_N(q)` is concave and
nonincreasing in `q ≥ 0`.
-/

open Finset PowerSeries

open scoped Topology

namespace LGT.OneLink

section Corner

variable {R : Type*} [CommRing R]

/-- The Desnanot–Jacobi identity for the corners of a Toeplitz matrix. -/
theorem toeplitz_corner (a : ℤ → R) (n : ℕ) :
    (Matrix.of fun i j : Fin (n + 2) ↦ a (i - j)).det *
        (Matrix.of fun i j : Fin n ↦ a (i - j)).det =
      (Matrix.of fun i j : Fin (n + 1) ↦ a (i - j)).det ^ 2 -
        (Matrix.of fun i j : Fin (n + 1) ↦ a (i - j - 1)).det *
          (Matrix.of fun i j : Fin (n + 1) ↦ a (i - j + 1)).det := by
  -- the inner indices `1, …, n`, then `0` and `n + 1`
  let r : Fin n ⊕ Fin 2 → ℕ := Sum.elim (fun i ↦ i + 1) ![0, n + 1]
  let M : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) R := Matrix.of fun i j ↦ a (r i - r j)
  -- `σ` puts the last index first, `τ` keeps the order
  let τ : Fin n ⊕ Unit ≃ Fin (n + 1) :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
  let σ : Fin n ⊕ Unit ≃ Fin (n + 1) := τ.trans (finRotate (n + 1))
  have hτl (i : Fin n) : ((τ (Sum.inl i) : Fin (n + 1)) : ℕ) = i := by simp [τ]
  have hτr (i : Unit) : ((τ (Sum.inr i) : Fin (n + 1)) : ℕ) = n := by simp [τ]
  have hσl (i : Fin n) : ((σ (Sum.inl i) : Fin (n + 1)) : ℕ) = i + 1 := by
    have : τ (Sum.inl i) ≠ Fin.last n := by
      intro h; have := congrArg Fin.val h; rw [hτl] at this; simp at this; omega
    simp only [σ, Equiv.trans_apply]
    rw [coe_finRotate_of_ne_last this, hτl]
  have hσr (i : Unit) : ((σ (Sum.inr i) : Fin (n + 1)) : ℕ) = 0 := by
    have : τ (Sum.inr i) = Fin.last n := Fin.ext (by rw [hτr]; simp)
    simp only [σ, Equiv.trans_apply]
    rw [this, finRotate_last]; simp
  have hdet : M.det = (Matrix.of fun i j : Fin (n + 2) ↦ a (i - j)).det := by
    -- the order `1, …, n, 0, n + 1` is a permutation of `0, …, n + 1`
    let e : Fin n ⊕ Fin 2 ≃ Fin (n + 2) := Equiv.ofBijective
      (fun i ↦ ⟨r i, by rcases i with i | i; · simp [r]
                        · fin_cases i <;> simp [r]⟩) (by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨?_, by simp⟩
        rintro (i | i) (j | j) h
        · simp [r] at h; simp [Fin.ext_iff]; omega
        · fin_cases j <;> simp [r] at h; omega
        · fin_cases i <;> simp [r] at h; omega
        · fin_cases i <;> fin_cases j <;> simp [r] at h ⊢)
    rw [← Matrix.det_submatrix_equiv_self e]
    rfl
  have h11 : M.toBlocks₁₁.det = (Matrix.of fun i j : Fin n ↦ a (i - j)).det := by
    congr 1; ext i j
    simp only [M, r, Matrix.toBlocks₁₁, Matrix.of_apply, Sum.elim_inl]
    congr 1; push_cast; ring
  have hb00 : M.borderedDet 0 0 = (Matrix.of fun i j : Fin (n + 1) ↦ a (i - j)).det := by
    rw [Matrix.borderedDet, ← Matrix.det_submatrix_equiv_self σ]
    congr 1
    ext (i | i) (j | j) <;> simp [M, r, hσl, hσr]
  have hb11 : M.borderedDet 1 1 = (Matrix.of fun i j : Fin (n + 1) ↦ a (i - j)).det := by
    rw [Matrix.borderedDet, ← Matrix.det_submatrix_equiv_self τ]
    congr 1
    ext (i | i) (j | j) <;> simp [M, r, hτl, hτr]
  let π : Equiv.Perm (Fin (n + 1)) := finRotate (n + 1)
  have hb01 : M.borderedDet 0 1 = ((Equiv.Perm.sign π : ℤ) : R) *
      (Matrix.of fun i j : Fin (n + 1) ↦ a (i - j - 1)).det := by
    rw [Matrix.borderedDet, ← Matrix.det_permute, ← Matrix.det_submatrix_equiv_self τ]
    congr 1
    ext i j
    have hr : ((r (Sum.map id (fun _ ↦ (0 : Fin 2)) i) : ℕ)) = ((π (τ i) : Fin (n + 1)) : ℕ) := by
      rcases i with i | i
      · exact (hσl i).symm
      · exact (hσr i).symm
    have hc : ((r (Sum.map id (fun _ ↦ (1 : Fin 2)) j) : ℕ)) = ((τ j : Fin (n + 1)) : ℕ) + 1 := by
      rcases j with j | j
      · rw [hτl]; rfl
      · rw [hτr]; rfl
    simp only [M, Matrix.submatrix_apply, Matrix.of_apply, id]
    rw [hr, hc]
    congr 1; push_cast; ring
  have hb10 : M.borderedDet 1 0 = ((Equiv.Perm.sign π : ℤ) : R) *
      (Matrix.of fun i j : Fin (n + 1) ↦ a (i - j + 1)).det := by
    rw [Matrix.borderedDet, ← Matrix.det_permute', ← Matrix.det_submatrix_equiv_self τ]
    congr 1
    ext i j
    have hr : ((r (Sum.map id (fun _ ↦ (0 : Fin 2)) j) : ℕ)) = ((π (τ j) : Fin (n + 1)) : ℕ) := by
      rcases j with j | j
      · exact (hσl j).symm
      · exact (hσr j).symm
    have hc : ((r (Sum.map id (fun _ ↦ (1 : Fin 2)) i) : ℕ)) = ((τ i : Fin (n + 1)) : ℕ) + 1 := by
      rcases i with i | i
      · rw [hτl]; rfl
      · rw [hτr]; rfl
    simp only [M, Matrix.submatrix_apply, Matrix.of_apply, id]
    rw [hr, hc]
    congr 1; push_cast; ring
  have h := M.det_mul_det_toBlocks₁₁
  rw [hdet, h11, hb00, hb11, hb01, hb10] at h
  rw [h]
  have hs : ((Equiv.Perm.sign π : ℤ) : R) * ((Equiv.Perm.sign π : ℤ) : R) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  linear_combination -(Matrix.of fun i j : Fin (n + 1) ↦ a (i - j - 1)).det *
    (Matrix.of fun i j : Fin (n + 1) ↦ a (i - j + 1)).det * hs

end Corner

/-- The term of charge `q ≥ 0` of the `SU(N)` one-link integral at `μ = 0`. -/
noncomputable def chargeTerm (N : ℕ) (h : ℝ) (q : ℕ) : ℝ := sunTerm N h 0 q

theorem chargeTerm_eq (N : ℕ) (h : ℝ) (q : ℕ) : chargeTerm N h q =
    (N * h / 2) ^ (q * N) * coeffA N q * realH N q ((N : ℝ) ^ 2 * (h ^ 2 / 4)) := by
  simp [chargeTerm, sunTerm, evalR_seriesH]

theorem chargeTerm_zero (N : ℕ) (h : ℝ) : chargeTerm N h 0 = unValue N h := by
  have := sunTerm_zero N h 0
  simpa [chargeTerm] using this

theorem sunTerm_eq (N : ℕ) (h μ : ℝ) (q : ℤ) :
    sunTerm N h μ q = Real.exp (N * μ * q) * chargeTerm N h q.natAbs := by
  simp only [chargeTerm, sunTerm, Int.natAbs_natCast]
  simp
  ring

theorem chargeTerm_pos {N : ℕ} (hN : 0 < N) {h : ℝ} (hh : 0 < h) (q : ℕ) :
    0 < chargeTerm N h q := by
  have h1 := coeffA_pos N q
  have h2 := realH_pos N q (by positivity : 0 ≤ (N : ℝ) ^ 2 * (h ^ 2 / 4))
  rw [chargeTerm_eq]
  positivity

private theorem evalR_toeplitz (N q : ℕ) (t : ℝ) :
    evalR (toeplitz N q) t = coeffA N q * realH N q t := by
  rw [toeplitz_eq, evalR_mul (C_mem_entire _) (seriesHt_mem_entire N q), evalR_C]
  rfl

theorem toeplitz_mem_entire (N q : ℕ) : toeplitz N q ∈ entire := by
  rw [toeplitz_eq]; exact entire.mul_mem (C_mem_entire _) (seriesHt_mem_entire N q)

/-- **Log-concavity in the charge.** -/
theorem chargeTerm_logConcave (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (q : ℕ) :
    chargeTerm N h q * chargeTerm N h (q + 2) ≤ chargeTerm N h (q + 1) ^ 2 := by
  cases N with
  | zero =>
    have hz (q : ℕ) : chargeTerm 0 h q = 1 := by
      have h1 : realH 0 q 0 = 1 := by
        rw [realH, evalR_at_zero, constantCoeff_seriesHt]
      simp [chargeTerm_eq, coeffA_eq, h1]
    simp [hz]
  | succ n =>
    set t : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2 * (h ^ 2 / 4) with ht
    have ht0 : 0 ≤ t := by positivity
    have key := toeplitz_corner (fun k ↦ bessel ((q + 1 : ℕ) + k)) n
    have e0 (m : ℕ) : (Matrix.of fun i j : Fin m ↦
        bessel (((q + 1 : ℕ) : ℤ) + ((i : ℕ) - (j : ℕ)))).det =
        toeplitz m (q + 1) := by
      rw [toeplitz]; congr 1; ext1 i j
      simp only [Matrix.of_apply]; congr 1; ring
    have em : (Matrix.of fun i j : Fin (n + 1) ↦
        bessel (((q + 1 : ℕ) : ℤ) + ((i : ℕ) - (j : ℕ) - 1))).det = toeplitz (n + 1) q := by
      rw [toeplitz]; congr 1; ext1 i j
      simp only [Matrix.of_apply]; congr 1; push_cast; ring
    have ep : (Matrix.of fun i j : Fin (n + 1) ↦
        bessel (((q + 1 : ℕ) : ℤ) + ((i : ℕ) - (j : ℕ) + 1))).det = toeplitz (n + 1) (q + 2) := by
      rw [toeplitz]; congr 1; ext1 i j
      simp only [Matrix.of_apply]; congr 1; push_cast; ring
    rw [e0, e0, e0, em, ep] at key
    have m1 (m q : ℕ) := toeplitz_mem_entire m q
    have h1 := congrArg (evalR · t) key
    rw [sq] at h1
    rw [evalR_mul (m1 _ _) (m1 _ _), evalR_sub (entire.mul_mem (m1 _ _) (m1 _ _))
      (entire.mul_mem (m1 _ _) (m1 _ _)), evalR_mul (m1 _ _) (m1 _ _),
      evalR_mul (m1 _ _) (m1 _ _)] at h1
    simp only [evalR_toeplitz] at h1
    have hpos (m q : ℕ) : 0 < coeffA m q * realH m q t :=
      mul_pos (coeffA_pos m q) (realH_pos m q ht0)
    have h2 : coeffA (n + 1) q * realH (n + 1) q t *
        (coeffA (n + 1) (q + 2) * realH (n + 1) (q + 2) t) ≤
        (coeffA (n + 1) (q + 1) * realH (n + 1) (q + 1) t) ^ 2 := by
      have := mul_pos (hpos (n + 2) (q + 1)) (hpos n (q + 1))
      nlinarith
    rw [chargeTerm_eq, chargeTerm_eq, chargeTerm_eq, ← ht]
    have hs : 0 ≤ (((n + 1 : ℕ) : ℝ) * h / 2) ^ ((q + 1) * (n + 1)) := by positivity
    calc _ = ((((n + 1 : ℕ) : ℝ) * h / 2) ^ ((q + 1) * (n + 1))) ^ 2 *
          (coeffA (n + 1) q * realH (n + 1) q t *
            (coeffA (n + 1) (q + 2) * realH (n + 1) (q + 2) t)) := by ring
      _ ≤ ((((n + 1 : ℕ) : ℝ) * h / 2) ^ ((q + 1) * (n + 1))) ^ 2 *
          (coeffA (n + 1) (q + 1) * realH (n + 1) (q + 1) t) ^ 2 := by gcongr
      _ = _ := by ring

/-! ### Consequences for the logarithm -/

section Log

variable {N : ℕ} {h : ℝ}

/-- `log T_N(q)`. -/
noncomputable def logTerm (N : ℕ) (h : ℝ) (q : ℕ) : ℝ := Real.log (chargeTerm N h q)

theorem logTerm_concave (hN : 0 < N) (hh : 0 < h) (q : ℕ) :
    logTerm N h (q + 2) - logTerm N h (q + 1) ≤ logTerm N h (q + 1) - logTerm N h q := by
  have h1 := Real.log_le_log (mul_pos (chargeTerm_pos hN hh q) (chargeTerm_pos hN hh (q + 2)))
    (chargeTerm_logConcave N hh.le q)
  rw [Real.log_mul (chargeTerm_pos hN hh q).ne' (chargeTerm_pos hN hh (q + 2)).ne',
    Real.log_pow] at h1
  push_cast at h1
  simp only [logTerm]
  linarith

theorem logTerm_antitone (hN : 0 < N) (hh : 0 < h) : Antitone (logTerm N h) := by
  refine antitone_nat_of_succ_le fun q ↦ ?_
  induction q with
  | zero =>
    refine Real.log_le_log (chargeTerm_pos hN hh 1) ?_
    rw [chargeTerm_zero]
    exact sunTerm_le_unValue N hh.le _
  | succ q ih => linarith [logTerm_concave hN hh q]

/-- `log T(0) + log T(2 p) ≤ 2 log T(p)`. -/
theorem logTerm_zero_le (hN : 0 < N) (hh : 0 < h) (p : ℕ) :
    logTerm N h 0 ≤ 2 * logTerm N h p - logTerm N h (2 * p) := by
  have hanti : Antitone fun q ↦ logTerm N h (q + 1) - logTerm N h q :=
    antitone_nat_of_succ_le fun q ↦ logTerm_concave hN hh q
  have e1 : logTerm N h p - logTerm N h 0 =
      ∑ q ∈ range p, (logTerm N h (q + 1) - logTerm N h q) := (sum_range_sub _ _).symm
  have e2 : logTerm N h (2 * p) - logTerm N h p =
      ∑ q ∈ range p, (logTerm N h (p + q + 1) - logTerm N h (p + q)) := by
    rw [two_mul]
    exact (sum_range_sub (fun q ↦ logTerm N h (p + q)) p).symm
  have h3 : logTerm N h (2 * p) - logTerm N h p ≤ logTerm N h p - logTerm N h 0 := by
    rw [e1, e2]
    exact sum_le_sum fun q _ ↦ hanti (Nat.le_add_left q p)
  linarith

end Log

end LGT.OneLink
