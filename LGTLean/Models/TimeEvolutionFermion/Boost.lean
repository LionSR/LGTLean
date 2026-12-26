/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.MirrorFermion.Determinant
import LGTLean.Realization.UnitaryLink
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef

/-!
# Determinants of positive pseudo-unitary matrices and unitary matrices

A *boost* is a block matrix `H = [[C, Q], [Qᴴ, C]]` with commuting normal blocks, `C ≥ 1` and
`C² - Q Qᴴ = 1`. It is positive definite, has determinant one, and `Γ H Γ = H⁻¹` with
`Γ = diag(1, -1)`. Let `K = [[0, -i], [i, 0]]`. Then

  `H K H = K + i ((Q - Qᴴ) ⊗ 1) H`,

so that `H` decreases the form `K` if `i (Q - Qᴴ) ≤ 0`. A unitary matrix `S ⊗ 1` preserves `K`.
Hence `(S ⊗ 1) ψ = H ψ` has no solution if the decrease is strict, and
`det (1 - (S ⊗ 1)ᴴ H)` does not vanish along a path that joins `S` to `-1` and `H` to `1`. Its phase
is that of `conj (det S)`. This gives

  `(-1)^n det S · det (1 - (S ⊗ 1)ᴴ H) ≥ 0`

for the boosts of `LGT.TimeEvolutionFermion.exists_det_eq_ofReal`, which are defined by a second
unitary matrix. These statements mention no gauge theory and belong in QICLean.
-/

open Matrix ComplexConjugate
open scoped ComplexOrder

noncomputable section

namespace LGT

namespace TimeEvolutionFermion

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The block matrix `[[C, Q], [Qᴴ, C]]`. -/
def boost (C Q : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks C Q Qᴴ C

/-- The block matrix `S ⊗ 1`. -/
def double (S : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks S 0 0 S

/-- The Hermitian form `K = [[0, -i], [i, 0]]`. -/
def formK (n : Type*) [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks 0 (-(Complex.I • 1)) (Complex.I • 1) 0

/-- The grading `Γ = diag(1, -1)`. -/
def grading (n : Type*) [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks 1 0 0 (-1)

/-- The conditions on the blocks of a boost. -/
structure IsBoost (C Q : Matrix n n ℂ) : Prop where
  isHermitian : Cᴴ = C
  comm : C * Q = Q * C
  normal : Q * Qᴴ = Qᴴ * Q
  sq_sub : C * C - Q * Qᴴ = 1
  one_le : ∃ B : Matrix n n ℂ, C = 1 + Bᴴ * B

theorem grading_mul_self : grading n * grading n = 1 := by
  simp [grading, fromBlocks_multiply, fromBlocks_one]

omit [DecidableEq n] in
theorem double_mul (S T : Matrix n n ℂ) : double S * double T = double (S * T) := by
  simp [double, fromBlocks_multiply]

omit [Fintype n] [DecidableEq n] in
theorem double_conjTranspose (S : Matrix n n ℂ) : (double S)ᴴ = double Sᴴ := by
  simp [double, fromBlocks_conjTranspose]

omit [Fintype n] in
theorem double_one : double (1 : Matrix n n ℂ) = 1 := fromBlocks_one

theorem det_double (S : Matrix n n ℂ) : (double S).det = S.det * S.det := by
  rw [double, det_fromBlocks_zero₂₁]

theorem formK_mul_double (S : Matrix n n ℂ) : formK n * double S = double S * formK n := by
  simp [formK, double, fromBlocks_multiply]

theorem grading_mul_double (S : Matrix n n ℂ) :
    grading n * double S = double S * grading n := by
  simp [grading, double, fromBlocks_multiply]

theorem grading_boost (C Q : Matrix n n ℂ) :
    grading n * boost C Q * grading n = boost C (-Q) := by
  simp [grading, boost, fromBlocks_multiply]

namespace IsBoost

variable {C Q : Matrix n n ℂ} (h : IsBoost C Q)

include h

theorem comm' : C * Qᴴ = Qᴴ * C := by
  have := congrArg conjTranspose h.comm
  rw [conjTranspose_mul, conjTranspose_mul, h.isHermitian] at this
  exact this.symm

theorem isHermitian_boost : (boost C Q)ᴴ = boost C Q := by
  rw [boost, fromBlocks_conjTranspose, h.isHermitian, conjTranspose_conjTranspose]

theorem boost_mul_inv : boost C Q * boost C (-Q) = 1 := by
  rw [boost, boost, fromBlocks_multiply, ← fromBlocks_one, conjTranspose_neg]
  congr 1
  · rw [mul_neg, ← sub_eq_add_neg, h.sq_sub]
  · rw [mul_neg, h.comm, neg_add_cancel]
  · rw [mul_neg, h.comm', add_neg_cancel]
  · rw [mul_neg, ← h.normal, neg_add_eq_sub, h.sq_sub]

theorem inv_mul_boost : boost C (-Q) * boost C Q = 1 :=
  mul_eq_one_comm.1 h.boost_mul_inv

/-- `H + H⁻¹ = 2 C ⊗ 1` is positive. -/
theorem posDef : (boost C Q).PosDef := by
  have hH : (boost C Q).IsHermitian := h.isHermitian_boost
  refine hH.posDef_iff_eigenvalues_pos.2 fun i ↦ ?_
  let v : n ⊕ n → ℂ := hH.eigenvectorBasis i
  have hv : boost C Q *ᵥ v = (hH.eigenvalues i : ℂ) • v := hH.mulVec_eigenvectorBasis i
  have hv0 : v ≠ 0 := fun h0 ↦ hH.eigenvectorBasis.orthonormal.ne_zero i (by
    ext j
    exact congrFun h0 j)
  have h1 : v = (hH.eigenvalues i : ℂ) • boost C (-Q) *ᵥ v := by
    have := congrArg (boost C (-Q) *ᵥ ·) hv
    simp only [mulVec_mulVec, h.inv_mul_boost, one_mulVec, mulVec_smul] at this
    exact this
  obtain ⟨B, hB⟩ := h.one_le
  have hsum : boost C Q + boost C (-Q) = (2 : ℂ) • (1 + (double B)ᴴ * double B) := by
    rw [double_conjTranspose, double_mul, boost, boost, fromBlocks_add, ← fromBlocks_one, double,
      fromBlocks_add, fromBlocks_smul, conjTranspose_neg, hB]
    congr 1
    · module
    · simp
    · simp
    · module
  have h2 : 0 < star v ⬝ᵥ v := dotProduct_star_self_pos_iff.2 hv0
  have h3 : 0 ≤ star (double B *ᵥ v) ⬝ᵥ (double B *ᵥ v) := dotProduct_star_self_nonneg _
  have h4 : star v ⬝ᵥ ((boost C Q + boost C (-Q)) *ᵥ v) =
      2 * (star v ⬝ᵥ v + star (double B *ᵥ v) ⬝ᵥ (double B *ᵥ v)) := by
    rw [hsum, smul_mulVec, add_mulVec, one_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul,
      ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
  have h5 : (hH.eigenvalues i : ℂ) * (star v ⬝ᵥ ((boost C Q + boost C (-Q)) *ᵥ v)) =
      ((hH.eigenvalues i : ℂ) ^ 2 + 1) * (star v ⬝ᵥ v) := by
    have h6 : (hH.eigenvalues i : ℂ) • ((boost C Q + boost C (-Q)) *ᵥ v) =
        ((hH.eigenvalues i : ℂ) ^ 2 + 1) • v := by
      rw [add_mulVec, hv, smul_add, ← h1]
      module
    rw [← smul_eq_mul, ← dotProduct_smul, h6, dotProduct_smul, smul_eq_mul]
  rw [h4] at h5
  generalize star v ⬝ᵥ v = x at h2 h5
  generalize star (double B *ᵥ v) ⬝ᵥ (double B *ᵥ v) = y at h3 h5
  obtain ⟨x, rfl⟩ : ∃ r : ℝ, x = r := ⟨x.re, (Complex.ext rfl (Complex.lt_def.1 h2).2.symm)⟩
  obtain ⟨y, rfl⟩ : ∃ r : ℝ, y = r := ⟨y.re, (Complex.ext rfl (Complex.le_def.1 h3).2.symm)⟩
  have h2' : 0 < x := by exact_mod_cast h2
  have h3' : 0 ≤ y := by exact_mod_cast h3
  have h5' : hH.eigenvalues i * (2 * (x + y)) = (hH.eigenvalues i ^ 2 + 1) * x := by
    exact_mod_cast h5
  have h7 : 0 < hH.eigenvalues i * (2 * (x + y)) := by rw [h5']; positivity
  exact pos_of_mul_pos_left h7 (by positivity)

theorem det_boost : (boost C Q).det = 1 := by
  have h1 : (boost C (-Q)).det = (boost C Q).det := by
    have h2 := congrArg det (grading_mul_self (n := n))
    rw [det_mul, det_one] at h2
    rw [← grading_boost, det_mul, det_mul]
    linear_combination (boost C Q).det * h2
  have h2 := congrArg det h.boost_mul_inv
  rw [det_mul, h1, det_one] at h2
  have h3 := h.posDef.det_pos
  obtain ⟨x, hx⟩ : ∃ r : ℝ, (boost C Q).det = r :=
    ⟨_, (Complex.ext rfl (Complex.lt_def.1 h3).2.symm)⟩
  rw [hx] at h2 h3 ⊢
  have h2' : x * x = 1 := by exact_mod_cast h2
  have h3' : 0 < x := by exact_mod_cast h3
  have : x = 1 := by nlinarith
  rw [this, Complex.ofReal_one]

theorem boost_mul_formK_mul_boost : boost C Q * formK n * boost C Q =
    formK n + double (Complex.I • (Q - Qᴴ)) * boost C Q := by
  have h1 : C * C = 1 + Q * Qᴴ := by rw [← h.sq_sub]; abel
  rw [boost, formK, double, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_add]
  congr 1
  · simp only [mul_zero, zero_mul, zero_add, add_zero, mul_smul_comm, smul_mul_assoc, mul_one,
      mul_neg, neg_mul, Matrix.sub_mul, h.comm']
    module
  · simp only [mul_zero, zero_mul, zero_add, add_zero, mul_smul_comm, smul_mul_assoc, mul_one,
      mul_neg, neg_mul, Matrix.sub_mul, h1, ← h.normal]
    module
  · simp only [mul_zero, zero_mul, zero_add, add_zero, mul_smul_comm, smul_mul_assoc, mul_one,
      mul_neg, neg_mul, Matrix.sub_mul, h1]
    module
  · simp only [mul_zero, zero_mul, zero_add, add_zero, mul_smul_comm, smul_mul_assoc, mul_one,
      mul_neg, neg_mul, Matrix.sub_mul, h.comm]
    module

end IsBoost

/-! ### No solutions of `(S ⊗ 1) ψ = E H ψ` -/

/-- The boost `E = [[c, i s], [-i s, c]]`, `c² = 1 + s²`, with a strict decrease of `K`. -/
theorem isBoost_strict (s : ℝ) : IsBoost (n := n) ((√(1 + s ^ 2) : ℂ) • 1)
    ((Complex.I * s) • 1) where
  isHermitian := by simp
  comm := by
    simp only [smul_mul_assoc, mul_smul_comm, one_mul]
    exact smul_comm _ _ _
  normal := by simp [smul_smul, mul_comm]
  sq_sub := by
    have h : (√(1 + s ^ 2) : ℂ) * √(1 + s ^ 2) = 1 + s ^ 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast
      ring
    simp only [conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, mul_one, ← sub_smul, h,
      star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    rw [show (1 + (s : ℂ) ^ 2 - Complex.I * s * (-Complex.I * s)) = 1 by
      linear_combination (s : ℂ) ^ 2 * Complex.I_sq, one_smul]
  one_le := by
    refine ⟨((√(√(1 + s ^ 2) - 1) : ℝ) : ℂ) • 1, ?_⟩
    have h1 : 1 ≤ √(1 + s ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg s])
    have h : (√(√(1 + s ^ 2) - 1) : ℂ) * √(√(1 + s ^ 2) - 1) = √(1 + s ^ 2) - 1 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
      push_cast
      ring
    simp only [conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, mul_one, Complex.star_def,
      Complex.conj_ofReal, h]
    module

/-- If `H` decreases `K` and `E` decreases it strictly, then `(S ⊗ 1) ψ = E H ψ` has only the
solution `ψ = 0`, for unitary `S`. -/
theorem eq_zero_of_double_mulVec_eq {C Q D S : Matrix n n ℂ} (h : IsBoost C Q)
    (hD : Complex.I • (Q - Qᴴ) = -(D * Dᴴ)) (hDC : Dᴴ * C = C * Dᴴ) (hDQ : Dᴴ * Q = Q * Dᴴ)
    (hDQ' : Dᴴ * Qᴴ = Qᴴ * Dᴴ) (hS : Sᴴ * S = 1) {s : ℝ} (hs : 0 < s) {v : n ⊕ n → ℂ}
    (hv : double S *ᵥ v = (boost ((√(1 + s ^ 2) : ℂ) • 1) ((Complex.I * s) • 1) *
      boost C Q) *ᵥ v) : v = 0 := by
  have hE := isBoost_strict (n := n) s
  set E := boost ((√(1 + s ^ 2) : ℂ) • (1 : Matrix n n ℂ)) ((Complex.I * s) • 1) with hEdef
  -- the change of `K` under `E H`
  have h1 : E * formK n * E = formK n - ((2 * s : ℝ) : ℂ) • E := by
    rw [hE.boost_mul_formK_mul_boost]
    have h2 : double (Complex.I • ((Complex.I * s) • (1 : Matrix n n ℂ) -
        ((Complex.I * s) • (1 : Matrix n n ℂ))ᴴ)) = (-((2 * s : ℝ) : ℂ)) • 1 := by
      rw [← double_one, double, double, fromBlocks_smul, smul_zero]
      have : Complex.I • ((Complex.I * s) • (1 : Matrix n n ℂ) -
          ((Complex.I * s) • (1 : Matrix n n ℂ))ᴴ) = (-((2 * s : ℝ) : ℂ)) • 1 := by
        simp only [conjTranspose_smul, conjTranspose_one, star_mul', Complex.star_def,
          Complex.conj_I, Complex.conj_ofReal, ← sub_smul, smul_smul]
        congr 1
        push_cast
        linear_combination (2 * (s : ℂ)) * Complex.I_sq
      rw [this]
    rw [h2, neg_smul, neg_mul, smul_mul_assoc, one_mul, sub_eq_add_neg]
  have h2 : boost C Q * formK n * boost C Q =
      formK n - double D * boost C Q * (double D)ᴴ := by
    rw [h.boost_mul_formK_mul_boost, hD, double_conjTranspose]
    have : double Dᴴ * boost C Q = boost C Q * double Dᴴ := by
      simp [double, boost, fromBlocks_multiply, hDC, hDQ, hDQ']
    have hneg : double (-(D * Dᴴ)) = -double (D * Dᴴ) := by
      simp [double, fromBlocks_neg]
    rw [Matrix.mul_assoc (double D), ← this, ← Matrix.mul_assoc, double_mul, hneg, neg_mul,
      sub_eq_add_neg]
  have h3 : (E * boost C Q)ᴴ * formK n * (E * boost C Q) = formK n -
      double D * boost C Q * (double D)ᴴ -
        ((2 * s : ℝ) : ℂ) • ((boost C Q)ᴴ * E * boost C Q) := by
    rw [conjTranspose_mul, h.isHermitian_boost, hE.isHermitian_boost]
    calc boost C Q * E * formK n * (E * boost C Q) =
          boost C Q * (E * formK n * E) * boost C Q := by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [h1, Matrix.mul_sub, Matrix.sub_mul, h2, mul_smul_comm, smul_mul_assoc]
  have h4 : (double S)ᴴ * formK n * double S = formK n := by
    rw [double_conjTranspose, ← formK_mul_double, Matrix.mul_assoc, double_mul, hS, double_one,
      Matrix.mul_one]
  have key : ∀ (M L : Matrix (n ⊕ n) (n ⊕ n) ℂ), star (M *ᵥ v) ⬝ᵥ (L *ᵥ (M *ᵥ v)) =
      star v ⬝ᵥ ((Mᴴ * L * M) *ᵥ v) := fun M L ↦ by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have h5 := key (double S) (formK n)
  rw [hv, key, h3, h4, sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub, smul_mulVec,
    dotProduct_smul, smul_eq_mul, ← key (boost C Q) E] at h5
  have h6 : star v ⬝ᵥ ((double D * boost C Q * (double D)ᴴ) *ᵥ v) =
      star ((double D)ᴴ *ᵥ v) ⬝ᵥ (boost C Q *ᵥ ((double D)ᴴ *ᵥ v)) := by
    rw [key, conjTranspose_conjTranspose]
  have h7 := h.posDef.posSemidef.dotProduct_mulVec_nonneg ((double D)ᴴ *ᵥ v)
  rw [← h6] at h7
  by_contra hv0
  have h8 : boost C Q *ᵥ v ≠ 0 := fun h0 ↦ hv0 <| by
    have := congrArg (boost C (-Q) *ᵥ ·) h0
    simpa only [mulVec_mulVec, h.inv_mul_boost, one_mulVec, mulVec_zero] using this
  have h9 := hE.posDef.dotProduct_mulVec_pos h8
  have h10 := (Complex.le_def.1 h7).1
  have h11 := (Complex.lt_def.1 h9).1
  have h12 := congrArg Complex.re h5
  rw [Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul] at h12
  rw [Complex.zero_re] at h10 h11
  have : 0 < 2 * s * (star (boost C Q *ᵥ v) ⬝ᵥ (E *ᵥ (boost C Q *ᵥ v))).re := by positivity
  linarith

end TimeEvolutionFermion

end LGT

end
