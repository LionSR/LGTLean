/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# The Dirac determinant of one-dimensional QCD

For `P ∈ SU(3)` the staggered Dirac determinant of QCD in one dimension is, up to a positive
constant, `det (z P + z⁻¹ P† + A)` with `z = exp(μ/T)` and `A = 2 cosh(μ_c/T)` (arXiv:1307.1416).
This file writes it in the eigenvalues of `P` (`det_eq_prod`) and proves two inequalities for the
trace `t = tr P`: with `T = |t|²` and `τ = Re t³`

* `-T (1 + T) / 2 ≤ τ`  (`neg_le_re_cube`), and
* `T² + 18 T - 27 ≤ 8 τ`  (`deltoid_le`), which says that `t` lies in the deltoid of the traces of
  `SU(3)`.
-/

open Matrix Polynomial

namespace LGT.SubsetMethod

open scoped Matrix.Norms.L2Operator in
/-- The eigenvalues of a matrix of `SU(3)`: three phases with product one. -/
theorem exists_eigenvalues {P : Matrix (Fin 3) (Fin 3) ℂ} (hP : P ∈ specialUnitaryGroup (Fin 3) ℂ) :
    ∃ a b c : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ a * b * c = 1 ∧ P.trace = a + b + c ∧
      ∀ x : ℂ, (P - x • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = (a - x) * (b - x) * (c - x) := by
  have hroots : P.charpoly.roots.card = 3 := by
    rw [splits_iff_card_roots.mp (IsAlgClosed.splits P.charpoly),
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨a, b, c, habc⟩ := Multiset.card_eq_three.mp hroots
  have hprod : P.charpoly = (X - C a) * (X - C b) * (X - C c) := by
    have h := (IsAlgClosed.splits P.charpoly).eq_prod_roots_of_monic P.charpoly_monic
    rw [habc] at h
    rw [h]
    simp [mul_assoc]
  have hdet (x : ℂ) : (P - x • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det =
      (a - x) * (b - x) * (c - x) := by
    have h1 : (P - x • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = -(P.charpoly.eval x) := by
      rw [Matrix.eval_charpoly, ← neg_sub, Matrix.det_neg, Matrix.scalar_apply,
        Matrix.smul_one_eq_diagonal]
      simp
      ring
    rw [h1, hprod]
    simp
    ring
  have hnorm (y : ℂ) (hy : y ∈ P.charpoly.roots) : ‖y‖ = 1 := by
    have h1 : y ∈ spectrum ℂ P := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
      exact (mem_roots'.mp hy).2
    have h2 := spectrum.subset_circle_of_unitary (𝕜 := ℂ) hP.1 h1
    simpa using h2
  refine ⟨a, b, c, hnorm a (by simp [habc]), hnorm b (by simp [habc]), hnorm c (by simp [habc]), ?_,
?_,     hdet⟩
  swap
  · rw [Matrix.trace_eq_sum_roots_charpoly, habc]
    simp [add_assoc]
  have h := hdet 0
  rw [zero_smul, sub_zero, show P.det = 1 from hP.2] at h
  simpa using h.symm

/-- The determinant of `z P + z' P† + A` for `P ∈ SU(3)` and `z z' = 1`, up to positive constants
the staggered Dirac determinant in one dimension. -/
noncomputable def diracDet (P : Matrix (Fin 3) (Fin 3) ℂ) (z z' A : ℂ) : ℂ :=
  (z • P + z' • P.conjTranspose + A • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det

/-- The determinant in terms of the eigenvalues of `P`. -/
theorem diracDet_eq_prod {P : Matrix (Fin 3) (Fin 3) ℂ} (hP : P ∈ specialUnitaryGroup (Fin 3) ℂ)
    {a b c z z' : ℂ} (A : ℂ) (hz : z * z' = 1) (hdet : ∀ x : ℂ,
      (P - x • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = (a - x) * (b - x) * (c - x)) :
    diracDet P z z' A = (z * a ^ 2 + A * a + z') * (z * b ^ 2 + A * b + z') *
      (z * c ^ 2 + A * c + z') := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  obtain ⟨α, hα⟩ : ∃ α : ℂ, z * α ^ 2 + A * α + z' = 0 := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (A ^ 2 - 4 * z * z') (n := 2) (by norm_num)
    refine ⟨(-A + s) / (2 * z), ?_⟩
    field_simp
    linear_combination hs
  let β : ℂ := -A * z' - α
  have hab : z * (α * β) = z' := by
    simp only [β]; linear_combination -hα - A * α * hz
  have hsum : z * (α + β) = -A := by simp only [β]; linear_combination -A * hz
  have h1 : (z • P + z' • P.conjTranspose + A • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * P =
      z • ((P - α • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * (P - β • (1 : Matrix (Fin 3) (Fin 3) ℂ))) :=
          by
    have hu : P.conjTranspose * P = 1 := mem_unitaryGroup_iff'.mp hP.1
    simp only [add_mul, smul_mul_assoc, hu, one_mul, sub_mul, mul_sub, mul_smul_comm, mul_one,
      smul_sub, smul_smul]
    rw [mul_comm β α, hab]
    have h2 : A • P = -((z * α) • P) - (z * β) • P := by
      rw [← neg_smul, ← sub_smul]; congr 1; linear_combination hsum
    rw [h2]
    abel
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, show P.det = 1 from hP.2, mul_one, Matrix.det_smul, Matrix.det_mul, hdet,
    hdet, Fintype.card_fin] at h2
  rw [diracDet, h2]
  have h3 (x : ℂ) : z * ((x - α) * (x - β)) = z * x ^ 2 + A * x + z' := by
    linear_combination hab - x * hsum
  rw [← h3, ← h3, ← h3]
  ring

/-! ### The trace -/

section Trace

variable {a b c : ℂ}

theorem conj_eq_of_norm_one {x : ℂ} (hx : ‖x‖ = 1) : x * (starRingEnd ℂ) x = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hx]; simp

/-- The conjugate of the trace is the second elementary symmetric function of the eigenvalues. -/
theorem conj_trace (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (h : a * b * c = 1) :
    (starRingEnd ℂ) (a + b + c) = a * b + b * c + c * a := by
  have ha' := conj_eq_of_norm_one ha
  have hb' := conj_eq_of_norm_one hb
  have hc' := conj_eq_of_norm_one hc
  rw [map_add, map_add]
  generalize (starRingEnd ℂ) a = a' at *
  generalize (starRingEnd ℂ) b = b' at *
  generalize (starRingEnd ℂ) c = c' at *
  linear_combination (b * c) * ha' + (c * a) * hb' + (a * b) * hc' - (a' + b' + c') * h

/-- The lower bound for `Re t³` from `|t³| = |t|³` and the inequality of the means. -/
theorem neg_le_re_cube (t : ℂ) :
    -(Complex.normSq t * (1 + Complex.normSq t)) / 2 ≤ (t ^ 3).re := by
  have h0 : 0 ≤ Complex.normSq t := Complex.normSq_nonneg t
  have h1 : (t ^ 3).re ^ 2 ≤ Complex.normSq t ^ 3 := by
    have h2 := Complex.normSq_apply (t ^ 3)
    rw [map_pow] at h2
    nlinarith [mul_self_nonneg (t ^ 3).im]
  have h3 : (t ^ 3).re ^ 2 ≤ (Complex.normSq t * (1 + Complex.normSq t) / 2) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (Complex.normSq t)) (sq_nonneg (1 - Complex.normSq t))]
  have h4 := abs_le_of_sq_le_sq' h3 (by positivity)
  linarith [h4.1]

/-- **The deltoid.** The trace `t` of a matrix of `SU(3)` satisfies `|t|⁴ + 18 |t|² - 27 ≤ 8 Re t³`.
The difference of the two sides is the squared modulus of the discriminant. -/
theorem deltoid_le (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (h : a * b * c = 1) :
    Complex.normSq (a + b + c) ^ 2 + 18 * Complex.normSq (a + b + c) - 27 ≤
      8 * ((a + b + c) ^ 3).re := by
  have hu := conj_trace ha hb hc h
  have ha' := conj_eq_of_norm_one ha
  have hb' := conj_eq_of_norm_one hb
  have hc' := conj_eq_of_norm_one hc
  have key : ((8 * ((a + b + c) ^ 3).re - (Complex.normSq (a + b + c) ^ 2 +
      18 * Complex.normSq (a + b + c) - 27) : ℝ) : ℂ) =
      (Complex.normSq ((a - b) * (b - c) * (c - a)) : ℂ) := by
    have e1 : (((a + b + c) ^ 3).re : ℂ) =
        ((a + b + c) ^ 3 + (a * b + b * c + c * a) ^ 3) / 2 := by
      rw [Complex.re_eq_add_conj, map_pow, hu]
    push_cast
    rw [e1, ← Complex.mul_conj, ← Complex.mul_conj, hu]
    simp only [map_mul, map_sub]
    have ea : (starRingEnd ℂ) a = b * c := by linear_combination (b * c) * ha' - (starRingEnd ℂ) a
      * h
    have eb : (starRingEnd ℂ) b = c * a := by linear_combination (c * a) * hb' - (starRingEnd ℂ) b
      * h
    have ec : (starRingEnd ℂ) c = a * b := by linear_combination (a * b) * hc' - (starRingEnd ℂ) c
      * h
    rw [ea, eb, ec]
    have hc0 : a * b ≠ 0 := by
      intro h0; rw [h0] at h; simp at h
    have hcc : c = (a * b)⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination h)
    rw [hcc]
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hc0
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hc0
    field_simp
    ring
  have h1 := Complex.ofReal_injective key
  have h2 := Complex.normSq_nonneg ((a - b) * (b - c) * (c - a))
  linarith

end Trace

end LGT.SubsetMethod
