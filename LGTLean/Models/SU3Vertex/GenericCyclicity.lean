/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.LeadingMatrix
import LGTLean.Net.Krylov.Hessenberg

/-!
# A single cyclic seed at almost all triple powers

The leading coefficient matrix is tridiagonal with a nonzero first
superdiagonal. Its transpose has a cyclic first vector. The determinant
of the corresponding Krylov matrix therefore excludes only finitely many
triple powers, with a bound independent of all starting link powers.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Krylov

open Matrix

theorem leadingMatrix_zero (a b c d e f : ℕ) {i j : Fin (chainLength d e f + 1)}
    (hij : j.val + 1 < i.val ∨ i.val + 1 < j.val) :
    leadingMatrix a b c d e f j i = 0 := by
  rw [leadingMatrix, Matrix.of_apply]
  split
  next h =>
    have h1 := bandOffset_add h
    have h3 : bandOffset i j ≠ 3 := by omega
    have h4 : bandOffset i j ≠ 4 := by omega
    have h5 : bandOffset i j ≠ 5 := by omega
    simp [leadingOffset, h3, h4, h5]
  · rfl

theorem leadingMatrix_upper (a b c d e f : ℕ) {i j : Fin (chainLength d e f + 1)}
    (hij : j.val + 1 = i.val) :
    leadingMatrix a b c d e f j i = forwardWeight a b c i := by
  have h : j ∈ casimirWindow i := mem_casimirWindow.mpr (by omega)
  have ho : bandOffset i j = 3 := by have := bandOffset_add h; omega
  simp [leadingMatrix, h, ho, leadingOffset]

theorem leadingMatrix_lower (a b c d e f : ℕ) {i j : Fin (chainLength d e f + 1)}
    (hij : i.val + 1 = j.val) :
    leadingMatrix a b c d e f j i = reverseWeight d e f i := by
  have h : j ∈ casimirWindow i := mem_casimirWindow.mpr (by omega)
  have ho : bandOffset i j = 5 := by have := bandOffset_add h; omega
  simp [leadingMatrix, h, ho, leadingOffset]

theorem det_powerTable_leading (a b c d e f : ℕ) :
    (powerTable (leadingMatrix a b c d e f)ᵀ 0).det ≠ 0 := by
  apply det_powerTable_ne_zero
  · exact fun i j hj ↦ leadingMatrix_zero a b c d e f (Or.inl hj)
  · intro i j hj
    rw [Matrix.transpose_apply, leadingMatrix_upper a b c d e f hj, forwardWeight]
    have hi : 0 < i.val := by omega
    simp only [ne_eq, mul_eq_zero, Nat.cast_eq_zero]
    omega

/-- **Uniform exception count for the transpose cyclic vector.** -/
theorem cyclic_casimir_except {s : Bool} {P : Fin 9 → KetPolynomial}
    (hP : ∀ j, IsSample s (samplePoint j) (P j))
    (a b c : ℕ) {d e f : ℕ} (hd : 0 < chainLength d e f) :
    ∃ S : Finset ℕ, S.card ≤ 9 * (chainLength d e f + 1).choose 2 ∧
      ∀ t ∉ S, (powerTable (clearedMatrix (bandPolynomials P) a b c d e f t)ᵀ 0).det ≠ 0 := by
  apply cyclic_except _ _ (det_powerTable_leading a b c d e f)
  exact fun i j ↦ top_clearedMatrix hP a b c hd j i

end LGT.SU3Vertex

end
