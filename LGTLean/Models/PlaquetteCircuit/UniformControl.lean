/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The rotation angles of a uniformly controlled gate on qudits

A rotation of one qudit controlled by `k` qudits, of dimensions `d_1, …, d_k`, is decomposed in
arXiv:2506.10945 into rotations by angles `β` and controlled exchanges in the order of a Gray code.
The angle applied for the control word `b` is `θ_b = ∑_g M_{b g} β_g` with
```
M_{b g} = ∏_l (-1)^{f(b_l, g_l)},   f(b, g) = 1 if 0 < b ≤ g, and 0 otherwise
```
(equation `eq:qudit-beta-matrix`). The decomposition reproduces every choice of angles `θ` exactly
when `M` is invertible.

For the full set of control words `ℤ_{d_1} × ⋯ × ℤ_{d_k}` (equation `eq:conjecture`) the source
says: "we conjecture our particular implementation yields an invertible `M`". This file proves it
(`LGT.isUnit_uniformControl_submatrix`). For this set the two sequences of words that index the rows
and the columns each contain every word once: the first is the lexicographic order and the second
the reflected order. The theorem holds for any two such orders.

The statement mentions no gauge theory. It belongs in the circuit layer of QICLean and is stated
here until the circuits for the plaquette terms are.

## Main results

* `LGT.isUnit_uniformControl` — `M` is invertible.
* `LGT.isUnit_uniformControl_submatrix` — the same for the rows and the columns in any order.

## References

* arXiv:2506.10945, equations `eq:qudit-beta-matrix` and `eq:conjecture`, Appendix `app:ccdbt`.
-/

open Matrix Finset

namespace LGT

/-- The sign `(-1)^{f(b, g)}` of one digit: `-1` if `0 < b ≤ g`, and `1` otherwise. -/
def digitSign (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  .of fun b g ↦ if 0 < b.val ∧ b ≤ g then -1 else 1

/-- The matrix `M` of arXiv:2506.10945, `eq:qudit-beta-matrix`, for control qudits of dimensions
`d l`, with rows and columns indexed by the control words. -/
def uniformControl {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    Matrix (∀ l, Fin (d l)) (∀ l, Fin (d l)) ℝ :=
  .of fun b g ↦ ∏ l, digitSign (d l) (b l) (g l)

/-- The matrix of signs of one digit is invertible: its rows determine the sums of a vector over
the final segments of the digits. -/
lemma isUnit_digitSign (n : ℕ) : IsUnit (digitSign n) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (digitSign n).mulVecLin).2 fun v hv ↦ ?_
  have hrow (b : Fin n) : ∑ g, digitSign n b g * v g = 0 := congrFun hv b
  -- the sum over a final segment vanishes
  have htail (b : Fin n) : ∑ g with b ≤ g, v g = 0 := by
    have h0 : ∑ g, v g = 0 := by
      have := hrow ⟨0, b.pos⟩
      simpa [digitSign] using this
    rcases Nat.eq_zero_or_pos b.val with hb | hb
    · rw [← h0]
      exact sum_congr (filter_true_of_mem fun g _ ↦ Fin.le_def.2 (by omega)) fun _ _ ↦ rfl
    · have h1 : ∑ g, digitSign n b g * v g = ∑ g, v g - 2 * ∑ g with b ≤ g, v g := by
        rw [sum_filter, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun g _ ↦ ?_
        by_cases h : b ≤ g <;> simp [digitSign, hb, h]
        ring
      rw [hrow, h0] at h1
      linarith
  by_contra hne
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hne
  obtain ⟨m, hm, hmax⟩ := (univ.filter fun g ↦ v g ≠ 0).exists_max_image id
    ⟨g, by simpa using hg⟩
  refine (mem_filter.1 hm).2 ?_
  rw [← htail m, sum_eq_single m]
  · intro g hg hgm
    by_contra h
    exact hgm (le_antisymm (hmax g (by simpa using h)) (mem_filter.1 hg).2)
  · simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)

/-- **The matrix of a uniformly controlled gate is invertible**, for control qudits of any
dimensions. -/
theorem isUnit_uniformControl : IsUnit (uniformControl d) := by
  refine IsUnit.of_mul_eq_one (Matrix.of fun b g ↦ ∏ l, (digitSign (d l))⁻¹ (b l) (g l)) ?_
  ext b g
  have h (l : ι) : ∑ x, digitSign (d l) (b l) x * (digitSign (d l))⁻¹ x (g l) =
      if b l = g l then 1 else 0 := by
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1
      (isUnit_digitSign _)), Matrix.one_apply]
  simp only [Matrix.mul_apply, uniformControl, of_apply, ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun l x ↦ digitSign (d l) (b l) x * (digitSign (d l))⁻¹ x (g l),
    prod_congr rfl fun l _ ↦ h l, Fintype.prod_ite_zero, Matrix.one_apply]
  simp [funext_iff]

omit [DecidableEq ι] in
/-- **The conjecture of arXiv:2506.10945 on uniform control.** For control qudits of any
dimensions and the set of all control words, the matrix `M` is invertible, with the rows and the
columns taken in any order. -/
theorem isUnit_uniformControl_submatrix {n : Type*} [Fintype n] [DecidableEq n]
    (b g : n ≃ ∀ l, Fin (d l)) : IsUnit ((uniformControl d).submatrix b g) := by
  classical exact (Matrix.isUnit_submatrix_equiv b g).2 (isUnit_uniformControl d)

end LGT
