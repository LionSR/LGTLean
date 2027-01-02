/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.Energy

/-!
# Eigenvectors of a product determined by two boundary values

For a real matrix `A` of order `n + 1` let `shifted A` be the `n × n` matrix obtained by deleting
the last row and the first column. Suppose that `M = shifted A` satisfies
`2 (r + M i i) + ∑ j ≠ i, |M i j + M j i| < 0` for every `i` (`NegativeEnergy M r`), with `r ≥ 0`,
so that its symmetric part is smaller than `-r`, and suppose the same for `shifted B`. If `x 0 = 0`
and `x ≠ 0`, then

  `‖A x‖ > r ‖x‖`,

since `∑ i < n, (A x) i * x (i+1) < -r ‖x‖²`; the same holds for `B`. Hence an eigenvector `x` of
`A * B` at a real eigenvalue `l` with `|l| ≤ r²` vanishes if `x 0 = 0` and `(B x) 0 = 0`
(`boundary_zero`). In particular the eigenspaces at such `l` have dimension at most two.

## Main definitions

* `ManyBody.InversePositive.shifted`.

## Main results

* `ManyBody.InversePositive.NegativeEnergy.expand`, `ManyBody.InversePositive.boundary_zero`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x : Fin (n + 1) → ℝ} {y : Fin n → ℝ} {r : ℝ}

/-- The matrix `A` without its last row and its first column. -/
def shifted (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A.submatrix Fin.castSucc Fin.succ

/-- If `x 0 = 0`, the matrix `shifted A` maps the other coordinates of `x` to all coordinates of
`A x` but the last. -/
theorem shifted_apply (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hx : x 0 = 0)
    (i : Fin n) : (shifted A *ᵥ (fun j ↦ x j.succ)) i = (A *ᵥ x) i.castSucc := by
  simp only [mulVec, dotProduct, shifted, submatrix_apply]
  rw [Fin.sum_univ_succ (n := n) (fun j ↦ A i.castSucc j * x j), hx, mul_zero, zero_add]

/-- If `shifted A` satisfies `NegativeEnergy` with `r ≥ 0`, and `x ≠ 0` has `x 0 = 0`, then
`r² ‖x‖² < ‖A x‖²`. -/
theorem NegativeEnergy.expand (h : NegativeEnergy (shifted A) r)
    (hr : 0 ≤ r) (hx : x 0 = 0) (hn : x ≠ 0) :
    r ^ 2 * (∑ i, x i ^ 2) < ∑ i, (A *ᵥ x) i ^ 2 := by
  have hp : 0 < ∑ i, x i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩
  have hy : (fun i : Fin n ↦ x i.succ) ≠ 0 := by
    intro e
    apply hn
    funext i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => exact congrFun e i
  have he : (∑ i : Fin n, x i.succ ^ 2) = ∑ i, x i ^ 2 := by
    rw [Fin.sum_univ_succ (n := n) (fun i ↦ x i ^ 2), hx, zero_pow (by decide), zero_add]
  have hu := h.bound hy
  simp only [shifted_apply A hx, he] at hu
  have hv := pow_lt_pow_left₀ (neg_lt_neg_iff.mpr hu) (by simpa using mul_nonneg hr hp.le)
    (by decide : 2 ≠ 0)
  rw [neg_neg, neg_sq, mul_pow, pow_two (∑ i, x i ^ 2), ← mul_assoc] at hv
  apply lt_of_mul_lt_mul_right _ hp.le
  apply hv.trans_le
  have hm := sum_mul_sq_le_sq_mul_sq univ (fun i : Fin n ↦ (A *ᵥ x) i.castSucc)
    (fun i ↦ x i.succ)
  rw [he] at hm
  apply hm.trans
  refine mul_le_mul_of_nonneg_right ?_ hp.le
  rw [Fin.sum_univ_castSucc (n := n) (fun i ↦ (A *ᵥ x) i ^ 2)]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- If `shifted A` and `shifted B` satisfy `NegativeEnergy` with `r ≥ 0` and `|l| ≤ r²`, an
eigenvector `x` of `A * B` at `l` with `x 0 = 0` and `(B x) 0 = 0` vanishes. -/
theorem boundary_zero (hA : NegativeEnergy (shifted A) r) (hB : NegativeEnergy (shifted B) r)
    (hr : 0 ≤ r) {l : ℝ} (hl : |l| ≤ r ^ 2) (hx : x 0 = 0) (hy : (B *ᵥ x) 0 = 0)
    (he : (A * B) *ᵥ x = l • x) : x = 0 := by
  by_contra hn
  have hb := hB.expand hr hx hn
  have hn' : B *ᵥ x ≠ 0 := by
    intro hz
    rw [hz] at hb
    simp only [Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), sum_const_zero] at hb
    exact (not_lt_of_ge (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _))) hb
  have ha := hA.expand hr hy hn'
  rw [mulVec_mulVec, he] at ha
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum] at ha
  refine (not_lt_of_ge ?_) ((mul_le_mul_of_nonneg_left hb.le (sq_nonneg r)).trans_lt ha)
  rw [← mul_assoc, ← sq, ← sq_abs l]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg l) hl 2)
    (sum_nonneg fun _ _ ↦ sq_nonneg _)

end ManyBody.InversePositive

end
