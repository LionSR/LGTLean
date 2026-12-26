/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic

/-!
# A counterexample to the global-symmetry corollary of Kull, Molnár, Zohar and Cirac

Corollary `thm:GlobalSymmUnitary` of arXiv:1708.00362 states that if a tensor `A` in canonical
form II generates matrix product vectors invariant under `Θ^{⊗N}` for a unitary `Θ`, then
`Σ_{i'} Θ_{ii'} A^{i'} = X⁻¹ Π⁻¹ A^i Π X` with `X` block diagonal in the block structure of `A`
and `Π` a permutation of the `j` blocks that "does not permute the `q` blocks".

The last clause fails. Take one physical level (`d = 1`), the tensor `A = [1] ⊕ [-1]`, the
canonical form with the normal tensor `[1]` repeated with the weights `μ = 1` and `μ = -1`, and
`Θ = -1`. The vectors `ψ^N = tr(A^N) = 1 + (-1)^N` satisfy `(-1)^N ψ^N = ψ^N` for every `N`, but
`ΘA = -A = [-1] ⊕ [1]` is not `X⁻¹ A X` for any invertible `X` with the block structure of `A`
(here: diagonal), because diagonal matrices commute with `A`. It is `Π⁻¹ A Π` for the
permutation `Π` exchanging the two `q` blocks. The proof of the source drops the phases
`e^{iφ_j}` of `prop:similarBNTs` and asserts that the coefficients `μ_{j,q}` force `Π` to fix the
`q` blocks; they do not, since `Θ` may multiply them by a common phase.

**Corrected (false-source, permutation of the q blocks):** the corollary of the source is false
as printed; the permutation must be allowed to act on the `q` blocks. See
`docs/paper-gaps/kmzc17_global_symmetry_q_blocks.tex`.

## Main results

* `LGT.MPS.GlobalSymmCounterexample.invariant` — the global invariance for every length.
* `LGT.MPS.GlobalSymmCounterexample.not_conj_diagonal` — no block-diagonal `X` works.
* `LGT.MPS.GlobalSymmCounterexample.conj_swap` — the exchange of the `q` blocks works.
-/

open Matrix

namespace LGT

namespace MPS

namespace GlobalSymmCounterexample

/-- The single matrix of the tensor, `A = [1] ⊕ [-1]`. -/
def A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]

/-- The matrix product vector at length `N` (one physical level): `tr(A^N)`. -/
def ψ (N : ℕ) : ℂ := (A ^ N).trace

theorem ψ_eq (N : ℕ) : ψ N = 1 + (-1) ^ N := by
  simp [ψ, A, diagonal_pow, trace_diagonal, Fin.sum_univ_two]

/-- **The vectors are invariant under `Θ^{⊗N} = (-1)^N` for every length `N`.** -/
theorem invariant (N : ℕ) : (-1 : ℂ) ^ N * ψ N = ψ N := by
  rw [ψ_eq]
  rcases Nat.even_or_odd N with h | h
  · rw [h.neg_one_pow, one_mul]
  · rw [h.neg_one_pow]
    ring

/-- **No invertible matrix with the block structure of `A` turns `A` into `ΘA = -A`**: for a
diagonal `X`, `X⁻¹ A X = A ≠ -A`. -/
theorem not_conj_diagonal (x : Fin 2 → ℂ) (hx : ∀ i, x i ≠ 0) :
    (diagonal x)⁻¹ * A * diagonal x ≠ -A := by
  intro h
  have hc : A * diagonal x = diagonal x * A := by
    simp only [A, diagonal_mul_diagonal, mul_comm]
  have hdet : IsUnit (diagonal x).det := by
    rw [det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx i)
  rw [mul_assoc, hc, ← mul_assoc, nonsing_inv_mul _ hdet, one_mul] at h
  have h00 := congrFun (congrFun h 0) 0
  simp [A] at h00
  norm_num at h00

/-- **The exchange of the two `q` blocks turns `A` into `-A`.** -/
theorem conj_swap : !![0, 1; 1, 0] * A * !![0, 1; 1, 0] = -A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, vecMul, dotProduct]

end GlobalSymmCounterexample

end MPS

end LGT
