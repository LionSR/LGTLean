/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Pentadiagonal.Cone
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# A criterion for simple eigenvalues of a product of two five-diagonal matrices

Let `P false` and `P true` be the coefficients of two real five-diagonal matrices
`A = operator n (P false)` and `B = operator n (P true)` of order `n + 1`, and let `μ > 0`. Suppose
that they satisfy the inequalities `Certificate n μ k P` for some position `0 ≤ k < n`: the
off-diagonal entries are nonpositive, the row sums are positive, the diagonal entries in the rows up
to `k` are smaller than `μ / 12` if `k ≠ 0`, and polynomial inequalities between the coefficients of
consecutive rows hold (`Bounds`). Then the eigenspace of `B A` at `μ²` has dimension at most one. No
symmetry of the matrices is assumed.

If `B A x = μ² x`, put `y = -μ⁻¹ A x`; then `A x + μ y = 0` and `B y + μ x = 0`. A nonzero pair of
sequences satisfying both equations cannot have equal values at `k`. Hence the linear functional
`x ↦ μ x k + (A x) k`, which on the eigenspace is `μ (x k - y k)`, is injective there.

The problem motivating the criterion is arXiv:2407.19181v2, lines 883–885. The result here concerns
two abstract real matrices. Applying it to the seventh Casimir requires a factorisation and bounds
on the coefficients.

## Main results

* `ManyBody.Pentadiagonal.Certificate.zero_of_eq`: coupled solutions with equal values at `k`
  vanish.
* `ManyBody.Pentadiagonal.Certificate.finrank_eigenspace_le_one`: the criterion.
-/

open Module

noncomputable section

namespace ManyBody.Pentadiagonal

variable {n : ℕ} {k : ℤ} {μ : ℝ} {P : Bool → Rows} {v : Pair n} {x : Seq n}

private theorem zero_of_nonneg (c : Certificate n μ k P)
    (h : ∀ b, operator n (P b) (v b) + μ • v (!b) = 0)
    (he : entry n k (v false) = entry n k (v true)) (hp : 0 ≤ entry n k (v false)) : v = 0 := by
  have hr (b : Bool) (i : ℤ) (hi : 0 ≤ i) (hin : i ≤ n) :
      Holds (P b) μ 1 (extend v b) (extend v (!b)) i := by
    apply (rowMap_eq _ _).mp
    let j : Fin (n + 1) := ⟨i.toNat, by omega⟩
    rw [show i = (j : ℤ) by unfold j; simp [hi], entry_fin]
    exact congrFun (h b) j
  have hs : Coupled n μ 1 k P (extend v) :=
    ⟨fun b ↦ ⟨fun i hi ↦ entry_left _ hi, fun i hi hin ↦ hr b i hi hin.le⟩, he⟩
  exact hs.eq_zero_of_last c hp (hr false n (by omega) le_rfl)

/-- Under the inequalities `Certificate n μ k P`, two sequences that satisfy both coupled equations
in all rows and have equal values at `k` vanish. -/
theorem Certificate.zero_of_eq (c : Certificate n μ k P)
    (h : ∀ b, operator n (P b) (v b) + μ • v (!b) = 0)
    (he : entry n k (v false) = entry n k (v true)) : v = 0 := by
  rcases le_total 0 (entry n k (v false)) with hp | hp
  · exact zero_of_nonneg c h he hp
  apply neg_eq_zero.mp
  apply zero_of_nonneg c
  · intro b
    simp only [Pi.neg_apply, map_neg, smul_neg, ← neg_add, h b, neg_zero]
  · simp [he]
  · simpa

/-- The linear functional `x ↦ μ x k + (A x) k`, with `A = operator n (P false)`. On an eigenvector
it is `μ` times the difference of the values at `k` of the two coupled sequences. -/
def testFunctional (n : ℕ) (μ : ℝ) (k : ℤ) (P : Bool → Rows) : Seq n →ₗ[ℝ] ℝ :=
  μ • entry n k + (entry n k).comp (operator n (P false))

/-- An eigenvector of the product at `μ²` on which the test functional vanishes is zero. -/
theorem Certificate.eq_zero_of_test (c : Certificate n μ k P)
    (h : operator n (P true) (operator n (P false) x) = μ ^ 2 • x)
    (ht : testFunctional n μ k P x = 0) : x = 0 := by
  let v : Pair n := fun b ↦ if b then -μ⁻¹ • operator n (P false) x else x
  have hp := c.pos.ne'
  have hv : ∀ b, operator n (P b) (v b) + μ • v (!b) = 0 := by
    intro b
    cases b
    · simp [v, smul_smul, hp]
    · simp [v, h, smul_smul, sq, hp]
  have he : entry n k (v false) = entry n k (v true) := by
    change μ * entry n k x + entry n k (operator n (P false) x) = 0 at ht
    simp only [v, Bool.false_eq_true, ↓reduceIte, map_smul, smul_eq_mul]
    apply mul_left_cancel₀ hp
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hp]
    linarith only [ht]
  exact congrFun (c.zero_of_eq hv he) false

/-- Under the local inequalities in `Certificate`, the eigenspace at `μ²`
of the product of the two operators has dimension at most one. -/
theorem Certificate.finrank_eigenspace_le_one (c : Certificate n μ k P) :
    finrank ℝ (End.eigenspace (operator n (P true) * operator n (P false)) (μ ^ 2)) ≤ 1 := by
  let E := End.eigenspace (operator n (P true) * operator n (P false)) (μ ^ 2)
  let f := (testFunctional n μ k P).comp E.subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    exact Subtype.ext (c.eq_zero_of_test (End.mem_eigenspace_iff.mp w.property) hw)
  simpa [E] using LinearMap.finrank_le_finrank_of_injective hf

end ManyBody.Pentadiagonal
