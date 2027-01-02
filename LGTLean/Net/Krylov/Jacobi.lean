/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tridiagonal matrices and their three-term recurrence

Let `tri n l d r` be the real tridiagonal matrix of order `n + 1` with diagonal entries `d i`,
entries `r i` at `(i, i + 1)` and entries `l i` at `(i + 1, i)`. If no `r i` with `i < n` vanishes,
a vector `v` with `tri n l d r *ᵥ v = x • v` is determined by `v 0`: it is `v 0` times the solution
`u` of

  `u 0 = 1`,  `r i * u (i + 1) = (x - d i) * u i - l (i - 1) * u (i - 1)`,

without the last term for `i = 0`, called `solution l d r x`. The entries `l i` may vanish, so
triangular matrices are included. Since the recursion divides only by the `r i`, its solution
depends continuously on all parameters. The application is to a family of matrices that becomes
triangular in a limit, proposed for the problem in arXiv:2407.19181v2, lines 687–691.

## Main definitions

* `ManyBody.ThreeTerm.tri`: the tridiagonal matrix.
* `ManyBody.ThreeTerm.solution`: the solution of the recurrence with value one at the left end.

## Main results

* `ManyBody.ThreeTerm.solution_eq`, `ManyBody.ThreeTerm.solution_eigen`: every eigenvector is a
  multiple of the solution, which is an eigenvector at every eigenvalue.
* `ManyBody.ThreeTerm.continuous_solution`: continuity in the parameters.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.ThreeTerm

variable {n : ℕ} {l d r : ℕ → ℝ} {x : ℝ}

/-- The tridiagonal matrix of order `n + 1` with diagonal `d`, with `l i` at the position
`(i + 1, i)` and `r i` at `(i, i + 1)`. -/
def tri (n : ℕ) (l d r : ℕ → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  .of fun i j ↦ (if i.val = j.val + 1 then l j else 0) +
    (if i = j then d i else 0) + (if j.val = i.val + 1 then r i else 0)

/-- Transposition exchanges the two off-diagonals. -/
theorem tri_transpose (n : ℕ) (l d r : ℕ → ℝ) : (tri n l d r)ᵀ = tri n r d l := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [tri]
  simp [tri, h, Ne.symm h, add_comm]

/-- The action of a tridiagonal matrix on a vector, including the rows at the two ends. -/
theorem tri_mulVec (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (tri n l d r *ᵥ v) i =
      (if h : 0 < i.val then l (i.val - 1) * v ⟨i.val - 1, by omega⟩ else 0) + d i * v i +
      (if h : i.val < n then r i * v ⟨i.val + 1, by omega⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct, tri, Matrix.of_apply, add_mul, ite_mul, zero_mul,
    sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  congr 1
  · congr 1
    split
    · rename_i h
      rw [sum_eq_single (⟨i.val - 1, by omega⟩ : Fin (n + 1))]
      · simp [Nat.sub_add_cancel h]
      · intro j _ hj
        exact ite_eq_right (by intro h'; apply hj; ext; simp; omega)
      · simp
    · apply sum_eq_zero
      exact fun _ _ ↦ ite_eq_right (by omega)
  · split
    · rw [sum_eq_single (⟨i.val + 1, by omega⟩ : Fin (n + 1))]
      · simp
      · intro j _ hj
        exact ite_eq_right (by intro h'; exact hj (Fin.ext h'))
      · simp
    · apply sum_eq_zero
      exact fun _ _ ↦ ite_eq_right (by omega)

/-- The solution `u` of the three-term recurrence `l (i-1) u (i-1) + d i u i + r i u (i+1) = x u i`
with `u 0 = 1`. -/
def solution (l d r : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => ((x - d i) * solution l d r x i -
      (if 0 < i then l (i - 1) * solution l d r x (i - 1) else 0)) / r i
termination_by i => i

/-- If no `r i`, `i < n`, vanishes, an eigenvector `v` at `x` is `v 0` times the solution of the
recurrence. -/
theorem solution_eq (hr : ∀ i < n, r i ≠ 0) {v : Fin (n + 1) → ℝ}
    (hv : tri n l d r *ᵥ v = x • v) (i : Fin (n + 1)) :
    v i = solution l d r x i * v 0 := by
  obtain ⟨i, hi⟩ := i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp [solution]
    | succ i =>
      have e := congrFun hv (⟨i, by omega⟩ : Fin (n + 1))
      rw [tri_mulVec, dite_eq_left (show i < n by omega), Pi.smul_apply, smul_eq_mul] at e
      rw [solution, div_mul_eq_mul_div, eq_div_iff (hr i (by omega))]
      rw [ih i (by omega) (by omega)] at e
      by_cases h : 0 < i
      · rw [dite_eq_left h, ih (i - 1) (by omega) (by omega)] at e
        rw [ite_eq_left h]
        linear_combination e
      · rw [dite_eq_right h] at e
        rw [ite_eq_right h]
        linear_combination e

/-- If no `r i`, `i < n`, vanishes, the first coordinate of a nonzero eigenvector is nonzero. -/
theorem first_ne_zero (hr : ∀ i < n, r i ≠ 0) {v : Fin (n + 1) → ℝ}
    (hv : tri n l d r *ᵥ v = x • v) (hne : v ≠ 0) : v 0 ≠ 0 := by
  intro h
  apply hne
  funext i
  rw [solution_eq hr hv i, h, mul_zero, Pi.zero_apply]

/-- If `x` is an eigenvalue of `tri n l d r` and no `r i`, `i < n`, vanishes, the solution of the
recurrence is an eigenvector at `x`. -/
theorem solution_eigen (hr : ∀ i < n, r i ≠ 0) {v : Fin (n + 1) → ℝ}
    (hv : tri n l d r *ᵥ v = x • v) (hne : v ≠ 0) :
    tri n l d r *ᵥ (fun i : Fin (n + 1) ↦ solution l d r x i) =
      x • (fun i : Fin (n + 1) ↦ solution l d r x i) := by
  have he : (fun i : Fin (n + 1) ↦ solution l d r x i) = (v 0)⁻¹ • v := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, solution_eq hr hv i, mul_comm _ (v 0),
      inv_mul_cancel_left₀ (first_ne_zero hr hv hne)]
  rw [he, mulVec_smul, hv, smul_comm]

/-- If the entries `l i`, `d i`, `r i` and the parameter `x` depend continuously on `s`, and no
`r i` with `i < n` vanishes, the solution at each site `i ≤ n` is continuous in `s`. -/
theorem continuous_solution {α : Type*} [TopologicalSpace α]
    {l d r : α → ℕ → ℝ} {x : α → ℝ}
    (hl : ∀ i, Continuous fun s ↦ l s i) (hd : ∀ i, Continuous fun s ↦ d s i)
    (hc : ∀ i, Continuous fun s ↦ r s i) (hr : ∀ s i, i < n → r s i ≠ 0)
    (hx : Continuous x) {i : ℕ} (hi : i ≤ n) :
    Continuous (fun s ↦ solution (l s) (d s) (r s) (x s) i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp only [solution]; exact continuous_const
    | succ i =>
      have ha := (hx.sub (hd i)).mul (ih i (by omega) (by omega))
      by_cases h : 0 < i
      · simp only [solution, ite_eq_left h]
        exact (ha.sub ((hl (i - 1)).mul (ih (i - 1) (by omega) (by omega)))).div
          (hc i) (fun s ↦ hr s i hi)
      · simp only [solution, ite_eq_right h, sub_zero]
        exact ha.div (hc i) (fun s ↦ hr s i hi)

end ManyBody.ThreeTerm
