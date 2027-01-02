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
# A continuous choice of solutions of a three-term recurrence

Index an off-diagonal entry by the smaller of its two indices. Starting the
recurrence at one gives a continuous eigenvector whenever the upper band
does not vanish. The lower band is allowed to vanish, including at the
diagonal limit of the cubic proposed for the problem in
arXiv:2407.19181v2, lines 687–691.

This interface is being tested on the cubic multiplicity spaces. Move it to
QICLean with the results about continuous paths of Jacobi matrices.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.ThreeTerm

variable {n : ℕ} {l d r : ℕ → ℝ} {x : ℝ}

/-- The entries between sites `i` and `i+1` are `l i` below and `r i` above the diagonal. -/
def tri (n : ℕ) (l d r : ℕ → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  .of fun i j ↦ (if i.val = j.val + 1 then l j else 0) +
    (if i = j then d i else 0) + (if j.val = i.val + 1 then r i else 0)

theorem tri_transpose (n : ℕ) (l d r : ℕ → ℝ) : (tri n l d r)ᵀ = tri n r d l := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [tri]
  simp [tri, h, Ne.symm h, add_comm]

/-- Row formula, including both endpoints. -/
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

/-- The solution with value one at the left endpoint. -/
def solution (l d r : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => ((x - d i) * solution l d r x i -
      (if 0 < i then l (i - 1) * solution l d r x (i - 1) else 0)) / r i
termination_by i => i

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

theorem first_ne_zero (hr : ∀ i < n, r i ≠ 0) {v : Fin (n + 1) → ℝ}
    (hv : tri n l d r *ᵥ v = x • v) (hne : v ≠ 0) : v 0 ≠ 0 := by
  intro h
  apply hne
  funext i
  rw [solution_eq hr hv i, h, mul_zero, Pi.zero_apply]

/-- The recurrence gives an eigenvector at every eigenvalue. -/
theorem solution_eigen (hr : ∀ i < n, r i ≠ 0) {v : Fin (n + 1) → ℝ}
    (hv : tri n l d r *ᵥ v = x • v) (hne : v ≠ 0) :
    tri n l d r *ᵥ (fun i : Fin (n + 1) ↦ solution l d r x i) =
      x • (fun i : Fin (n + 1) ↦ solution l d r x i) := by
  have he : (fun i : Fin (n + 1) ↦ solution l d r x i) = (v 0)⁻¹ • v := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, solution_eq hr hv i, mul_comm _ (v 0),
      inv_mul_cancel_left₀ (first_ne_zero hr hv hne)]
  rw [he, mulVec_smul, hv, smul_comm]

/-- Continuity uses only the entries up to the desired position. -/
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
