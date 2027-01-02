/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.Jacobi
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Testing a finite matrix on functions of one real variable

To a matrix with labelled rows and columns associate the action of its
transpose on functions of the row label. This lets one calculate products
on a chain by formal differences without extending the chain at either end.
The coefficients of any steps out of the interval must vanish.

The application is to the double commutator of arXiv:2110.03521v1,
equation (51b), in the missing-label problem.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.ThreeTerm

/-- Starting point `p`, unit step, and `n + 1` sites. -/
def grid (n : ℕ) (p : ℝ) (i : Fin (n + 1)) : ℝ := p + i.val

theorem grid_injective (n : ℕ) (p : ℝ) : Function.Injective (grid n p) := by
  intro i j h
  exact Fin.ext (Nat.cast_injective (add_left_cancel h : (i.val : ℝ) = j.val))

abbrev Test := ℝ → ℝ

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} {c : τ → ℝ}
    {M M' : Matrix ι κ ℝ} {N : Matrix κ τ ℝ} {F G : Test → Test}

/-- The operator on test functions agrees with the transpose on the grid. -/
def Acts (a : ι → ℝ) (b : κ → ℝ) (M : Matrix ι κ ℝ) (F : Test → Test) : Prop :=
  ∀ (z : Test) j, ∑ i, M i j * z (a i) = F z (b j)

omit [Fintype κ] in
theorem Acts.ext (h : Acts a b M F) (h' : Acts a b M' G) (ha : Function.Injective a)
    (he : ∀ z x, F z x = G z x) : M = M' := by
  classical
  ext i j
  let z : Test := fun x ↦ if x = a i then 1 else 0
  have eq := (h z j).trans ((he _ _).trans (h' z j).symm)
  have e (k : ι) : z (a k) = if k = i then 1 else 0 := by simp [z, ha.eq_iff]
  simpa [e] using eq

omit [Fintype κ] in
theorem Acts.congr (h : Acts a b M F) (he : ∀ z x, F z x = G z x) : Acts a b M G :=
  fun z j ↦ (h z j).trans (he z (b j))

omit [Fintype κ] in
theorem Acts.add (h : Acts a b M F) (h' : Acts a b M' G) :
    Acts a b (M + M') (fun z x ↦ F z x + G z x) := by
  intro z j
  simp only [Matrix.add_apply, add_mul, sum_add_distrib, h z j, h' z j]

omit [Fintype κ] in
theorem Acts.sub (h : Acts a b M F) (h' : Acts a b M' G) :
    Acts a b (M - M') (fun z x ↦ F z x - G z x) := by
  intro z j
  simp only [Matrix.sub_apply, sub_mul, sum_sub_distrib, h z j, h' z j]

omit [Fintype κ] in
theorem Acts.smul (h : Acts a b M F) (r : ℝ) :
    Acts a b (r • M) (fun z x ↦ r * F z x) := by
  intro z j
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, h z j]

theorem Acts.mul (h : Acts a b M F) (h' : Acts b c N G) :
    Acts a c (M * N) (fun z ↦ G (F z)) := by
  intro z j
  change _ = G (F z) (c j)
  rw [← h' (F z) j]
  simp only [Matrix.mul_apply, sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← h z i, mul_sum]
  exact sum_congr rfl fun k _ ↦ by ring

theorem acts_one [DecidableEq ι] (a : ι → ℝ) : Acts a a 1 (fun z ↦ z) := by
  intro z j
  simp [Matrix.one_apply]

theorem acts_diagonal [DecidableEq ι] (a : ι → ℝ) (f : Test) :
    Acts a a (diagonal (fun i ↦ f (a i))) (fun z x ↦ f x * z x) := by
  intro z j
  simp [diagonal_apply]

theorem acts_tri (n : ℕ) (p : ℝ) (l d r : Test)
    (hl : l (p + n) = 0) (hr : r p = 0) :
    Acts (grid n p) (grid n p)
      (tri n (fun i ↦ l (p + i)) (fun i ↦ d (p + i)) (fun i ↦ r (p + i + 1)))
      (fun z x ↦ r x * z (x - 1) + d x * z x + l x * z (x + 1)) := by
  intro z j
  let v := fun i : Fin (n + 1) ↦ z (grid n p i)
  change ((tri n (fun i ↦ l (p + i)) (fun i ↦ d (p + i))
    (fun i ↦ r (p + i + 1)))ᵀ *ᵥ v) j = _
  rw [tri_transpose, tri_mulVec]
  simp only [v, grid]
  congr 1
  · congr 1
    split
    · rename_i h
      rw [Nat.cast_sub h, Nat.cast_one, ← add_sub_assoc, sub_add_cancel]
    · rename_i h
      simp [show j.val = 0 by omega, hr]
  · split
    · rw [Nat.cast_add_one, add_assoc]
    · rename_i h
      simp [show j.val = n by omega, hl]

end ManyBody.ThreeTerm
