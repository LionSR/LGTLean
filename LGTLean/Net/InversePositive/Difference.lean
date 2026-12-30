/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.LocalSigns

/-!
# Removing the constant mode by a first difference

A basis-free quotient would discard the order of the sites. Here the
coordinates on the quotient are consecutive differences. This retains
the bandwidth and permits another application of a maximum principle.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x : Fin (n + 1) → ℝ} {y : Fin n → ℝ} {r : ℝ}

/-- Consecutive differences, with one fewer coordinate. -/
def delta (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := x i.succ - x i.castSucc
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp [mul_sub]

theorem delta_apply (i : Fin n) : delta n x i = x i.succ - x i.castSucc := rfl

theorem delta_one : delta n 1 = 0 := by
  ext i
  simp [delta_apply]

theorem delta_eq_zero (h : delta n x = 0) : x = x 0 • (1 : Fin (n + 1) → ℝ) := by
  funext i
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact (sub_eq_zero.mp (congrFun h i)).trans ih

/-- A convenient right inverse to differencing. -/
def step (j : Fin n) (k : Fin (n + 1)) : ℝ := if j.val < k.val then 1 else 0

theorem delta_step (i j : Fin n) :
    delta n (step j) i = if j = i then 1 else 0 := by
  simp only [delta_apply, step, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | omega | ring

def primitive (y : Fin n → ℝ) := ∑ j : Fin n, y j • step j

theorem delta_primitive (y : Fin n → ℝ) : delta n (primitive y) = y := by
  ext i
  simp [primitive, map_sum, Finset.sum_apply, delta_step]

/-- Matrix on the quotient by the constants, in difference coordinates. -/
def derivative (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ delta n (A *ᵥ step j) i

theorem derivative_mulVec (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (y : Fin n → ℝ) :
    derivative A *ᵥ y = delta n (A *ᵥ primitive y) := by
  funext i
  simp only [primitive, mulVec_sum, mulVec_smul, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, derivative, Matrix.of_apply]
  exact sum_congr rfl fun j _ ↦ mul_comm _ _

theorem derivative_delta (h : A *ᵥ 1 = 1) (x : Fin (n + 1) → ℝ) :
    derivative A *ᵥ delta n x = delta n (A *ᵥ x) := by
  have hc := delta_eq_zero (x := primitive (delta n x) - x) (by rw [map_sub, delta_primitive,
    sub_self])
  rw [derivative_mulVec, ← sub_eq_zero, ← map_sub, ← mulVec_sub, hc, mulVec_smul, h, map_smul,
    delta_one, smul_zero]

theorem derivative_mul (hA : A *ᵥ 1 = 1) : derivative (A * B) = derivative A * derivative B := by
  ext i j
  rw [derivative, Matrix.of_apply, ← mulVec_mulVec, ← derivative_delta hA]
  rfl

end ManyBody.InversePositive

end
