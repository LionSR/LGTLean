/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.LocalSigns

/-!
# A matrix with row sums one on the quotient by the constant vectors

Let `A` be a real matrix on `n + 1` consecutive sites with `A 1 = 1`, where `1` is the constant
vector. It acts on the quotient by the constant vectors. The differences `(δ x) i = x (i+1) - x i`
of neighbouring values are coordinates on this quotient, and the matrix of the action in these
coordinates is the `n × n` matrix `derivative A`, with

  `derivative A (δ x) = δ (A x)`.

Differences keep the order of the sites, so a matrix with entries near the diagonal is mapped to
one of the same kind. If `A 1 = 1`, then `derivative (A B) = derivative A * derivative B`.

## Main definitions

* `ManyBody.InversePositive.delta`: differences of neighbouring values.
* `ManyBody.InversePositive.primitive`: the vector with given differences and first value zero.
* `ManyBody.InversePositive.derivative`: the matrix on the quotient.

## Main results

* `ManyBody.InversePositive.derivative_delta`, `ManyBody.InversePositive.derivative_mul`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x : Fin (n + 1) → ℝ} {y : Fin n → ℝ} {r : ℝ}

/-- The differences `x (i+1) - x i` of neighbouring values. -/
def delta (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := x i.succ - x i.castSucc
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp [mul_sub]

theorem delta_apply (i : Fin n) : delta n x i = x i.succ - x i.castSucc := rfl

/-- Constant vectors have zero differences. -/
theorem delta_one : delta n 1 = 0 := by
  ext i
  simp [delta_apply]

/-- A vector with zero differences is constant. -/
theorem delta_eq_zero (h : delta n x = 0) : x = x 0 • (1 : Fin (n + 1) → ℝ) := by
  funext i
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact (sub_eq_zero.mp (congrFun h i)).trans ih

/-- The vector that is zero up to the site `j` and one after it. Its only nonzero difference is
that from `j` to `j + 1`. -/
def step (j : Fin n) (k : Fin (n + 1)) : ℝ := if j.val < k.val then 1 else 0

/-- The differences of `step j` are the `j`th unit vector. -/
theorem delta_step (i j : Fin n) :
    delta n (step j) i = if j = i then 1 else 0 := by
  simp only [delta_apply, step, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | omega | ring

/-- The vector with differences `y` and first value zero. -/
def primitive (y : Fin n → ℝ) := ∑ j : Fin n, y j • step j

/-- The vector `primitive y` has the differences `y`. -/
theorem delta_primitive (y : Fin n → ℝ) : delta n (primitive y) = y := by
  ext i
  simp [primitive, map_sum, Finset.sum_apply, delta_step]

/-- The matrix whose column `j` contains the differences of `A (step j)`. If `A` has row sums one,
this is the action of `A` on differences. -/
def derivative (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ delta n (A *ᵥ step j) i

/-- The matrix `derivative A` maps `y` to the differences of `A (primitive y)`. -/
theorem derivative_mulVec (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (y : Fin n → ℝ) :
    derivative A *ᵥ y = delta n (A *ᵥ primitive y) := by
  funext i
  simp only [primitive, mulVec_sum, mulVec_smul, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, derivative, Matrix.of_apply]
  exact sum_congr rfl fun j _ ↦ mul_comm _ _

/-- If `A` has row sums one, `derivative A` maps the differences of `x` to those of `A x`. -/
theorem derivative_delta (h : A *ᵥ 1 = 1) (x : Fin (n + 1) → ℝ) :
    derivative A *ᵥ delta n x = delta n (A *ᵥ x) := by
  have hc := delta_eq_zero (x := primitive (delta n x) - x) (by rw [map_sub, delta_primitive,
    sub_self])
  rw [derivative_mulVec, ← sub_eq_zero, ← map_sub, ← mulVec_sub, hc, mulVec_smul, h, map_smul,
    delta_one, smul_zero]

/-- If `A` has row sums one, `derivative (A * B) = derivative A * derivative B`. -/
theorem derivative_mul (hA : A *ᵥ 1 = 1) : derivative (A * B) = derivative A * derivative B := by
  ext i j
  rw [derivative, Matrix.of_apply, ← mulVec_mulVec, ← derivative_delta hA]
  rfl

end ManyBody.InversePositive

end
