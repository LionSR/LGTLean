/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.Product
import Mathlib.Tactic.FieldSimp

/-!
# A local criterion for preserving the signs under differencing

The criterion compares a two-step jump with two successive nearest
jumps in different factors. It is unchanged by positive diagonal
rescaling of the input, intermediate and output coordinates.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}

/-- A five-diagonal Z-matrix with strict nearest entries. -/
structure FiveZ (A : Matrix (Fin n) (Fin n) ℝ) : Prop where
  off : ∀ i j, i ≠ j → A i j ≤ 0
  edge : ∀ i j : Fin n, i.val + 1 = j.val ∨ j.val + 1 = i.val → A i j < 0
  far : ∀ i j : Fin n, i.val + 2 < j.val ∨ j.val + 2 < i.val → A i j = 0

theorem FiveZ.connected (h : FiveZ A) : ConnectedZ A := connectedZ_fin h.off h.edge

/-- A directed run of three consecutive indices, in either direction. -/
def Run (i j k : Fin n) :=
  (i.val + 1 = j.val ∧ j.val + 1 = k.val) ∨ (k.val + 1 = j.val ∧ j.val + 1 = i.val)

/-- The contribution via the intermediate site dominates the direct one. -/
def Cross (A B : Matrix (Fin n) (Fin n) ℝ) :=
  ∀ i j k, Run i j k → 0 < A i j * B j k + A i i * B i k

variable {v w : Fin n → ℝ} {a b : ℝ}

/-- Divide the output and input basis vectors by their respective
reference scales. -/
def normalize (A : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (v w : Fin n → ℝ) :=
  Matrix.of fun i j ↦ A i j * w j / (a * v i)

theorem FiveZ.normalize (h : FiveZ A) (ha : 0 < a)
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) :
    FiveZ (InversePositive.normalize A a v w) := by
  constructor
  · exact fun i j he ↦ div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (h.off i j he) (hw j).le) (mul_pos ha (hv i)).le
  · exact fun i j he ↦ div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (h.edge i j he) (hw j)) (mul_pos ha (hv i))
  · intro i j he
    simp [InversePositive.normalize, h.far i j he]

theorem Cross.normalize (h : Cross A B) (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) :
    Cross (InversePositive.normalize A a v w) (InversePositive.normalize B b w v) := by
  intro i j k hr
  have he := h i j k hr
  have hp : 0 < (A i j * B j k + A i i * B i k) * v k / (a * b * v i) :=
    div_pos (mul_pos he (hv k)) (mul_pos (mul_pos ha hb) (hv i))
  apply hp.trans_eq
  simp only [InversePositive.normalize, Matrix.of_apply]
  have hi := (hw i).ne'
  have hj := (hw j).ne'
  field_simp

theorem normalize_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (v w x : Fin n → ℝ) (i) :
    (normalize A a v w *ᵥ x) i = (A *ᵥ (w * x)) i / (a * v i) := by
  simp only [mulVec, dotProduct, normalize, Matrix.of_apply, Pi.mul_apply,
    div_eq_mul_inv, Finset.sum_mul]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem normalize_one (he : A *ᵥ w = a • v) (ha : 0 < a) (hv : ∀ i, 0 < v i) :
    normalize A a v w *ᵥ 1 = 1 := by
  funext i
  rw [normalize_mulVec, mul_one, he, Pi.smul_apply, smul_eq_mul, div_self (mul_pos ha (hv i)).ne']
  rfl

end ManyBody.InversePositive

end
