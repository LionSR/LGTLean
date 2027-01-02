/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.Product
import Mathlib.Tactic.FieldSimp

/-!
# Five-diagonal Z-matrices and a comparison of their off-diagonal entries

`FiveZ A` says that the real `n × n` matrix `A` has nonpositive off-diagonal entries, negative
entries at distance one from the diagonal, and zero entries at distance more than two. For two such
matrices consider the condition `Cross A B`:

  `0 < A i j * B j k + A i i * B i k`

for three consecutive indices `i, j, k` in increasing or decreasing order. The first term is
positive, and the second is the product of a diagonal entry with the entry `B i k ≤ 0` at distance
two; so the condition bounds the entries of `B` at distance two by products of entries at distance
one. It is used to show that a passage to differences preserves the sign pattern.

Both conditions are invariant under positive rescalings of the bases,
`normalize A a v w = (A i j * w j / (a * v i))`, where the scale `w` between the two factors is the
same. If `A w = a v`, the rescaled matrix has row sums one.

## Main definitions

* `ManyBody.InversePositive.FiveZ`, `ManyBody.InversePositive.Cross`,
  `ManyBody.InversePositive.normalize`.

## Main results

* `ManyBody.InversePositive.FiveZ.normalize`, `ManyBody.InversePositive.Cross.normalize`:
  invariance under rescaling.
* `ManyBody.InversePositive.normalize_one`: row sums of the rescaled matrix.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}

/-- A matrix with nonpositive off-diagonal entries, negative entries at distance one from the
diagonal, and zero entries at distance more than two. -/
structure FiveZ (A : Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- The off-diagonal entries are nonpositive. -/
  off : ∀ i j, i ≠ j → A i j ≤ 0
  /-- The entries at distance one from the diagonal are negative. -/
  edge : ∀ i j : Fin n, i.val + 1 = j.val ∨ j.val + 1 = i.val → A i j < 0
  /-- The entries at distance more than two from the diagonal vanish. -/
  far : ∀ i j : Fin n, i.val + 2 < j.val ∨ j.val + 2 < i.val → A i j = 0

/-- A five-diagonal Z-matrix with negative entries at distance one from the diagonal is
irreducible. -/
theorem FiveZ.connected (h : FiveZ A) : ConnectedZ A := connectedZ_fin h.off h.edge

/-- The indices `i, j, k` are consecutive, in increasing or in decreasing order. -/
def Run (i j k : Fin n) :=
  (i.val + 1 = j.val ∧ j.val + 1 = k.val) ∨ (k.val + 1 = j.val ∧ j.val + 1 = i.val)

/-- For three consecutive indices `i, j, k`, in either order, `0 < A i j * B j k + A i i * B i k`.
If `A i i ≥ 0` and `B i k ≤ 0`, this says that the term of `(A B) i k` passing through `j` is larger
than the absolute value of the one with the diagonal entry of `A`. -/
def Cross (A B : Matrix (Fin n) (Fin n) ℝ) :=
  ∀ i j k, Run i j k → 0 < A i j * B j k + A i i * B i k

variable {v w : Fin n → ℝ} {a b : ℝ}

/-- The matrix `A` in rescaled bases: `A i j * w j / (a * v i)`. -/
def normalize (A : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (v w : Fin n → ℝ) :=
  Matrix.of fun i j ↦ A i j * w j / (a * v i)

/-- Rescaling by positive vectors and a positive number preserves the sign pattern `FiveZ`. -/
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

/-- The condition `Cross` is preserved if the output of `B` and the input of `A` are rescaled by
the same positive vector. -/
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

/-- The action of the rescaled matrix on a vector. -/
theorem normalize_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (v w x : Fin n → ℝ) (i) :
    (normalize A a v w *ᵥ x) i = (A *ᵥ (w * x)) i / (a * v i) := by
  simp only [mulVec, dotProduct, normalize, Matrix.of_apply, Pi.mul_apply,
    div_eq_mul_inv, Finset.sum_mul]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- If `A w = a v`, the rescaled matrix has row sums one. -/
theorem normalize_one (he : A *ᵥ w = a • v) (ha : 0 < a) (hv : ∀ i, 0 < v i) :
    normalize A a v w *ᵥ 1 = 1 := by
  funext i
  rw [normalize_mulVec, mul_one, he, Pi.smul_apply, smul_eq_mul, div_self (mul_pos ha (hv i)).ne']
  rfl

end ManyBody.InversePositive

end
