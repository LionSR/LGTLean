/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.DifferenceSigns

/-!
# Four sites suffice for a second reduction

The three-edge comparison is homogeneous under diagonal normalization.
It ensures that the two-edge condition passes to the quotient.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}

/-- Four consecutive sites in either order. -/
def Path (i j k l : Fin n) :=
  (i.val + 1 = j.val ∧ j.val + 1 = k.val ∧ k.val + 1 = l.val) ∨
  (l.val + 1 = k.val ∧ k.val + 1 = j.val ∧ j.val + 1 = i.val)

/-- An inequality between paths through alternating factors. It compares
the route consisting of three nearest steps with the three ways of
using a diagonal entry, a nearest step and a two-step jump. -/
def LongCross (A B : Matrix (Fin n) (Fin n) ℝ) :=
  ∀ i j k l, Path i j k l →
    B i i * (A i k * B k l + A i j * B j l) <
      (A j k * B k l + A j j * B j l) * (-B i j)

theorem LongCross.normalize (h : LongCross A B) {v w : Fin n → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) :
    LongCross (InversePositive.normalize A a v w) (InversePositive.normalize B b w v) := by
  intro i j k l hpath
  have hm := h i j k l hpath
  have hd := mul_pos (mul_pos (mul_pos ha hb) hb) (hw i)
  apply sub_pos.mp
  apply (div_pos (mul_pos (sub_pos.mpr hm) (hv l)) hd).trans_eq
  simp only [InversePositive.normalize, Matrix.of_apply]
  have hi := (hv i).ne'
  have hj := (hv j).ne'
  have hwj := (hw j).ne'
  have hwk := (hw k).ne'
  field_simp

theorem LongCross.step (h : LongCross A B) (hA : FiveZ A) (hB : FiveZ B)
    (h₂ : B *ᵥ 1 = 1) (i j k l : Fin n) (hp : Path i j k l) :
    0 < (A j k - A i k) * B k l + (A j j - A i j) * B j l := by
  have he := h i j k l hp
  unfold Path at hp
  have hn : 0 ≤ A i k * B k l + A i j * B j l :=
    add_nonneg (mul_nonneg_of_nonpos_of_nonpos (hA.off _ _ (by omega)) (hB.off _ _ (by omega)))
      (mul_nonneg_of_nonpos_of_nonpos (hA.off _ _ (by omega)) (hB.off _ _ (by omega)))
  have hd := hB.diag_add h₂ i j (by omega)
  have ht := mul_le_mul_of_nonneg_right (show -B i j ≤ B i i by linarith) hn
  have h₃ := neg_pos.mpr (hB.edge i j (by omega))
  apply pos_of_mul_pos_left _ h₃.le
  linarith only [ht, he]

end ManyBody.InversePositive

end
