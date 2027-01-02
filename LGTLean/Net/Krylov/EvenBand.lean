/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.Krylov.Shooting

/-!
# The determinant formula for band matrices of even bandwidth

For an `n × n` matrix `M` with `n = m + w`, moving the first `w` columns to the end is a
permutation of sign `(-1) ^ (m * w)`. If `w` is even and positive this sign is one, so that the
formula `IsBand.det_shoot` reads

  `det M = (∏ i < m, M i (i + w)) * det (shoot h M d)`.

Here `IsBand w M d` says that `M` has bandwidth `w` and units on its outermost upper diagonal, with
inverses `d`; `rows` and `columns` are the two splittings of the index set; and `shoot h M d` is
the `w × w` matrix of residuals of the last `w` equations after solving the first `m` by forward
substitution.

## Main results

* `ManyBody.Band.rotationSign_even`: the sign is one for even `w > 0`.
* `ManyBody.Band.IsBand.det_shoot_even`: the formula without sign.
-/

open Matrix Finset
noncomputable section

namespace ManyBody.Band

variable {R : Type*} [CommRing R] {m n w b : ℕ}

theorem rows_inr (h : n = m + w) (i : Fin w) :
    (rows h (.inr i)).val = m + i.val := rfl

theorem columns_inr (h : n = m + w) (i : Fin w) :
    (columns h (.inr i)).val = i.val := rfl

/-- Moving an even number `w > 0` of columns to the end is an even permutation. -/
theorem rotationSign_even (h : n = m + w) (hw : 0 < w) (he : Even w) :
    rotationSign h = 1 := by
  obtain ⟨k, rfl⟩ := he
  let _ : NeZero n := ⟨by omega⟩
  let t : Fin n := ⟨k, by omega⟩
  let σ := Equiv.addRight t
  have hc : columns h = (rows h).trans (σ.trans σ) := by
    ext i
    change (columns h i).val = (rows h i + t + t).val
    rw [add_assoc, Fin.val_add, Fin.val_add, Nat.add_mod_mod]
    change _ = ((rows h i).val + (k + k)) % n
    cases i with
    | inl i =>
      rw [rows_inl, columns_inl, Nat.mod_eq_of_lt (by omega)]
      omega
    | inr i =>
      rw [rows_inr, columns_inr, show m + i.val + (k + k) = i.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [rotationSign, hc, Equiv.Perm.sign_trans_trans_symm, Equiv.Perm.sign_trans,
    Int.units_mul_self]

/-- For even `w > 0`, the determinant of a matrix of bandwidth `w` with units on the outermost
upper diagonal is the product of these units times the determinant of the `w × w` residual
matrix. -/
theorem IsBand.det_shoot_even {M : Matrix (Fin n) (Fin n) R} {d : Fin n → Fin n → R}
    (hM : IsBand w M d) (h : n = m + w) (hw : 0 < w) (he : Even w) :
    M.det = (∏ i : Fin m, M (rows h (.inl i)) (columns h (.inl i))) * (shoot h M d).det := by
  simpa [rotationSign_even h hw he] using hM.det_shoot h

end ManyBody.Band

end
