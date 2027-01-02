/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.Krylov.Shooting

/-!
# Moving an even number of columns preserves the sign

The column permutation for even bandwidth is a square. For a shifted matrix
the outer pivots are independent of the spectral parameter, so this gives
a determinant formula without a sign or any division by the parameter.
This specialization can move to QICLean with the band solver.
-/

open Matrix Finset
noncomputable section

namespace ManyBody.Band

variable {R : Type*} [CommRing R] {m n w b : ℕ}

theorem rows_inr (h : n = m + w) (i : Fin w) :
    (rows h (.inr i)).val = m + i.val := rfl

theorem columns_inr (h : n = m + w) (i : Fin w) :
    (columns h (.inr i)).val = i.val := rfl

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

theorem IsBand.det_shoot_even {M : Matrix (Fin n) (Fin n) R} {d : Fin n → Fin n → R}
    (hM : IsBand w M d) (h : n = m + w) (hw : 0 < w) (he : Even w) :
    M.det = (∏ i : Fin m, M (rows h (.inl i)) (columns h (.inl i))) * (shoot h M d).det := by
  simpa [rotationSign_even h hw he] using hM.det_shoot h

end ManyBody.Band

end
