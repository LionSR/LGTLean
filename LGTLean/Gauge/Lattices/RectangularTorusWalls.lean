/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.Lattices.RectangularTorusColumns
import LGTLean.Gauge.Lattices.RectangularTorusOddWinding

/-!
# Horizontal fields on the torus with charges on columns

On the torus with the vertices `(x, y)`, `x : ZMod M`, `y : ZMod N`, an integer electric field that
lives on the horizontal links and depends only on the column is given by `u : ZMod M → ℤ`, where
`u x` is the field on the links from the column `x` to the column `x + 1`. Its divergence at
`(x, y)` is `u x - u (x - 1)` (`LGT.RectangularTorus.columnCharge`). Two fields with the values `0`
and `1` are compared. For `0 < k < M` the indicator of the first `k` columns has the charge `1` on
the column `0`, the charge `-1` on the column `k`, and no other charge. For even `M` the indicator
of the even columns has the charge `1` on each even column and `-1` on each odd one. For `M = 2 k`
both fields have the same sum `k` over the columns.

## Main definitions

* `LGT.RectangularTorus.strip` — the indicator of the first `k` columns.
* `LGT.RectangularTorus.evenColumns` — the indicator of the even columns.

## Main results

* `LGT.RectangularTorus.columnCharge_strip`, `LGT.RectangularTorus.columnCharge_evenColumns` — the
  charges.
* `LGT.RectangularTorus.sum_strip`, `LGT.RectangularTorus.sum_evenColumns` — the sums over the
  columns.
-/

open Finset

namespace LGT.RectangularTorus

variable {M N k : ℕ} [NeZero M] [NeZero N]

/-- The horizontal field with the value `1` on the columns with representative `x < k` and `0` on
the others. -/
def strip (k : ℕ) (x : ZMod M) : ℤ := if x.val < k then 1 else 0

omit [NeZero M] in
/-- The field on the first `k` columns has only the values `0` and `1`. -/
theorem strip_binary (k : ℕ) (x : ZMod M) : strip k x = 0 ∨ strip k x = 1 := by
  unfold strip
  split <;> simp

/-- For `k ≤ M`, the field on the first `k` columns has the sum `k` over all columns. -/
theorem sum_strip (hk : k ≤ M) : ∑ x : ZMod M, strip k x = (k : ℤ) := by
  have hc : (univ.filter fun x : ZMod M ↦ x.val < k).card = (range k).card := by
    refine card_bij (fun i _ ↦ i.val) (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2)
      (fun i _ j _ h ↦ ZMod.val_injective M h) ?_
    intro j hj
    have h := mem_range.mp hj
    have he : (j : ZMod M).val = j := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, by rw [he]; exact h⟩, he⟩
  simp only [strip, sum_boole, hc, card_range]

omit [NeZero N] in
/-- For `k < M`, the field on the first `k` columns has the charge `1` on the column `0` and the
charge `-1` on the column `k`. For `k = 0` the two cancel. -/
theorem columnCharge_strip (hk : k < M) (v : ZMod M × ZMod N) :
    columnCharge N (strip k) v =
      (if v.1 = 0 then 1 else 0) - (if v.1 = k then 1 else 0) := by
  obtain ⟨x, y⟩ := v
  obtain ⟨z, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, (sub_add_cancel _ _).symm⟩
  have he : z + 1 = k ↔ (z + 1).val = k := by
    rw [← ZMod.val_injective M |>.eq_iff, ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  have h := z.val_lt
  have hv : (z + 1).val = if z.val + 1 < M then z.val + 1 else 0 := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show z.val + 1 = M by omega, Nat.mod_self]
  by_cases hh : z.val + 1 < M <;>
    simp only [columnCharge, strip, add_sub_cancel_right, he, ← ZMod.val_eq_zero, hv, hh,
      ite_true, ite_false] <;> split_ifs <;> first | contradiction | omega

/-- For even `M`, the horizontal field with the value `1` on the even columns and `0` on the odd
ones. -/
def evenColumns (hM : 2 ∣ M) (x : ZMod M) : ℤ := stripe hM (x, (0 : ZMod 1))

omit [NeZero M] in
/-- The field on the even columns has only the values `0` and `1`. -/
theorem evenColumns_binary (hM : 2 ∣ M) (x : ZMod M) :
    evenColumns hM x = 0 ∨ evenColumns hM x = 1 := stripe_binary hM _

omit [NeZero M] [NeZero N] in
/-- The field on the even columns has the charge `1` at each vertex of an even column and `-1` at
each vertex of an odd column. -/
theorem columnCharge_evenColumns (hM : 2 ∣ M) (v : ZMod M × ZMod N) :
    columnCharge N (evenColumns hM) v = 2 * stripe hM v - 1 := by
  have h := stripe_succ hM (v.1 - 1) v.2
  rw [sub_add_cancel] at h
  change stripe hM v - stripe hM (v.1 - 1, v.2) = _
  rw [Prod.mk.eta] at h
  omega

/-- For `M = 2 k`, the field on the even columns has the sum `k` over all columns. -/
theorem sum_evenColumns (hk : M = 2 * k) :
    ∑ i : ZMod M, evenColumns ⟨k, hk⟩ i = (k : ℤ) := by
  let u := evenColumns (show 2 ∣ M from ⟨k, hk⟩)
  have he (i) : u i + u (i + 1) = 1 := by
    unfold u evenColumns
    rw [stripe_succ]
    ring
  have hh := sum_congr (s₁ := univ) rfl fun i _ ↦ he i
  rw [sum_add_distrib, show (∑ i, u (i + 1)) = ∑ i, u i from
    Equiv.sum_comp (Equiv.addRight 1) u, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    at hh
  change (∑ i, u i) = _
  omega

end LGT.RectangularTorus
