/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Folding a cycle onto an interval

For `r = 0, 1` the map `f_r(x) = min(x, L - r - x)`, `x = 0, …, L - 1`, identifies the sites of a
cycle of length `L` that are exchanged by the reflection `x ↦ -r - x`. The centre of the reflection
is the site `0` for `r = 0`, and the midpoint of the link between `-1` and `0` for `r = 1`.

* Neighbours go to equal or neighbouring values, also at the folds and for odd `L`
  (`LGT.TorusFolding.fold_add_one_le`, `LGT.TorusFolding.fold_le_add_one`).
* At most two sites have the same value (`LGT.TorusFolding.card_fold_eq_le`).
* The sites with `f_r ≤ k` are an arc of `2 k + 1 + r` sites
  (`LGT.TorusFolding.fold_le_iff`), so every arc of the cycle is, after a translation, of this form
  (`LGT.TorusFolding.exists_fold_le_iff`).

Applied to both directions of an `L × L` torus, the folding gives a lattice in the plane with at
most four vertices at a position, in which every rectangle of the torus, after a translation, is a
rectangle at the corner. No symmetry of a Hamiltonian under the reflection is needed.
-/

namespace LGT

namespace TorusFolding

variable {L : ℕ}

/-- The folding `x ↦ min(x, L - r - x)` of a cycle of length `L`. -/
def fold (L r : ℕ) (x : ZMod L) : ℕ := min x.val (L - r - x.val)

theorem fold_lt [NeZero L] (r : ℕ) (x : ZMod L) : fold L r x < L :=
  (min_le_left _ _).trans_lt x.val_lt

private theorem val_add_one_eq [NeZero L] (x : ZMod L) :
    (x + 1).val = if x.val + 1 = L then 0 else x.val + 1 := by
  have h := x.val_lt
  have h1 : (x + 1).val = (x.val + 1) % L := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  rw [h1]
  split_ifs with h2
  · rw [h2, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- A step along the cycle raises the value by at most one. -/
theorem fold_add_one_le [NeZero L] {r : ℕ} (hr : r ≤ 1) (x : ZMod L) :
    fold L r (x + 1) ≤ fold L r x + 1 := by
  have h := x.val_lt
  rw [fold, fold, val_add_one_eq]
  split_ifs <;> omega

/-- A step along the cycle lowers the value by at most one. -/
theorem fold_le_add_one [NeZero L] {r : ℕ} (hr : r ≤ 1) (x : ZMod L) :
    fold L r x ≤ fold L r (x + 1) + 1 := by
  have h := x.val_lt
  rw [fold, fold, val_add_one_eq]
  split_ifs <;> omega

/-- At most two sites have the same value. -/
theorem card_fold_eq_le [NeZero L] {r : ℕ} (hr : r ≤ 1) (j : ℕ) :
    (Finset.univ.filter fun x : ZMod L ↦ fold L r x = j).card ≤ 2 := by
  have h1 : (Finset.univ.filter fun x : ZMod L ↦ fold L r x = j) ⊆
      {(j : ZMod L), ((L - r - j : ℕ) : ZMod L)} := fun x hx ↦ by
    have h2 := (Finset.mem_filter.1 hx).2
    have h := x.val_lt
    rw [fold] at h2
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases min_choice x.val (L - r - x.val) with h3 | h3
    · exact .inl (by rw [← h2, h3, ZMod.natCast_zmod_val])
    · refine .inr ?_
      rw [show L - r - j = x.val by omega, ZMod.natCast_zmod_val]
  exact (Finset.card_le_card h1).trans Finset.card_le_two

/-- **The sites with a value of at most `k` are an arc** of `2 k + 1 + r` sites, that begins at
`-(k + r)`. -/
theorem fold_le_iff [NeZero L] {r k : ℕ} (hr : r ≤ 1) (hk : 2 * k + 1 + r ≤ L) (x : ZMod L) :
    fold L r x ≤ k ↔ ∃ j < 2 * k + 1 + r, x = -((k + r : ℕ) : ZMod L) + j := by
  have h := x.val_lt
  constructor
  · intro h1
    rw [fold] at h1
    by_cases h2 : x.val ≤ k
    · refine ⟨x.val + (k + r), by omega, ?_⟩
      rw [Nat.cast_add x.val, ZMod.natCast_zmod_val]
      ring
    · refine ⟨x.val + (k + r) - L, by omega, ?_⟩
      rw [Nat.cast_sub (by omega), Nat.cast_add x.val, ZMod.natCast_zmod_val,
        ZMod.natCast_self]
      ring
  · rintro ⟨j, hj, rfl⟩
    have h1 : (-((k + r : ℕ) : ZMod L) + j).val = (L - (k + r) + j) % L := by
      rw [← ZMod.val_natCast, Nat.cast_add (L - (k + r)), Nat.cast_sub (by omega),
        ZMod.natCast_self, zero_sub]
    rw [fold, h1]
    by_cases h2 : j < k + r
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [show L - (k + r) + j = j - (k + r) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega

/-- **Every arc is, after a translation, the set of the sites with a value of at most `k`**, for one
of the two foldings: for an arc of `a` sites that begins at `s`, `1 ≤ a ≤ L`, with
`a = 2 k + 1 + r`. -/
theorem exists_fold_le_iff [NeZero L] {a : ℕ} (ha : 1 ≤ a) (haL : a ≤ L) (s : ZMod L) :
    ∃ r ≤ 1, ∃ k, 2 * k + 1 + r = a ∧ ∃ c : ZMod L, ∀ x,
      fold L r (x + c) ≤ k ↔ ∃ j < a, x = s + (j : ZMod L) := by
  refine ⟨(a - 1) % 2, by omega, (a - 1) / 2, by omega,
    -(((a - 1) / 2 + (a - 1) % 2 : ℕ) : ZMod L) - s, fun x ↦ ?_⟩
  rw [fold_le_iff (by omega) (by omega)]
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨j, by omega, by linear_combination h⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, by omega, by ring⟩

end TorusFolding

end LGT
