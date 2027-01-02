/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ChessboardTorus
import Mathlib.Algebra.BigOperators.Fin

/-!
# The times of a closed history, in slabs

The times of a closed history are `ℤ/(2 ℓ r)`, in `2 ℓ` slabs of `r` steps.

* `LGT.HistoryCells.slabStart`: the beginning of a slab.
* `LGT.HistoryCells.eq_of_mem_slabs`: two different slabs meet only at their ends.
* `LGT.HistoryCells.prod_slab`: a product over the times as one over the slabs and steps.
* `LGT.HistoryCells.two_mul_eq_of_straddle`: a point between the two halves of the cycle `ℤ/(2 ℓ)`
  is fixed by the reflection that exchanges them.
-/

open Finset Function ReflectionMaximum

noncomputable section

namespace LGT.HistoryCells

/-! ### Planes of a reflection -/

section Planes

variable {ℓ : ℕ} [NeZero ℓ]

/-- If the bond `(c, c + 1)`, or the opposite one, is between `m - 1` and `m`, then `m` is fixed by
the reflection `m ↦ 2 (c + 1) - m`. -/
theorem two_mul_eq_of_straddle {c m : ZMod (2 * ℓ)} (h : ¬ (IsRight c m ↔ IsRight c (m - 1))) :
    2 * (c + 1) - m = m := by
  set z := m - c - 1 with hz
  have h1 : m - 1 - c - 1 = z - 1 := by rw [hz]; ring
  have h2 : 2 * z = 0 → 2 * (c + 1) - m = m := fun h3 ↦ by
    have : m = z + (c + 1) := by rw [hz]; ring
    rw [this]
    linear_combination -h3
  apply h2
  by_cases h0 : z = 0
  · rw [h0, mul_zero]
  have h3 : (z - 1).val = z.val - 1 := by
    have hv : z.val ≠ 0 := fun h ↦ h0 ((ZMod.val_eq_zero z).1 h)
    have h4 : z - 1 = ((z.val - 1 : ℕ) : ZMod (2 * ℓ)) := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hv), ZMod.natCast_zmod_val, Nat.cast_one]
    rw [h4, ZMod.val_cast_of_lt ((Nat.sub_le _ _).trans_lt (ZMod.val_lt z))]
  rw [IsRight, IsRight, h1, h3, ← hz] at h
  have h5 : z.val = ℓ := by omega
  rw [← ZMod.natCast_zmod_val z, h5]
  have h6 := ZMod.natCast_self (2 * ℓ)
  push_cast at h6
  exact h6

end Planes

/-! ### The times -/

section Times

variable {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

variable (ℓ r) in
/-- The beginning of a slab of `r` steps. -/
def slabStart : ZMod (2 * ℓ) →+ ZMod (2 * ℓ * r) :=
  ZMod.lift (2 * ℓ) ⟨(AddMonoidHom.mulRight (r : ZMod (2 * ℓ * r))).comp
    (Int.castAddHom (ZMod (2 * ℓ * r))), by
      have h := ZMod.natCast_self (2 * ℓ * r)
      push_cast at h
      simpa using h⟩

theorem slabStart_intCast (k : ℤ) : slabStart ℓ r k = k * r := by
  simp [slabStart]

theorem slabStart_one : slabStart ℓ r 1 = r := by
  have := slabStart_intCast (ℓ := ℓ) (r := r) 1
  simpa using this

theorem slabStart_natCast (k : ℕ) : slabStart ℓ r k = k * r := by
  have := slabStart_intCast (ℓ := ℓ) (r := r) k
  simpa using this

/-- **Two different slabs meet only at their ends.** -/
theorem eq_of_mem_slabs {n n' : ZMod (2 * ℓ)} {j j' : ℕ} (hj : j ≤ r) (hj' : j' ≤ r)
    (h : slabStart ℓ r n + j = slabStart ℓ r n' + j') (hn : n ≠ n') :
    (n' = n - 1 ∧ slabStart ℓ r n + j = slabStart ℓ r n) ∨
      (n = n' - 1 ∧ slabStart ℓ r n + j = slabStart ℓ r n') := by
  have hr : 0 < r := NeZero.pos r
  have hℓ : 0 < ℓ := NeZero.pos ℓ
  set a := (n - n').val with ha
  have ha1 : a < 2 * ℓ := ZMod.val_lt _
  have hna : n - n' = (a : ZMod (2 * ℓ)) := (ZMod.natCast_zmod_val _).symm
  have ha0 : a ≠ 0 := fun h0 ↦ hn (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h0))
  have h1 : (((a * r + j : ℤ) - j' : ℤ) : ZMod (2 * ℓ * r)) = 0 := by
    push_cast
    rw [← slabStart_natCast, ← hna, map_sub]
    linear_combination h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  obtain ⟨k, hk⟩ := h1
  push_cast at hk
  have h2 : (a : ℤ) * r + j - j' ≤ 2 * ℓ * r := by
    have : ((a : ℤ) + 1) * r ≤ 2 * ℓ * r := by
      have : (a : ℤ) + 1 ≤ 2 * ℓ := by exact_mod_cast ha1
      gcongr
    have : (j : ℤ) ≤ r := by exact_mod_cast hj
    linarith
  have h3 : 0 ≤ (a : ℤ) * r + j - j' := by
    have : (1 : ℤ) * r ≤ a * r := by
      have : (1 : ℤ) ≤ a := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha0
      gcongr
    have : (j' : ℤ) ≤ r := by exact_mod_cast hj'
    linarith [Int.natCast_nonneg j]
  have hR : (0 : ℤ) < 2 * ℓ * r := by positivity
  have hk0 : 0 ≤ k := by
    by_contra! h4
    nlinarith
  have hk1 : k ≤ 1 := by
    by_contra! h4
    nlinarith
  have hjr : (j : ℤ) ≤ r := by exact_mod_cast hj
  have hjr' : (j' : ℤ) ≤ r := by exact_mod_cast hj'
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · -- `n = n' + 1`
    left
    have h4 : a = 1 := by
      by_contra h5
      have h6 : (2 : ℤ) ≤ a := by exact_mod_cast (by omega : 2 ≤ a)
      nlinarith [Int.natCast_nonneg j]
    rw [h4] at hna hk
    have h5 : j = 0 := by push_cast at hk; omega
    refine ⟨?_, by rw [h5, Nat.cast_zero, add_zero]⟩
    rw [Nat.cast_one] at hna
    linear_combination -hna
  · -- `n = n' - 1`
    right
    have h4 : a = 2 * ℓ - 1 := by
      by_contra h5
      have h6 : (a : ℤ) + 2 ≤ 2 * ℓ := by exact_mod_cast (by omega : a + 2 ≤ 2 * ℓ)
      nlinarith [Int.natCast_nonneg j']
    have h7 : (a : ℤ) = 2 * ℓ - 1 := by omega
    have h5 : j' = 0 := by
      rw [h7] at hk
      have : (2 * (ℓ : ℤ) - 1) * r = 2 * ℓ * r - r := by ring
      omega
    refine ⟨?_, by rw [h, h5, Nat.cast_zero, add_zero]⟩
    have h8 : (a : ZMod (2 * ℓ)) = -1 := by
      have h9 := ZMod.natCast_self (2 * ℓ)
      rw [h4, Nat.cast_sub (by omega), h9, Nat.cast_one, zero_sub]
    rw [h8] at hna
    linear_combination hna

/-- The beginning of a slab is not one of the first `r` times of the slab before. -/
theorem slabStart_ne_of_lt (n : ZMod (2 * ℓ)) {j : ℕ} (hj : j < r) :
    slabStart ℓ r n ≠ slabStart ℓ r (n - 1) + j := fun h ↦ by
  have hℓ : 0 < ℓ := NeZero.pos ℓ
  have h1 : ((r - j : ℕ) : ZMod (2 * ℓ * r)) = 0 := by
    rw [Nat.cast_sub hj.le]
    rw [map_sub, slabStart_one] at h
    linear_combination h
  have h2 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h1)
  have h3 : 2 * 1 * r ≤ 2 * ℓ * r := by gcongr; omega
  have h4 := Nat.sub_le r j
  have h5 : 0 < r := NeZero.pos r
  linarith

/-- Each time is in a slab, and not at its end. -/
theorem exists_slab (t : ZMod (2 * ℓ * r)) :
    ∃ (n : ZMod (2 * ℓ)) (j : ℕ), j < r ∧ t = slabStart ℓ r n + (j : ℕ) := by
  refine ⟨((t.val / r : ℕ)), t.val % r, Nat.mod_lt _ (NeZero.pos r), ?_⟩
  have h1 := congrArg (Nat.cast : ℕ → ZMod (2 * ℓ * r)) (Nat.div_add_mod' t.val r)
  rw [ZMod.natCast_zmod_val] at h1
  rw [slabStart_natCast, ← Nat.cast_mul, ← Nat.cast_add]
  exact h1.symm

/-- The times are the steps of the slabs. -/
theorem bijective_slab : Bijective fun q : ZMod (2 * ℓ) × Fin r ↦
    (slabStart ℓ r q.1 + ((q.2 : ℕ) : ZMod (2 * ℓ * r)) : ZMod (2 * ℓ * r)) := by
  have hr : 0 < r := NeZero.pos r
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun t ↦ ?_, by simp [ZMod.card]⟩
  obtain ⟨n, j, hj, h⟩ := exists_slab t
  exact ⟨(n, ⟨j, hj⟩), h.symm⟩

/-- The times as slabs and steps. -/
theorem prod_slab (F : ZMod (2 * ℓ * r) → ℝ) :
    ∏ n : ZMod (2 * ℓ), ∏ j ∈ range r, F (slabStart ℓ r n + (j : ℕ)) = ∏ t, F t := by
  rw [← bijective_slab.prod_comp F, Fintype.prod_prod_type]
  exact prod_congr rfl fun n _ ↦ Finset.prod_range _

/-- A sum over all times as a sum over the slabs and steps. -/
theorem sum_slab (F : ZMod (2 * ℓ * r) → ℝ) :
    ∑ n : ZMod (2 * ℓ), ∑ j ∈ range r, F (slabStart ℓ r n + (j : ℕ)) = ∑ t, F t := by
  rw [← bijective_slab.sum_comp F, Fintype.sum_prod_type]
  exact sum_congr rfl fun n _ ↦ Finset.sum_range _

theorem prod_range_eq (R : ℕ) [NeZero R] (F : ZMod R → ℝ) :
    ∏ t ∈ range R, F ((t : ℕ) : ZMod R) = ∏ t, F t :=
  prod_bij' (fun t _ ↦ ((t : ℕ) : ZMod R)) (fun t _ ↦ t.val) (fun _ _ ↦ mem_univ _)
    (fun _ _ ↦ mem_range.2 (ZMod.val_lt _)) (fun _ ht ↦ ZMod.val_cast_of_lt (mem_range.1 ht))
      (fun _ _ ↦ ZMod.natCast_zmod_val _) fun _ _ ↦ rfl

end Times

end LGT.HistoryCells

end
