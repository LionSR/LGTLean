/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorus
import Mathlib.Data.Nat.Find

/-!
# An oriented path through every site of the hypercubic torus

Write the time `j` in base `L`. Starting at `x`, add to coordinate `i` the
difference between digit `i` and digit `i+1`, with the least significant digit
numbered zero. The first `L^d` sites are distinct. On adding one, the digits
up to and including the last carry all increase by one modulo `L`, so only
one coordinate moves. In particular every step follows a positive link.
-/

namespace LGT.TorusTraversal

variable {L d : ℕ}

/-- The vertex visited after `j` steps, for `j < L^d`. -/
def site (x : Fin d → ZMod L) (j : ℕ) (i : Fin d) : ZMod L :=
  x i + ((j / L ^ i.val : ℕ) : ZMod L) - ((j / L ^ (i.val + 1) : ℕ) : ZMod L)

theorem site_zero (x : Fin d → ZMod L) : site x 0 = x := by
  funext i
  simp [site]

variable [NeZero L]

theorem site_inj (x : Fin d → ZMod L) : Set.InjOn (site x) (Set.Iic (L ^ d - 1)) := by
  intro j hj k hk he
  change j ≤ L ^ d - 1 at hj
  change k ≤ L ^ d - 1 at hk
  have hp := pow_pos (NeZero.pos L) d
  have ht (i : ℕ) (hi : i ≤ d) : j / L ^ i = k / L ^ i := by
    induction hi using Nat.decreasingInduction with
    | self =>
      rw [Nat.div_eq_of_lt (by omega : j < L ^ d), Nat.div_eq_of_lt (by omega : k < L ^ d)]
    | of_succ i hi ih =>
      have hc := congrFun he ⟨i, hi⟩
      simp only [site, ih, sub_left_inj, add_right_inj] at hc
      have hm := congrArg ZMod.val hc
      simp only [ZMod.val_natCast] at hm
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at ih
      calc
        _ = _ := (Nat.mod_add_div (j / L ^ i) L).symm
        _ = _ := by rw [hm, ih, Nat.mod_add_div]
  simpa using ht 0 (Nat.zero_le d)

/-- The path visits each site exactly once. -/
theorem bijective (x : Fin d → ZMod L) :
    Function.Bijective fun j : Fin (L ^ d) ↦ site x j := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun j k he ↦ Fin.ext (site_inj x (Nat.le_sub_one_of_lt j.isLt)
    (Nat.le_sub_one_of_lt k.isLt) he), ?_⟩
  simp [ZMod.card]

variable (L d) [NeZero d]

/-- At step `j` the coordinate to increment is the largest `i < d` for which
`L^i` divides `j+1`. -/
def direction (j : ℕ) : Fin d :=
  ⟨Nat.findGreatest (fun i ↦ L ^ i ∣ j + 1) (d - 1),
    lt_of_le_of_lt (Nat.findGreatest_le _) (Nat.sub_lt (NeZero.pos d) one_pos)⟩

variable {L d}

omit [NeZero L] in
private theorem carry {j : ℕ} (hj : j + 1 < L ^ d) {i : ℕ} (hi : i ≤ d) :
    L ^ i ∣ j + 1 ↔ i ≤ (direction L d j).val := by
  constructor
  · intro hm
    have hlt : i < d := hi.lt_of_ne (by
      rintro rfl
      exact hj.not_ge (Nat.le_of_dvd (by omega) hm))
    exact Nat.le_findGreatest (Nat.le_sub_one_of_lt hlt) hm
  · intro hm
    refine dvd_trans (pow_dvd_pow L hm) ?_
    exact Nat.findGreatest_spec (P := fun i ↦ L ^ i ∣ j + 1) (Nat.zero_le (d - 1))
      (by simp)

omit [NeZero L] in
theorem site_succ (x : Fin d → ZMod L) {j : ℕ} (hj : j + 1 < L ^ d) :
    site x (j + 1) = site x j + Pi.single (direction L d j) 1 := by
  funext i
  simp only [site, Pi.add_apply, Nat.succ_div, carry hj i.isLt.le, carry hj i.isLt]
  by_cases h : i = direction L d j
  · subst i
    simp
    abel
  · rw [Pi.single_eq_of_ne h]
    have hn : i.val ≠ (direction L d j).val := mt Fin.ext h
    split_ifs <;> first | omega | simp only [Nat.cast_add, Nat.cast_zero]; abel

end LGT.TorusTraversal
