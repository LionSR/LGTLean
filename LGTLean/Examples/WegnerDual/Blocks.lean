/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Partition of a cycle into blocks of length two and three

Let `M ≥ 2` and `2 M ≤ L ≤ 2 M + 1`. The map `block M : ℤ/L → ℤ/M` sends the residue of `t < L` to
`min (⌊t / 2⌋, M - 1)`. It divides the cycle `ℤ/L` into `M` consecutive blocks of length two,
except for the last one, whose length is two or three. The lemmas compare steps and distances in
`ℤ/L` with those of the blocks. They are used to compare a lattice with a coarser one of half the
extent.

## Main definitions

* `LGT.WegnerDual.block`.

## Main results

* `LGT.WegnerDual.block_succ`: one step changes the block by `0` or `1`.
* `LGT.WegnerDual.block_next`, `LGT.WegnerDual.block_same`: distances of sites in consecutive and
  in equal blocks.
-/

namespace LGT.WegnerDual

/-- The block `min (⌊t / 2⌋, M - 1) ∈ ℤ/M` of the site `t ∈ {0, …, L - 1}` of the cycle `ℤ/L`. -/
def block {L : ℕ} (M : ℕ) (t : ZMod L) : ZMod M := ((min (t.val / 2) (M - 1) : ℕ) : ZMod M)

variable {L M : ℕ}

lemma block_natCast {t : ℕ} (ht : t < L) :
    block M (t : ZMod L) = ((min (t / 2) (M - 1) : ℕ) : ZMod M) := by
  rw [block, ZMod.val_natCast_of_lt ht]

/-- The block of the next site is the same or the next one. -/
lemma block_succ (hL : 2 * M ≤ L) (hL' : L ≤ 2 * M + 1) (hM : 2 ≤ M) (t : ZMod L) :
    block M (t + 1) = block M t ∨ block M (t + 1) = block M t + 1 := by
  have : NeZero L := ⟨by omega⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℕ, s < L ∧ (s : ZMod L) = t := ⟨t.val, t.val_lt, by simp⟩
  rw [block_natCast hs]
  by_cases h : s + 1 < L
  · rw [← Nat.cast_succ, block_natCast h]
    by_cases h' : min ((s + 1) / 2) (M - 1) = min (s / 2) (M - 1)
    · exact Or.inl (by rw [h'])
    · right
      rw [show min (s.succ / 2) (M - 1) = min (s / 2) (M - 1) + 1 by omega, Nat.cast_succ]
  · right
    have h1 : ((s : ZMod L) + 1) = ((0 : ℕ) : ZMod L) := by
      rw [← Nat.cast_succ, show s.succ = L by omega]; simp
    rw [h1, block_natCast (by omega), ← Nat.cast_succ,
      show (min (s / 2) (M - 1)).succ = M by omega]
    simp

/-- Every block contains two consecutive sites. -/
lemma exists_block_same (hL : 2 * M ≤ L) (hM : 2 ≤ M) (a : ZMod M) :
    ∃ t : ZMod L, block M t = a ∧ block M (t + 1) = a := by
  have : NeZero M := ⟨by omega⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℕ, s < M ∧ (s : ZMod M) = a := ⟨a.val, a.val_lt, by simp⟩
  refine ⟨((2 * s : ℕ) : ZMod L), ?_, ?_⟩
  · rw [block_natCast (by omega)]; congr 1; omega
  · rw [← Nat.cast_succ, block_natCast (by omega)]; congr 1; omega

/-- Every block contains a site whose successor lies in the next block. -/
lemma exists_block_last (hL : 2 * M ≤ L) (hM : 2 ≤ M) (a : ZMod M) :
    ∃ t : ZMod L, block M t = a ∧ block M (t + 1) = a + 1 := by
  have : NeZero M := ⟨by omega⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℕ, s < M ∧ (s : ZMod M) = a := ⟨a.val, a.val_lt, by simp⟩
  by_cases h : s + 1 < M
  · refine ⟨((2 * s + 1 : ℕ) : ZMod L), ?_, ?_⟩
    · rw [block_natCast (by omega)]; congr 1; omega
    · rw [← Nat.cast_succ, ← Nat.cast_succ, block_natCast (by omega)]
      congr 1; omega
  · refine ⟨((L - 1 : ℕ) : ZMod L), ?_, ?_⟩
    · rw [block_natCast (by omega)]; congr 1; omega
    · rw [← Nat.cast_succ, ← Nat.cast_succ, show (L - 1).succ = L by omega,
        show s.succ = M by omega, ZMod.natCast_self, ZMod.natCast_self, ← Nat.cast_zero,
        block_natCast (by omega)]
      simp

/-- If the block of `t` follows that of `s`, then `t` is reached from `s` by one to five steps
forward. -/
lemma block_next (hL : 2 * M ≤ L) (hL' : L ≤ 2 * M + 1) (hM : 2 ≤ M) {t s : ZMod L}
    (h : block M t = block M s + 1) : ∃ i : ℕ, i < 5 ∧ t = s + ((i + 1 : ℕ) : ZMod L) := by
  have : NeZero L := ⟨by omega⟩
  obtain ⟨s, hs, rfl⟩ : ∃ n : ℕ, n < L ∧ (n : ZMod L) = s := ⟨s.val, s.val_lt, by simp⟩
  obtain ⟨t, ht, rfl⟩ : ∃ n : ℕ, n < L ∧ (n : ZMod L) = t := ⟨t.val, t.val_lt, by simp⟩
  rw [block_natCast hs, block_natCast ht, ← Nat.cast_succ,
    ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega)] at h
  by_cases h' : min (s / 2) (M - 1) + 1 < M
  · rw [Nat.succ_eq_add_one, Nat.mod_eq_of_lt h'] at h
    refine ⟨t - s - 1, by omega, ?_⟩
    rw [← Nat.cast_add]; congr 1; omega
  · rw [show (min (s / 2) (M - 1)).succ = M by omega, Nat.mod_self] at h
    refine ⟨t + L - s - 1, by omega, ?_⟩
    rw [← Nat.cast_add, show s + (t + L - s - 1 + 1) = t + L by omega]; simp

/-- If `t` and `s` are in the same block, then `t + 2 = s + i` with `0 ≤ i ≤ 4`, so their distance
is at most two. -/
lemma block_same (hL : 2 * M ≤ L) (hL' : L ≤ 2 * M + 1) (hM : 2 ≤ M) {t s : ZMod L}
    (h : block M t = block M s) : ∃ i : ℕ, i < 5 ∧ t + 2 = s + (i : ZMod L) := by
  have : NeZero L := ⟨by omega⟩
  obtain ⟨s, hs, rfl⟩ : ∃ n : ℕ, n < L ∧ (n : ZMod L) = s := ⟨s.val, s.val_lt, by simp⟩
  obtain ⟨t, ht, rfl⟩ : ∃ n : ℕ, n < L ∧ (n : ZMod L) = t := ⟨t.val, t.val_lt, by simp⟩
  rw [block_natCast hs, block_natCast ht,
    ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  refine ⟨t + 2 - s, by omega, ?_⟩
  have e : ((t + 2 : ℕ) : ZMod L) = ((s + (t + 2 - s) : ℕ) : ZMod L) := by congr 1; omega
  push_cast at e ⊢
  exact_mod_cast e

end LGT.WegnerDual
