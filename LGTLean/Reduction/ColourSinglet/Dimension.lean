/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ColourSinglet.Flux
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The dimension of the physical subspace of the colour-singlet basis

Of the `4^N` words of the colour-singlet basis without gauge links on `N` sites, with vanishing
background flux `j_0 = 0`, the physical ones (every flux `j_k` nonnegative) number

  `d_{N,phys} = 4^N (1 - Σ_{k=1}^N C_k / 4^k) = 4^N - Σ_{k=1}^N C_k 4^{N-k}`,

with `C_k` the Catalan numbers: `3` for `N = 1` and `10` for `N = 2`.

The proof is that of the source. A word of `N + 1` sites is physical if and only if its first
`N` sites form a physical word and it does not end with `|1₋⟩` after a link with `j_N = 0`. So
`d_{N+1,phys} = 4 d_{N,phys} - t_N`, where `t_N` is the number of physical words of `N` sites with
`j_N = 0`, and `t_N = C_{N+1}`. The source obtains `t_N` by counting Dyck paths and Touchard's
identity `Σ_l C_l (N choose 2l) 2^{N-2l} = C_{N+1}`; here it is obtained instead from the number of
physical words with `2 j_N = h`, which is the ballot number
`(2N+1 choose N-h) - (2N+1 choose N-h-1)`, proved by induction on `N`.

Source: Sala, Shi, Kühn, Bañuls, Demler and Cirac, arXiv:1707.06434v2, line 174 and Appendix A,
lines 342–370 (`phys_subspace`).

## Main results

* `LGT.ColourSinglet.card_isPhysical_add_card` — `d_{N+1,phys} + t_N = 4 d_{N,phys}`.
* `LGT.ColourSinglet.card_isPhysical_twiceFlux_eq_zero` — `t_N = C_{N+1}`.
* `LGT.ColourSinglet.card_isPhysical` — `d_{N,phys} = 4^N - Σ_{k=1}^N C_k 4^{N-k}`.
* `LGT.ColourSinglet.card_isPhysical_one`, `LGT.ColourSinglet.card_isPhysical_two` — `3`
  and `10`.
-/

namespace LGT

namespace ColourSinglet

open Finset LocalState

variable {N : ℕ}

/-- Counting words of `N + 1` sites by their last site. -/
theorem card_filter_snoc (P : Configuration (N + 1) → Prop) [DecidablePred P] :
    #{β : Configuration (N + 1) | P β} =
      ∑ a : LocalState, #{α : Configuration N | P (Fin.snoc α a)} := by
  simp only [card_filter]
  rw [← Fintype.sum_prod_type' (f := fun a (α : Configuration N) ↦
    if P (Fin.snoc α a) then 1 else 0)]
  exact (Fintype.sum_equiv (Fin.snocEquiv fun _ ↦ LocalState) _ _ fun _ ↦ rfl).symm

theorem sum_localState {M : Type*} [AddCommMonoid M] (f : LocalState → M) :
    ∑ a, f a = f zero + f oneMinus + f onePlus + f two := by
  simp [univ_eq, add_assoc]

theorem twiceFlux_nonneg_of_isPhysical {α : Configuration N} (h : IsPhysical 0 α) :
    0 ≤ twiceFlux 0 α N :=
  h N le_rfl

/-- **First passage**: a word of `N + 1` sites is unphysical with a physical first part exactly
when the first part has `j_N = 0` and the last site is `|1₋⟩`, so
`d_{N+1,phys} + t_N = 4 d_{N,phys}`.
Source: arXiv:1707.06434v2, lines 351–353. -/
theorem card_isPhysical_add_card :
    #{β : Configuration (N + 1) | IsPhysical 0 β} +
        #{α : Configuration N | IsPhysical 0 α ∧ twiceFlux 0 α N = 0} =
      4 * #{α : Configuration N | IsPhysical 0 α} := by
  have hfree : ∀ a : LocalState, 0 ≤ a.twiceCharge →
      #{α : Configuration N | IsPhysical 0 (Fin.snoc α a : Configuration (N + 1))} =
        #{α : Configuration N | IsPhysical 0 α} := fun a ha ↦ by
    congr 1
    refine filter_congr fun α _ ↦ ?_
    rw [isPhysical_snoc_iff]
    exact ⟨And.left, fun h ↦ ⟨h, add_nonneg (twiceFlux_nonneg_of_isPhysical h) ha⟩⟩
  have hminus : #{α : Configuration N |
        IsPhysical 0 (Fin.snoc α oneMinus : Configuration (N + 1))} +
      #{α : Configuration N | IsPhysical 0 α ∧ twiceFlux 0 α N = 0} =
        #{α : Configuration N | IsPhysical 0 α} := by
    rw [← card_filter_add_card_filter_not (s := {α : Configuration N | IsPhysical 0 α})
      (fun α ↦ 0 < twiceFlux 0 α N), filter_filter, filter_filter]
    congr 2
    · refine filter_congr fun α _ ↦ ?_
      rw [isPhysical_snoc_iff]
      simp only [twiceCharge]
      constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by omega⟩
    · refine filter_congr fun α _ ↦ ?_
      constructor <;> rintro ⟨h, h'⟩ <;>
        exact ⟨h, by have := twiceFlux_nonneg_of_isPhysical h; omega⟩
  rw [card_filter_snoc, sum_localState, hfree zero (by decide), hfree onePlus (by decide),
    hfree two (by decide)]
  omega

/-- The number of physical words of `N` sites with `2 j_N = h`. -/
private def endCount (N : ℕ) (h : ℤ) : ℕ :=
  #{α : Configuration N | IsPhysical 0 α ∧ twiceFlux 0 α N = h}

private theorem endCount_of_neg {h : ℤ} (hh : h < 0) : endCount N h = 0 := by
  rw [endCount, card_eq_zero, filter_eq_empty_iff]
  rintro α - ⟨hα, rfl⟩
  exact absurd (twiceFlux_nonneg_of_isPhysical hα) (not_le.mpr hh)

/-- The number of physical words with `2 j_{N+1} = h ≥ 0`: the last site is `|0⟩` or `|2⟩`
after `2 j_N = h`, `|1₋⟩` after `h + 1`, or `|1₊⟩` after `h - 1`. -/
private theorem endCount_succ {h : ℤ} (hh : 0 ≤ h) :
    endCount (N + 1) h = 2 * endCount N h + endCount N (h + 1) + endCount N (h - 1) := by
  have key : ∀ a : LocalState, #{α : Configuration N |
      IsPhysical 0 (Fin.snoc α a : Configuration (N + 1)) ∧
        twiceFlux 0 (Fin.snoc α a : Configuration (N + 1)) (N + 1) = h} =
      endCount N (h - a.twiceCharge) := fun a ↦ by
    rw [endCount]
    congr 1
    refine filter_congr fun α _ ↦ ?_
    rw [isPhysical_snoc_iff, twiceFlux_snoc_last]
    constructor
    · rintro ⟨⟨hα, -⟩, he⟩
      exact ⟨hα, by omega⟩
    · rintro ⟨hα, he⟩
      exact ⟨⟨hα, by omega⟩, by omega⟩
  rw [endCount, card_filter_snoc, sum_localState, key, key, key, key]
  simp only [twiceCharge, sub_zero, sub_neg_eq_add]
  ring

/-- The binomial coefficient `(n choose m)` for an integer `m`, zero for `m < 0`. -/
private def chooseZ (n : ℕ) (m : ℤ) : ℤ :=
  if 0 ≤ m then (n.choose m.toNat : ℤ) else 0

private theorem chooseZ_natCast (n j : ℕ) : chooseZ n j = n.choose j := by
  simp [chooseZ]

private theorem chooseZ_of_neg (n : ℕ) {m : ℤ} (hm : m < 0) : chooseZ n m = 0 := by
  simp [chooseZ, not_le.mpr hm]

/-- Pascal's rule for `chooseZ`. -/
private theorem chooseZ_succ (n : ℕ) (m : ℤ) :
    chooseZ (n + 1) m = chooseZ n m + chooseZ n (m - 1) := by
  rcases lt_or_ge m 0 with hm | hm
  · rw [chooseZ_of_neg _ hm, chooseZ_of_neg _ hm, chooseZ_of_neg _ (by omega)]
    simp
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = j := ⟨m.toNat, (Int.toNat_of_nonneg hm).symm⟩
    cases j with
    | zero => simp [chooseZ]
    | succ j =>
      rw [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring, chooseZ_natCast,
        chooseZ_natCast, chooseZ_natCast, Nat.choose_succ_succ]
      push_cast
      ring

/-- The ballot number `(2N+1 choose N-h) - (2N+1 choose N-h-1)`. -/
private def ballot (N : ℕ) (h : ℤ) : ℤ :=
  chooseZ (2 * N + 1) (N - h) - chooseZ (2 * N + 1) (N - h - 1)

private theorem ballot_neg_one (N : ℕ) : ballot N (-1) = 0 := by
  rw [ballot, show (N : ℤ) - -1 = ((N + 1 : ℕ) : ℤ) by push_cast; ring,
    show ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) by push_cast; ring, chooseZ_natCast, chooseZ_natCast,
    Nat.choose_symm_half, sub_self]

/-- The ballot numbers satisfy the recursion of `endCount`. -/
private theorem ballot_succ (N : ℕ) (h : ℤ) :
    ballot (N + 1) h = 2 * ballot N h + ballot N (h + 1) + ballot N (h - 1) := by
  have hc : ∀ m, chooseZ (2 * (N + 1) + 1) m = chooseZ (2 * N + 1) m +
      2 * chooseZ (2 * N + 1) (m - 1) + chooseZ (2 * N + 1) (m - 2) := fun m ↦ by
    rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by ring, chooseZ_succ (2 * N + 1 + 1),
      chooseZ_succ (2 * N + 1) m, chooseZ_succ (2 * N + 1) (m - 1),
      show m - 1 - 1 = m - 2 by ring]
    ring
  unfold ballot
  rw [hc, hc]
  push_cast
  ring_nf

/-- The number of physical words of `N` sites with `2 j_N = h` is the ballot number. -/
private theorem endCount_eq_ballot (N : ℕ) : ∀ h : ℤ, -1 ≤ h → (endCount N h : ℤ) = ballot N h := by
  induction N with
  | zero =>
    intro h hh
    rcases eq_or_lt_of_le hh with rfl | hh
    · rw [endCount_of_neg (by norm_num), ballot_neg_one]
      simp
    have hα : ∀ α : Configuration 0, IsPhysical 0 α := fun α k hk ↦ by
      simp [show k = 0 by omega]
    have hflux : ∀ α : Configuration 0, twiceFlux 0 α 0 = 0 := fun α ↦ twiceFlux_zero 0 α
    simp only [endCount, hα, hflux, true_and]
    rcases eq_or_lt_of_le (show 0 ≤ h by omega) with rfl | hpos
    · simp [ballot, chooseZ]
    · rw [filter_false_of_mem fun _ _ ↦ hpos.ne, ballot, chooseZ_of_neg _ (by omega),
        chooseZ_of_neg _ (by omega)]
      simp
  | succ N ih =>
    intro h hh
    rcases eq_or_lt_of_le hh with rfl | hh
    · rw [endCount_of_neg (by norm_num), ballot_neg_one]
      simp
    rw [endCount_succ (by omega), ballot_succ]
    push_cast
    rw [ih h (by omega), ih (h + 1) (by omega), ih (h - 1) (by omega)]

/-- `(2n+3 choose n+1) - (2n+3 choose n) = C_{n+2}`. -/
private theorem choose_sub_choose_eq_catalan (n : ℕ) :
    ((2 * n + 3).choose (n + 1) : ℤ) - (2 * n + 3).choose n = catalan (n + 2) := by
  have h1 : ((n + 2 + 1) * catalan (n + 2) : ℕ) = (2 * (n + 2)).choose (n + 2) := by
    rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
  have h2 : (2 * (n + 2)).choose (n + 2) =
      (2 * n + 3).choose (n + 1) + (2 * n + 3).choose (n + 1) := by
    rw [show 2 * (n + 2) = 2 * n + 3 + 1 by ring, Nat.choose_succ_succ,
      show (2 * n + 3).choose (n + 1 + 1) = (2 * (n + 1) + 1).choose (n + 1 + 1) by ring_nf,
      Nat.choose_symm_half]
    ring_nf
  have h3 := Nat.choose_succ_right_eq (2 * n + 3) n
  rw [show 2 * n + 3 - n = n + 3 by omega] at h3
  have h3' : ((2 * n + 3).choose (n + 1) : ℤ) * (n + 1) = (2 * n + 3).choose n * (n + 3) := by
    exact_mod_cast h3
  have h1' : ((n : ℤ) + 3) * catalan (n + 2) =
      (2 * n + 3).choose (n + 1) + (2 * n + 3).choose (n + 1) := by
    rw [h2] at h1
    exact_mod_cast h1
  have hne : ((n : ℤ) + 3) ≠ 0 := by positivity
  refine mul_left_cancel₀ hne ?_
  linear_combination h3' - h1'

/-- **The paths returning to `j = 0`**: the number `t_N` of physical words of `N` sites with
`j_N = 0` is the Catalan number `C_{N+1}`.
Source: arXiv:1707.06434v2, lines 353 and 362–364. -/
theorem card_isPhysical_twiceFlux_eq_zero (N : ℕ) :
    #{α : Configuration N | IsPhysical 0 α ∧ twiceFlux 0 α N = 0} = catalan (N + 1) := by
  have h := endCount_eq_ballot N 0 (by norm_num)
  rw [endCount] at h
  suffices hb : ballot N 0 = catalan (N + 1) by exact_mod_cast h.trans hb
  cases N with
  | zero => simp [ballot, chooseZ, catalan_one]
  | succ n =>
    rw [ballot, sub_zero, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring,
      chooseZ_natCast, chooseZ_natCast, show 2 * (n + 1) + 1 = 2 * n + 3 by ring]
    exact choose_sub_choose_eq_catalan n

/-- **The dimension of the physical subspace**, in the form without subtraction:
`d_{N,phys} + Σ_{k=1}^N C_k 4^{N-k} = 4^N`.
Source: arXiv:1707.06434v2, line 368 (`phys_subspace`). -/
theorem card_isPhysical_add_sum (N : ℕ) :
    #{α : Configuration N | IsPhysical 0 α} + ∑ k ∈ Icc 1 N, catalan k * 4 ^ (N - k) =
      4 ^ N := by
  induction N with
  | zero =>
    have hα : ∀ α : Configuration 0, IsPhysical 0 α := fun α k hk ↦ by
      simp [show k = 0 by omega]
    simp [hα]
  | succ N ih =>
    have hsum : ∑ k ∈ Icc 1 (N + 1), catalan k * 4 ^ (N + 1 - k) =
        4 * ∑ k ∈ Icc 1 N, catalan k * 4 ^ (N - k) + catalan (N + 1) := by
      rw [sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero, mul_one, mul_sum]
      congr 1
      refine sum_congr rfl fun k hk ↦ ?_
      rw [mem_Icc] at hk
      rw [show N + 1 - k = N - k + 1 by omega, pow_succ]
      ring
    have h := card_isPhysical_add_card (N := N)
    rw [card_isPhysical_twiceFlux_eq_zero] at h
    rw [hsum, pow_succ, ← ih]
    omega

/-- **The dimension of the physical subspace**: for `j_0 = 0` the number of physical words of `N`
sites is `4^N (1 - Σ_{k=1}^N C_k / 4^k) = 4^N - Σ_{k=1}^N C_k 4^{N-k}`.
Source: arXiv:1707.06434v2, line 174 and line 368 (`phys_subspace`). -/
theorem card_isPhysical (N : ℕ) :
    #{α : Configuration N | IsPhysical 0 α} = 4 ^ N - ∑ k ∈ Icc 1 N, catalan k * 4 ^ (N - k) :=
  Nat.eq_sub_of_add_eq (card_isPhysical_add_sum N)

/-- One site: `|0⟩`, `|1₊⟩` and `|2⟩` are physical, `|1₋⟩` is not. -/
theorem card_isPhysical_one : #{α : Configuration 1 | IsPhysical 0 α} = 3 := by
  rw [card_isPhysical]
  simp [catalan_one]

/-- Two sites: `16 - 4 C_1 - C_2 = 10` physical words. -/
theorem card_isPhysical_two : #{α : Configuration 2 | IsPhysical 0 α} = 10 := by
  rw [card_isPhysical]
  simp [sum_Icc_succ_top, catalan_one, catalan_two]

end ColourSinglet

end LGT
