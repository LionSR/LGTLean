/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The particle-conserving East model: moves, frozen sites and records

The model of arXiv:2307.01993v1, `main.tex`, lines 69-74 (Wang, Yang, *Freezing transition in the
particle-conserving East model*). Particles on the sites `1, …, L` of an open chain, at most one on
each site, hop between neighbouring sites `l` and `l + 1` if there is a particle on one of the sites
`l - r, …, l - 1` (`Hop`). A configuration is the set `S` of occupied sites. The configurations that
are connected by hops form a Krylov sector (`Connected`), and a site is frozen (`Frozen`) if its
occupation is the same in the whole sector, as in line 121 of the source.

This is a kinetically constrained model of particles and not a gauge theory.

Let `walk r S i` be the walk that goes up by `r` at a particle and down by `1` at a hole. A *record*
is a site where the walk is lower than ever before (`IsRecord`). The hops conserve the records and
the value of the walk there (`Hop.isRecord_iff`, `Hop.walk_eq`). A record and the `r` sites before
it are holes (`notMem_of_isRecord`), and a site after a record that is not a record is occupied
(`mem_of_isRecord_pred`). So all these sites are frozen. -/

open Finset Relation

namespace LGT.EastModel

/-- A particle hops from `l` to `l + 1`, with a particle within the distance `r` to the left of `l`.
-/
def Hop (r L : ℕ) (S S' : Finset ℕ) : Prop :=
  ∃ l, 1 ≤ l ∧ l < L ∧ l ∈ S ∧ l + 1 ∉ S ∧ (∃ p ∈ S, 1 ≤ p ∧ p < l ∧ l ≤ p + r) ∧
    S' = insert (l + 1) (S.erase l)

/-- Two configurations are in the same Krylov sector: they are connected by hops to the right and to
the left. -/
def Connected (r L : ℕ) : Finset ℕ → Finset ℕ → Prop := EqvGen (Hop r L)

/-- The occupation of the site `j` is the same in the whole Krylov sector. -/
def Frozen (r L : ℕ) (S : Finset ℕ) (j : ℕ) : Prop :=
  ∀ S', Connected r L S S' → (j ∈ S' ↔ j ∈ S)

/-- The walk that goes up by `r` at a particle and down by `1` at a hole. -/
def walk (r : ℕ) (S : Finset ℕ) (i : ℕ) : ℤ := ∑ j ∈ range i, if j + 1 ∈ S then (r : ℤ) else -1

/-- The walk is lower at `i` than ever before. -/
def IsRecord (r : ℕ) (S : Finset ℕ) (i : ℕ) : Prop := 1 ≤ i ∧ ∀ k < i, walk r S i < walk r S k

variable {r L : ℕ} {S S' : Finset ℕ}

@[simp] theorem walk_zero : walk r S 0 = 0 := rfl

theorem walk_succ (i : ℕ) :
    walk r S (i + 1) = walk r S i + if i + 1 ∈ S then (r : ℤ) else -1 := by
  rw [walk, sum_range_succ, walk]

theorem walk_ge {k i : ℕ} (h : k ≤ i) : walk r S k - (i - k : ℤ) ≤ walk r S i := by
  induction i, h using Nat.le_induction with
  | base => simp
  | succ i h ih =>
    rw [walk_succ]
    push_cast
    split_ifs <;> omega

/-- The walk does not fall below its value before a particle within the next `r` sites. -/
theorem walk_ge_of_mem {p i : ℕ} (hp : p + 1 ∈ S) (h : p + 1 ≤ i) :
    walk r S p + r + 1 - (i - p : ℤ) ≤ walk r S i := by
  have h1 := walk_ge (r := r) (S := S) h
  rw [walk_succ, ite_eq_left hp] at h1
  push_cast at h1
  omega

theorem walk_of_notMem {k i : ℕ} (h : k ≤ i) (hS : ∀ j, k < j → j ≤ i → j ∉ S) :
    walk r S i = walk r S k - (i - k : ℤ) := by
  induction i, h using Nat.le_induction with
  | base => simp
  | succ i h ih =>
    rw [walk_succ, ite_eq_right (hS _ (by omega) le_rfl), ih fun j h1 h2 ↦ hS j h1 (by omega)]
    push_cast
    ring

theorem walk_le {k i : ℕ} (h : k ≤ i) : walk r S i ≤ walk r S k + r * (i - k : ℤ) := by
  induction i, h using Nat.le_induction with
  | base => simp
  | succ i h ih =>
    rw [walk_succ]
    push_cast
    have : (0 : ℤ) ≤ r := Int.natCast_nonneg r
    split_ifs <;> linarith

/-- If the walk rises as much as possible, all sites are occupied. -/
theorem mem_of_walk_eq {k i : ℕ} (h : walk r S i = walk r S k + r * (i - k : ℤ))
    {j : ℕ} (hj : k < j) (hji : j ≤ i) : j ∈ S := by
  by_contra hS
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
  have h1 := walk_le (r := r) (S := S) (show k ≤ j by omega)
  have h2 := walk_le (r := r) (S := S) hji
  have h3 := walk_succ (r := r) (S := S) j
  rw [ite_eq_right hS] at h3
  have : (0 : ℤ) ≤ r := Int.natCast_nonneg r
  push_cast at h2
  linarith

theorem IsRecord.notMem {i : ℕ} (h : IsRecord r S i) : i ∉ S := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h.1
  intro hS
  have h1 := h.2 i (by omega)
  rw [walk_succ, ite_eq_left hS] at h1
  omega

/-- A record and the `r` sites before it are holes. -/
theorem notMem_of_isRecord {i j : ℕ} (h : IsRecord r S i) (hj : 1 ≤ j) (hji : j ≤ i)
    (hij : i ≤ j + r) : j ∉ S := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  intro hS
  have h1 := walk_ge_of_mem (r := r) hS hji
  have h2 := h.2 j (by omega)
  omega

/-- A hole after a record, or at the first site, is a record. -/
theorem isRecord_succ {j : ℕ} (h : j = 0 ∨ IsRecord r S j) (hS : j + 1 ∉ S) :
    IsRecord r S (j + 1) := by
  refine ⟨by omega, fun k hk ↦ ?_⟩
  rw [walk_succ, ite_eq_right hS]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  · rcases h with rfl | h
    · omega
    · have := h.2 k hk
      omega
  · omega

/-- A site after a record that is not a record is occupied. -/
theorem mem_of_isRecord_pred {j : ℕ} (h : j = 0 ∨ IsRecord r S j) (hj : ¬IsRecord r S (j + 1)) :
    j + 1 ∈ S := by
  by_contra hS
  exact hj (isRecord_succ h hS)

theorem mem_hop {l j : ℕ} : j ∈ insert (l + 1) (S.erase l) ↔ j = l + 1 ∨ j ≠ l ∧ j ∈ S := by
  rw [mem_insert, mem_erase]

/-- A hop from `l` to `l + 1` changes the walk at `l` only. -/
theorem walk_hop {l : ℕ} (hl : 1 ≤ l) (hS : l ∈ S) (hS' : l + 1 ∉ S) (i : ℕ) :
    walk r (insert (l + 1) (S.erase l)) i = walk r S i - if i = l then (r : ℤ) + 1 else 0 := by
  induction i with
  | zero => rw [ite_eq_right (by omega)]; simp
  | succ i ih =>
    rw [walk_succ, walk_succ, ih]
    simp only [mem_hop]
    by_cases h1 : i = l
    · subst h1
      simp [hS']
      omega
    · by_cases h2 : i + 1 = l
      · subst h2
        simp [hS]
        omega
      · simp [h1, h2]

theorem Hop.walk_eq_of_ne (h : Hop r L S S') : ∃ l, 1 ≤ l ∧ l < L ∧
    (∀ i, i ≠ l → walk r S' i = walk r S i) ∧ walk r S' l < walk r S l ∧
      ∃ k < l, walk r S k ≤ walk r S' l := by
  obtain ⟨l, hl, hlL, hS, hS', ⟨p, hp, hp0, hpl, hlp⟩, rfl⟩ := h
  refine ⟨l, hl, hlL, fun i hi ↦ ?_, ?_, ?_⟩
  · rw [walk_hop hl hS hS', ite_eq_right hi, sub_zero]
  · rw [walk_hop hl hS hS', ite_eq_left rfl]
    omega
  · rw [walk_hop hl hS hS', ite_eq_left rfl]
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hp0
    refine ⟨p, by omega, ?_⟩
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl
    have h1 := walk_ge_of_mem (r := r) hp (show p + 1 ≤ l by omega)
    rw [walk_succ, ite_eq_left hS]
    omega

/-- **The hops conserve the records.** -/
theorem Hop.isRecord_iff (h : Hop r L S S') (i : ℕ) : IsRecord r S i ↔ IsRecord r S' i := by
  obtain ⟨l, -, -, h1, h2, k, hk, h3⟩ := h.walk_eq_of_ne
  have hkl := h1 k hk.ne
  by_cases hi : i = l
  · subst hi
    constructor <;> intro h4 <;> exfalso
    · have := h4.2 k hk
      omega
    · have := h4.2 k hk
      omega
  · refine and_congr_right fun _ ↦ ⟨fun h4 j hj ↦ ?_, fun h4 j hj ↦ ?_⟩
    · rw [h1 i hi]
      by_cases hjl : j = l
      · subst hjl
        have := h4 k (by omega)
        omega
      · rw [h1 j hjl]
        exact h4 j hj
    · rw [← h1 i hi]
      by_cases hjl : j = l
      · subst hjl
        have := h4 j hj
        omega
      · rw [← h1 j hjl]
        exact h4 j hj

/-- The hops conserve the value of the walk at a record. -/
theorem Hop.walk_eq (h : Hop r L S S') {i : ℕ} (hi : IsRecord r S i) :
    walk r S' i = walk r S i := by
  obtain ⟨l, -, -, h1, h2, k, hk, h3⟩ := h.walk_eq_of_ne
  refine h1 i ?_
  rintro rfl
  have := hi.2 k hk
  omega

theorem Hop.walk_eq_end (h : Hop r L S S') : walk r S' L = walk r S L := by
  obtain ⟨l, -, hl, h1, -⟩ := h.walk_eq_of_ne
  exact h1 L (by omega)

theorem Connected.isRecord_iff (h : Connected r L S S') (i : ℕ) :
    IsRecord r S i ↔ IsRecord r S' i := by
  induction h with
  | rel _ _ h => exact h.isRecord_iff i
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem Connected.walk_eq (h : Connected r L S S') {i : ℕ} (hi : IsRecord r S i) :
    walk r S' i = walk r S i := by
  induction h with
  | rel _ _ h => exact h.walk_eq hi
  | refl _ => rfl
  | symm _ _ h ih => exact (ih ((Connected.isRecord_iff h i).2 hi)).symm
  | trans _ _ _ h _ ih ih' => exact (ih' ((Connected.isRecord_iff h i).1 hi)).trans (ih hi)

theorem Connected.walk_eq_end (h : Connected r L S S') : walk r S' L = walk r S L := by
  induction h with
  | rel _ _ h => exact h.walk_eq_end
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih'.trans ih

/-- The holes that are determined by the records. -/
def IsHoleSite (r : ℕ) (S : Finset ℕ) (j : ℕ) : Prop :=
  1 ≤ j ∧ ∃ i, IsRecord r S i ∧ j ≤ i ∧ i ≤ j + r

/-- The occupied sites that are determined by the records: the first particle after a record. -/
def IsFirstSite (r : ℕ) (S : Finset ℕ) (j : ℕ) : Prop :=
  1 ≤ j ∧ (j = 1 ∨ IsRecord r S (j - 1)) ∧ ¬IsRecord r S j

theorem IsHoleSite.notMem {j : ℕ} (h : IsHoleSite r S j) : j ∉ S := by
  obtain ⟨h1, i, hi, h2, h3⟩ := h
  exact notMem_of_isRecord hi h1 h2 h3

theorem IsFirstSite.mem {j : ℕ} (h : IsFirstSite r S j) : j ∈ S := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
  exact mem_of_isRecord_pred (by simpa using h2) h3

/-- The holes near a record are frozen. -/
theorem IsHoleSite.frozen {j : ℕ} (h : IsHoleSite r S j) : Frozen r L S j := by
  intro S' hS'
  have h' : IsHoleSite r S' j := by
    obtain ⟨h1, i, hi, h2⟩ := h
    exact ⟨h1, i, (hS'.isRecord_iff i).1 hi, h2⟩
  exact iff_of_false h'.notMem h.notMem

/-- The first particle after a record is frozen. -/
theorem IsFirstSite.frozen {j : ℕ} (h : IsFirstSite r S j) : Frozen r L S j := by
  intro S' hS'
  have h' : IsFirstSite r S' j :=
    ⟨h.1, h.2.1.imp_right (hS'.isRecord_iff _).1, fun h3 ↦ h.2.2 ((hS'.isRecord_iff _).2 h3)⟩
  exact iff_of_true h'.mem h.mem

end LGT.EastModel
