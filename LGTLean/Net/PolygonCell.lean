/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Local independence of singlets on a polygonal cell

A cell consists of `n ≥ 3` inner sites on a cycle and of `n` outer sites, one attached to each inner
site. Every site carries a spin one half. A covering of the inner sites by dimers is given by a
matching `M` of the cycle: the inner sites that `M` leaves out are joined to their outer sites.
The space `ManyBody.PolygonCell.cellSpace M` contains the products of the singlets of the covering
with an arbitrary state of the outer sites that are not covered.

`ManyBody.PolygonCell.iSupIndep_cellSpace` states that these spaces are linearly independent for
every `n ≥ 3`. This is the *local independence property* of arXiv:1101.1621v4, which is conjectured
there for these cells and stated to be verified for `n = 3, 4, 5, 6, 7`:

> we conjecture that all cells where the `n` inner sites form a single polygon, and each inner site
> is linked to exactly one of `n` boundary sites, have the local independence property.
> (`lin_independence_Sep15.tex`, lines 686–689)

The proof evaluates a relation on products of spinors on the inner sites. A singlet vanishes on two
equal spinors. For a matching with at least two edges there are spinors that are equal at the ends
of the edges outside of the matching and different at the ends of its edges; only the matchings
contained in the given one remain. For a single edge the spinors are chosen differently. The proof
allows some coincidences of the outer sites, which `LGTLean/Net/ValenceBondCubic.lean` uses.

The file mentions no gauge theory and is to be moved to QICLean.

## Main results

* `ManyBody.PolygonCell.eq_zero_of_sum_eq_zero`: the independence for amplitudes.
* `ManyBody.PolygonCell.iSupIndep_cellSpace`: the local independence property.
-/

open Finset

noncomputable section

namespace ManyBody.PolygonCell

/-- **The singlet of two spins one half**, not normalized. -/
def singlet (s t : Bool) : ℂ :=
  if s = t then 0 else if s then -1 else 1

theorem singlet_swap (s t : Bool) : singlet t s = -singlet s t := by
  cases s <;> cases t <;> simp [singlet]

/-- The singlet on two spinors. -/
def bracket (u v : Bool → ℂ) : ℂ :=
  u false * v true - u true * v false

theorem bracket_single (s t : Bool) :
    bracket (Pi.single s 1) (Pi.single t 1) = singlet s t := by
  cases s <;> cases t <;> simp [bracket, singlet]

@[simp]
theorem bracket_self (u : Bool → ℂ) : bracket u u = 0 := by
  simp only [bracket]
  ring

variable {n : ℕ}

/-- **A matching of the cycle**: `i ∈ M` stands for the edge between `i` and `i + 1`. -/
def IsMatching (M : Finset (ZMod n)) : Prop :=
  ∀ i ∈ M, i + 1 ∉ M

/-- The factor of the covering at the inner site `i`, on spinors `y`. -/
def factor (M : Finset (ZMod n)) (τ : ZMod n → Bool) (y : ZMod n → Bool → ℂ) (i : ZMod n) : ℂ :=
  if i ∈ M then bracket (y i) (y (i + 1)) else if i - 1 ∈ M then 1
    else bracket (y i) (Pi.single (τ i) 1)

theorem add_one_ne (hn : 3 ≤ n) (i : ZMod n) : i + 1 ≠ i := by
  have : Fact (1 < n) := ⟨by omega⟩
  simp

theorem add_one_add_one_ne (hn : 3 ≤ n) (i : ZMod n) : i + 1 + 1 ≠ i := by
  intro h
  have h1 : ((2 : ℕ) : ZMod n) = 0 := by
    push_cast
    linear_combination h
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 n).mp h1)
  omega

section

variable [NeZero n]

/-- Only one factor depends on the spinor at `i`, and it is linear. -/
theorem exists_factor (hn : 3 ≤ n) {M : Finset (ZMod n)} (hM : IsMatching M) (τ : ZMod n → Bool)
    (y : ZMod n → Bool → ℂ) (i : ZMod n) :
    ∃ c α β : ℂ, ∀ u, ∏ j, factor M τ (Function.update y i u) j =
      c * (α * u false + β * u true) := by
  have hi := add_one_ne hn i
  by_cases h1 : i - 1 ∈ M
  · have h2 : i ∉ M := by simpa using hM _ h1
    have hi' : i - 1 ≠ i := fun h ↦ add_one_ne hn (i - 1) (by rw [sub_add_cancel, h])
    refine ⟨∏ j ∈ univ.erase (i - 1), factor M τ y j, -(y (i - 1) true), y (i - 1) false,
      fun u ↦ ?_⟩
    rw [← mul_prod_erase univ _ (mem_univ (i - 1)), mul_comm]
    congr 1
    · refine prod_congr rfl fun j hj ↦ ?_
      have hj1 : j ≠ i - 1 := (mem_erase.mp hj).1
      have hj2 : j + 1 ≠ i := fun h ↦ hj1 (by rw [← h, add_sub_cancel_right])
      by_cases hji : j = i
      · subst hji
        simp [factor, h2, h1]
      · simp [factor, Function.update_of_ne hji, Function.update_of_ne hj2]
    · simp only [factor, h1, ite_true, sub_add_cancel, Function.update_self,
        Function.update_of_ne hi', bracket]
      ring
  · have key (j : ZMod n) (hj : j ∈ univ.erase i) (u : Bool → ℂ) :
        factor M τ (Function.update y i u) j = factor M τ y j := by
      have hj1 : j ≠ i := (mem_erase.mp hj).1
      by_cases hj2 : j + 1 = i
      · have h3 : j ∉ M := by rwa [← hj2, add_sub_cancel_right] at h1
        simp [factor, h3, Function.update_of_ne hj1]
      · simp [factor, Function.update_of_ne hj1, Function.update_of_ne hj2]
    by_cases h2 : i ∈ M
    · refine ⟨∏ j ∈ univ.erase i, factor M τ y j, y (i + 1) true, -(y (i + 1) false), fun u ↦ ?_⟩
      rw [← mul_prod_erase univ _ (mem_univ i), mul_comm, prod_congr rfl fun j hj ↦ key j hj u]
      congr 1
      simp only [factor, h2, ite_true, Function.update_self, Function.update_of_ne hi, bracket]
      ring
    · refine ⟨∏ j ∈ univ.erase i, factor M τ y j, (Pi.single (τ i) 1 : Bool → ℂ) true,
        -((Pi.single (τ i) 1 : Bool → ℂ) false), fun u ↦ ?_⟩
      rw [← mul_prod_erase univ _ (mem_univ i), mul_comm, prod_congr rfl fun j hj ↦ key j hj u]
      congr 1
      simp only [factor, h1, h2, ite_false, Function.update_self, bracket]
      ring

/-- The product of the singlets of a covering, as a multilinear form in the inner spinors. -/
def form (hn : 3 ≤ n) (M : {M : Finset (ZMod n) // IsMatching M}) (τ : ZMod n → Bool) :
    MultilinearMap (RingHom.id ℂ) (fun _ : ZMod n ↦ Bool → ℂ) ℂ where
  toFun y := ∏ j, factor M.val τ y j
  map_update_add' := by
    intro inst y i u v
    obtain rfl := Subsingleton.elim inst (ZMod.decidableEq n)
    obtain ⟨c, α, β, h⟩ := exists_factor hn M.property τ y i
    simp only [h, Pi.add_apply]
    ring
  map_update_smul' := by
    intro inst y i a u
    obtain rfl := Subsingleton.elim inst (ZMod.decidableEq n)
    obtain ⟨c, α, β, h⟩ := exists_factor hn M.property τ y i
    simp only [h, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The amplitude of the singlets of a covering: `s` are the spins on the inner sites, `τ` those on
the outer sites. -/
def amplitude (M : Finset (ZMod n)) (s τ : ZMod n → Bool) : ℂ :=
  ∏ i, if i ∈ M then singlet (s i) (s (i + 1)) else if i - 1 ∈ M then 1 else singlet (s i) (τ i)

theorem prod_factor_single (M : Finset (ZMod n)) (s τ : ZMod n → Bool) :
    ∏ j, factor M τ (fun i ↦ Pi.single (s i) 1) j = amplitude M s τ := by
  simp only [factor, amplitude, bracket_single]

/-- **Numbers on a cycle that change exactly at the given edges**, if there are at least two. -/
theorem exists_colouring {M : Finset (ZMod n)} (hM : 2 ≤ #M) :
    ∃ z : ZMod n → ℂ, (∀ i, i ∉ M → z (i + 1) = z i) ∧ (∀ i ∈ M, z (i + 1) ≠ z i) ∧
      ∀ i, z i ≠ 0 := by
  set cnt : ℕ → ℕ := fun k ↦ #((range k).filter fun j : ℕ ↦ ((j : ℕ) : ZMod n) ∈ M) with hcnt
  have h1 (k : ℕ) : cnt (k + 1) = cnt k + if (k : ZMod n) ∈ M then 1 else 0 := by
    simp only [hcnt, range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
    · rfl
  have h2 : cnt n = #M := by
    refine card_bij (fun j _ ↦ (j : ZMod n)) (fun j hj ↦ (mem_filter.mp hj).2) ?_ ?_
    · intro a ha b hb hab
      have := congrArg ZMod.val hab
      rwa [ZMod.val_cast_of_lt (mem_range.mp (mem_filter.mp ha).1),
        ZMod.val_cast_of_lt (mem_range.mp (mem_filter.mp hb).1)] at this
    · intro b hb
      exact ⟨b.val, by simp [ZMod.val_lt, hb], by simp⟩
  have h3 (i : ZMod n) : cnt (i + 1).val % #M = cnt (i.val + 1) % #M := by
    rcases lt_or_ge (i.val + 1) n with h | h
    · rw [show (i + 1).val = i.val + 1 from by
        conv_lhs => rw [show i + 1 = ((i.val + 1 : ℕ) : ZMod n) by simp]
        exact ZMod.val_cast_of_lt h]
    · have h4 : i.val + 1 = n := le_antisymm (ZMod.val_lt i) h
      have h5 : i + 1 = 0 := by
        rw [show i + 1 = ((i.val + 1 : ℕ) : ZMod n) by simp, h4, ZMod.natCast_self]
      rw [h4, h2, h5, ZMod.val_zero, Nat.mod_self]
      simp [hcnt]
  refine ⟨fun i ↦ ((cnt i.val % #M + 1 : ℕ) : ℂ), fun i hi ↦ ?_, fun i hi h ↦ ?_, fun i ↦ ?_⟩
  · simp only [h3, h1, ZMod.natCast_val, ZMod.cast_id', id_eq, hi, ite_false, add_zero]
  · have h4 : cnt (i + 1).val % #M + 1 = cnt i.val % #M + 1 := Nat.cast_injective h
    rw [h3, h1] at h4
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq, hi, ite_true] at h4
    have h5 : (cnt i.val + 1) ≡ cnt i.val + 0 [MOD #M] := by
      unfold Nat.ModEq
      simpa using h4
    have h6 := (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ h5))
    have := Nat.le_of_dvd one_pos h6
    omega
  · exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)

variable [DecidablePred (IsMatching (n := n))]

/-- **Independence of the coverings of a polygonal cell, for amplitudes.** The site `i` of the cycle
is joined to the outer site `o i`, and outer sites may coincide: for every edge of the cycle one of
its ends must have an outer site that is not joined to any site off the edge. The coefficient
`ω M` of the covering `M` is a function of the outer spins that does not depend on the covered ones. -/
theorem eq_zero_of_sum_eq_zero {O : Type*} (hn : 3 ≤ n) (o : ZMod n → O)
    (ho : ∀ p, (∀ i, i ≠ p → i ≠ p + 1 → o i ≠ o p) ∨ ∀ i, i ≠ p → i ≠ p + 1 → o i ≠ o (p + 1))
    (ω : {M : Finset (ZMod n) // IsMatching M} → (O → Bool) → ℂ)
    (hω : ∀ M τ τ', (∀ v, (∀ i, i ∉ M.val → i - 1 ∉ M.val → o i ≠ v) → τ v = τ' v) →
      ω M τ = ω M τ')
    (h : ∀ s τ, ∑ M, amplitude M.val s (τ ∘ o) * ω M τ = 0) : ω = 0 := by
  have hy (y : ZMod n → Bool → ℂ) (τ : O → Bool) :
      ∑ M : {M : Finset (ZMod n) // IsMatching M}, (∏ j, factor M.val (τ ∘ o) y j) * ω M τ = 0 := by
    have h1 : ∑ M : {M : Finset (ZMod n) // IsMatching M}, ω M τ • form hn M (τ ∘ o) = 0 := by
      refine Module.Basis.ext_multilinear (fun _ ↦ Pi.basisFun ℂ Bool) fun s ↦ ?_
      simp only [sum_apply, smul_apply, form,
        MultilinearMap.coe_mk, Pi.basisFun_apply, smul_eq_mul, zero_apply]
      rw [← h s τ]
      exact sum_congr rfl fun M _ ↦ by rw [prod_factor_single, mul_comm]
    have h2 := DFunLike.congr_fun h1 y
    simp only [sum_apply, smul_apply, form,
      MultilinearMap.coe_mk, smul_eq_mul, zero_apply] at h2
    rw [← h2]
    exact sum_congr rfl fun M _ ↦ mul_comm _ _
  have key (k : ℕ) : ∀ M : {M : Finset (ZMod n) // IsMatching M}, #M.val = k → ω M = 0 := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro M hk
    funext τ
    -- it suffices to find spinors on which only `M` and smaller matchings remain
    have fin (y : ZMod n → Bool → ℂ) (τ' : O → Bool)
        (h1 : ∀ M', M' ≠ M → (∏ j, factor M'.val (τ' ∘ o) y j) = 0 ∨ ω M' = 0)
        (h2 : (∏ j, factor M.val (τ' ∘ o) y j) ≠ 0) : ω M τ' = 0 := by
      have h3 := hy y τ'
      rw [sum_eq_single M (fun M' _ hM' ↦ by rcases h1 M' hM' with h | h <;> simp [h])
        (by simp)] at h3
      exact (mul_eq_zero.mp h3).resolve_left h2
    by_cases h1 : #M.val = 1
    · obtain ⟨p, hp⟩ := card_eq_one.mp h1
      have hp1 := add_one_ne hn p
      have hp2 := add_one_add_one_ne hn p
      -- `q` is the end with an outer site of its own, `r` the other end
      obtain ⟨q, r, hqr, hq⟩ : ∃ q r, (q = p ∧ r = p + 1 ∨ q = p + 1 ∧ r = p) ∧
          ∀ i, i ≠ p → i ≠ p + 1 → o i ≠ o q := by
        rcases ho p with h2 | h2
        exacts [⟨p, p + 1, Or.inl ⟨rfl, rfl⟩, h2⟩, ⟨p + 1, p, Or.inr ⟨rfl, rfl⟩, h2⟩]
      have hne : q ≠ r := by rcases hqr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hp1, hp1.symm]
      set a : Bool → ℂ := Pi.single (τ (o q)) 1 with ha
      set b : Bool → ℂ := Pi.single (!τ (o q)) 1 with hb
      set τ' : O → Bool := fun v ↦
        open Classical in if ∃ i, i ≠ p ∧ i ≠ p + 1 ∧ o i = v then !τ (o q) else τ v with hτ'
      have hτq : τ' (o q) = τ (o q) := by
        simp only [hτ']
        rw [ite_eq_right]
        rintro ⟨i, h3, h4, h5⟩
        exact hq i h3 h4 h5
      have hτi (i : ZMod n) (h3 : i ≠ p) (h4 : i ≠ p + 1) : τ' (o i) = !τ (o q) := by
        simp only [hτ']
        rw [ite_eq_left ⟨i, h3, h4, rfl⟩]
      set y : ZMod n → Bool → ℂ := fun i ↦ if i = r then b else a with hyd
      have hab : bracket a b ≠ 0 := by
        rw [ha, hb, bracket_single]
        cases τ (o q) <;> simp [singlet]
      have hba : bracket b a ≠ 0 := by
        rw [ha, hb, bracket_single]
        cases τ (o q) <;> simp [singlet]
      rw [hω M τ τ' fun v hv ↦ ?_]
      · refine fin y τ' (fun M' hM' ↦ Or.inl ?_) ?_
        · by_cases h2 : ∃ j ∈ M'.val, j ≠ r ∧ j + 1 ≠ r
          · obtain ⟨j, hj, h3, h4⟩ := h2
            refine prod_eq_zero (mem_univ j) ?_
            simp [factor, hj, hyd, h3, h4]
          · push Not at h2
            have hr (j : ZMod n) (hj : j ∈ M'.val) : j = r ∨ j + 1 = r := by
              by_cases h3 : j = r
              exacts [Or.inl h3, Or.inr (h2 j hj h3)]
            have h3 : p ∉ M'.val := by
              intro h3
              apply hM'
              ext j
              rw [hp, mem_singleton]
              refine ⟨fun hj ↦ ?_, fun hj ↦ hj ▸ h3⟩
              by_contra h4
              rcases hqr with ⟨-, rfl⟩ | ⟨-, rfl⟩
              · rcases hr j hj with h5 | h5
                · exact M'.property p h3 (h5 ▸ hj)
                · exact h4 (add_right_cancel h5)
              · rcases hr j hj with h5 | h5
                · exact h4 h5
                · exact M'.property j hj (h5 ▸ h3)
            have h4 : q ∉ M'.val ∧ q - 1 ∉ M'.val := by
              rcases hqr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · refine ⟨h3, fun h4 ↦ ?_⟩
                rcases hr _ h4 with h5 | h5
                · exact hp2 (by rw [← h5, sub_add_cancel])
                · rw [sub_add_cancel] at h5
                  exact hp1 h5.symm
              · refine ⟨fun h4 ↦ ?_, by simpa using h3⟩
                rcases hr _ h4 with h5 | h5
                exacts [hp1 h5, hp2 h5]
            refine prod_eq_zero (mem_univ q) ?_
            simp only [factor, h4, ite_false, hyd, hne, Function.comp_apply, hτq]
            exact bracket_self _
        · refine prod_ne_zero_iff.mpr fun j _ ↦ ?_
          simp only [factor, hp, mem_singleton]
          split_ifs with h2 h3
          · subst h2
            rcases hqr with ⟨-, rfl⟩ | ⟨-, rfl⟩
            · simpa [hyd, hp1.symm] using hab
            · simpa [hyd, hp1] using hba
          · exact one_ne_zero
          · have h4 : j ≠ p + 1 := fun h ↦ h3 (by rw [h, add_sub_cancel_right])
            have h5 : j ≠ r := by rcases hqr with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
            simpa only [hyd, h5, ite_false, Function.comp_apply, hτi j h2 h4] using hab
      · simp only [hτ']
        rw [ite_eq_right]
        rintro ⟨i, h3, h4, h5⟩
        refine hv i ?_ ?_ h5
        · rwa [hp, mem_singleton]
        · rw [hp, mem_singleton, sub_eq_iff_eq_add]
          exact h4
    · obtain ⟨z, hz1, hz2, hz3⟩ : ∃ z : ZMod n → ℂ, (∀ i, i ∉ M.val → z (i + 1) = z i) ∧
          (∀ i ∈ M.val, z (i + 1) ≠ z i) ∧ ∀ i, z i ≠ 0 := by
        rcases Nat.eq_zero_or_pos #M.val with h2 | h2
        · exact ⟨fun _ ↦ 1, by simp, by simp [card_eq_zero.mp h2], by simp⟩
        · exact exists_colouring (by omega)
      refine fin (fun i s ↦ if s then z i else 1) τ (fun M' hM' ↦ ?_) ?_
      · by_cases h2 : M'.val ⊆ M.val
        · right
          refine ih _ ?_ M' rfl
          rw [← hk]
          exact card_lt_card (h2.ssubset_of_ne fun h ↦ hM' (Subtype.ext h))
        · left
          obtain ⟨j, hj, h3⟩ := not_subset.mp h2
          refine prod_eq_zero (mem_univ j) ?_
          simp [factor, hj, hz1 j h3]
      · refine prod_ne_zero_iff.mpr fun j _ ↦ ?_
        simp only [factor, Function.comp_apply]
        split_ifs with h2 h3
        · simpa [bracket, sub_eq_zero] using hz2 j h2
        · exact one_ne_zero
        · cases τ (o j) <;> simp [bracket, hz3]
  funext M
  exact key _ M rfl

end

/-- **The local space of a covering**: the products of its singlets with an arbitrary state of the
outer sites that are not covered. The first argument of a wave function is the configuration of the
inner spins, the second that of the outer spins. -/
def cellSpace [NeZero n] (M : Finset (ZMod n)) :
    Submodule ℂ ((ZMod n → Bool) → (ZMod n → Bool) → ℂ) where
  carrier := {φ | ∃ ω : (ZMod n → Bool) → ℂ,
    (∀ τ τ', (∀ i, i ∈ M ∨ i - 1 ∈ M → τ i = τ' i) → ω τ = ω τ') ∧
      ∀ s τ, φ s τ = amplitude M s τ * ω τ}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro φ ψ ⟨ω, h1, h2⟩ ⟨ω', h3, h4⟩
    refine ⟨ω + ω', fun τ τ' h ↦ ?_, fun s τ ↦ ?_⟩
    · simp only [Pi.add_apply, h1 τ τ' h, h3 τ τ' h]
    · simp only [Pi.add_apply, h2, h4, mul_add]
  smul_mem' := by
    rintro c φ ⟨ω, h1, h2⟩
    refine ⟨c • ω, fun τ τ' h ↦ ?_, fun s τ ↦ ?_⟩
    · simp only [Pi.smul_apply, h1 τ τ' h]
    · simp only [Pi.smul_apply, h2, smul_eq_mul]
      ring

/-- **The local independence property of the polygonal cells** with `n ≥ 3` inner sites: the sum of
the local spaces of the coverings is direct. Conjectured in arXiv:1101.1621v4, lines 686–689 of the
source. -/
theorem iSupIndep_cellSpace [NeZero n] (hn : 3 ≤ n) :
    iSupIndep fun M : {M : Finset (ZMod n) // IsMatching M} ↦ cellSpace M.val := by
  classical
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mpr fun S φ hφ h ↦ ?_
  choose! ω h1 h2 using hφ
  have h3 := eq_zero_of_sum_eq_zero hn id (fun p ↦ Or.inl fun i hi _ ↦ hi)
    (fun M ↦ if M ∈ S then ω M else 0) (fun M τ τ' hτ ↦ ?_) (fun s τ ↦ ?_)
  · intro M hM
    have h4 := congrFun h3 M
    simp only [hM, ite_true, Pi.zero_apply] at h4
    funext s τ
    rw [h2 M hM, h4]
    simp
  · split_ifs with hM
    · refine h1 M hM τ τ' fun i hi ↦ hτ i fun j hj hj' hji ↦ ?_
      obtain rfl : j = i := hji
      exact hi.elim hj hj'
    · rfl
  · have h4 : ∑ M ∈ S, φ M s τ = 0 := by
      simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun (congrFun h s) τ
    rw [← h4, ← sum_subset (subset_univ S) fun M _ hM ↦ by simp [hM]]
    exact sum_congr rfl fun M hM ↦ by rw [h2 M hM, ite_eq_left hM, Function.comp_id]

end ManyBody.PolygonCell
