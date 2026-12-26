/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BilayerDimer.FluxFreeFamily
import LGTLean.Models.BilayerDimer.LargestFragment
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Strong fragmentation of the bilayer dimer model without flux

The bilayer dimer model of arXiv:2011.10055v1 has two global conserved quantities on a cylinder with
open ends: the flux `W` and `𝒬 = Σ_φ φ Q_φ` (`main.tex`, line 366; `totalCharge`,
`totalCharge_eq_sum`). On a cylinder of even circumference `2 r` the sector `W = 0`, `𝒬 = 0` has at
least the part `1 / (A (X + 1) ^ 3)` of all states (`exists_card_state_le_sector`). With the bound
of `LGTLean/Models/BilayerDimer/LargestFragment.lean` it follows, for `2 r ≥ 4`, that **every
fragment has an exponentially small part of this sector**, and so of the states with `W = 0`
(`exists_card_fragment_le_sector`, `exists_card_fragment_le_flux_zero`).

**Corrected (false-source, weak fragmentation without flux):** see
`docs/paper-gaps/bilayer_dimer_flux_free_sector.tex`. The source considers a cylinder with open ends and a finite
circumference, with the flips in all plaquettes, and compares the sectors with all states of the
same flux (line 490). It calls the fragmentation strong if the largest part is exponentially
suppressed (line 506). For `W = 0` it concludes from the values of the `Q_φ`, for the length 100 and
the circumference 6, that "the Hilbert space is only *weakly fragmented*" (lines 497 and 503). The
theorem here gives the opposite for every fixed even circumference from 4 on, for the limit of large
length. The labels `Q_φ` do not determine the fragments; the ordered word does more.

The constants depend on the circumference, and the rate that the proof gives is far from the actual
one. Nothing is said for a circumference that grows with the length.

**The lower bound for the sector.** If a closed state follows another one, `W` and `𝒬` add up, since
the charges of a closed state add up to zero (`sum_charge_eq_zero`). The exchange of the layers
changes the sign of both. So any two states of even length with the same `W` and `𝒬` give a state in
the sector, and there are only polynomially many values.
-/

open Finset

namespace LGT.BilayerDimer

variable {r : ℕ} [NeZero r] {X : ℕ}

/-! ### The global charge -/

/-- **The global charge** `𝒬`: the charges of the dimers between the layers, multiplied by the
chirality. -/
def totalCharge (X : ℕ) (s : Occupation (2 * r)) : ℤ :=
  ∑ x ∈ range X, ∑ y, sgn x y * s.h x y * chirality s x y

/-- Neighbouring sites have opposite signs. -/
theorem sum_sgn_mul_add (x : ℕ) (f : ZMod (2 * r) → ℤ) :
    ∑ y, sgn x y * (f y + f (y - 1)) = 0 := by
  have h : ∑ y, sgn x y * f (y - 1) = -∑ y, sgn x y * f y := by
    rw [← sum_neg_distrib, ← Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * r)))]
    refine sum_congr rfl fun y _ ↦ ?_
    simp [sgn_add_one]
  simp only [mul_add, sum_add_distrib, h, add_neg_cancel]

theorem sum_sgn (x : ℕ) : ∑ y : ZMod (2 * r), sgn x y = 0 := by
  have h := sum_sgn_mul_add (r := r) x fun _ ↦ 1
  rw [← sum_mul] at h
  omega

omit [NeZero r] in
theorem abs_sgn (x : ℕ) (y : ZMod (2 * r)) : |sgn x y| = 1 := by
  have := congrArg abs (sgn_mul_self x y)
  rw [abs_mul, abs_one] at this
  nlinarith [abs_nonneg (sgn x y)]

/-- The charges before a column are given by the dimers that arrive there. -/
theorem sum_charge {s : Occupation (2 * r)} (hs : IsState X s) {k : ℕ} (hk : k ≤ X) :
    ∑ x ∈ range k, ∑ y, sgn x y * (s.h x y : ℤ) =
      ∑ y, sgn k y * (left (s.a false) k y : ℤ) := by
  induction k with
  | zero => simp [left]
  | succ k ih =>
    have hk' : k < X := by omega
    have hl (y : ZMod (2 * r)) : left (s.a false) (k + 1) y = s.a false k y := rfl
    have f (y : ZMod (2 * r)) : sgn k y * (s.h k y : ℤ) = sgn k y -
        sgn k y * ((s.b false k y : ℤ) + s.b false k (y - 1)) -
          sgn k y * (left (s.a false) k y : ℤ) - sgn k y * (s.a false k y : ℤ) := by
      have h : (s.a false k y : ℤ) + left (s.a false) k y + s.b false k y +
        s.b false k (y - 1) + s.h k y = 1 := by exact_mod_cast hs.sum_eq_one false k y hk'
      linear_combination sgn k y * h
    rw [sum_range_succ, ih hk'.le, sum_congr rfl fun y _ ↦ f y]
    simp only [sum_sub_distrib, sum_sgn, sum_sgn_mul_add k fun y ↦ (s.b false k y : ℤ), hl,
      sgn_succ, neg_mul, sum_neg_distrib]
    ring

/-- **The charges of a state add up to zero.** -/
theorem sum_charge_eq_zero {s : Occupation (2 * r)} (hs : IsState X s) :
    ∑ x ∈ range X, ∑ y, sgn x y * (s.h x y : ℤ) = 0 := by
  rw [sum_charge hs le_rfl]
  refine sum_eq_zero fun y _ ↦ ?_
  have : left (s.a false) X y = 0 := by
    rcases X with _ | X
    · rfl
    · exact hs.a_eq_zero false X y le_rfl
  simp [this]

omit [NeZero r] in
theorem h_le_one {s : Occupation (2 * r)} (hs : IsState X s) (x : ℕ) (y : ZMod (2 * r)) :
    s.h x y ≤ 1 := by
  by_cases hx : x < X
  · have := hs.sum_eq_one false x y hx
    omega
  · rw [hs.h_eq_zero x y (by omega)]
    omega

omit [NeZero r] in
theorem abs_chirality_le {s : Occupation (2 * r)} (hs : IsState X s) (x : ℕ) (y : ZMod (2 * r)) :
    |chirality s x y| ≤ x := by
  have h1 (k : ℕ) : |crossing s k y| ≤ 1 := by
    have hb (z : Bool) : s.b z k y ≤ 1 := by
      by_cases hk : k < X
      · have := hs.sum_eq_one z k y hk
        omega
      · rw [hs.b_eq_zero z k y (by omega)]
        omega
    have h0 := hb false
    have h1 := hb true
    rw [crossing, abs_mul, abs_sgn, one_mul, abs_le]
    omega
  calc _ ≤ ∑ k ∈ range x, |crossing s k y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range x, 1 := sum_le_sum fun k _ ↦ h1 k
    _ = x := by simp

/-- The relation of the global charge to the subcharges, line 366 of the source. -/
theorem totalCharge_eq_sum {s : Occupation (2 * r)} (hs : IsState X s) :
    totalCharge X s = ∑ φ ∈ Icc (-(X : ℤ)) X, φ * subcharge X s φ := by
  simp only [subcharge, mul_sum]
  rw [sum_comm, totalCharge]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  have hx := mem_range.1 hx
  have h := abs_le.1 (abs_chirality_le hs x y)
  have hmem : chirality s x y ∈ Icc (-(X : ℤ)) X := mem_Icc.2 ⟨by omega, by omega⟩
  rw [sum_eq_single_of_mem _ hmem fun φ _ hφ ↦ by simp [Ne.symm hφ]]
  simp only [ite_true]
  ring

/-- The global charge is conserved. -/
theorem Connected.totalCharge_eq {s s' : State X (2 * r)} (h : Connected X s s') :
    totalCharge X s.val = totalCharge X s'.val := by
  rw [totalCharge_eq_sum s.property, totalCharge_eq_sum s'.property,
    (Connected.conserved h).2]

theorem abs_totalCharge_le {s : Occupation (2 * r)} (hs : IsState X s) :
    |totalCharge X s| ≤ 2 * r * (X : ℤ) ^ 2 := by
  calc _ ≤ ∑ x ∈ range X, |∑ y, sgn x y * s.h x y * chirality s x y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ range X, ∑ _y : ZMod (2 * r), (X : ℤ) := by
        refine sum_le_sum fun x hx ↦ (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ ↦ ?_)
        have h1 := abs_chirality_le hs x y
        have h2 := h_le_one hs x y
        have h3 := mem_range.1 hx
        rw [abs_mul, abs_mul, abs_sgn, one_mul, Nat.abs_cast]
        have h4 : ((s.h x y : ℕ) : ℤ) ≤ 1 := by exact_mod_cast h2
        have h5 : (0 : ℤ) ≤ s.h x y := Nat.cast_nonneg _
        nlinarith [abs_nonneg (chirality s x y)]
    _ = _ := by
        have : Fintype.card (ZMod (2 * r)) = 2 * r := ZMod.card _
        simp [this]
        ring

/-! ### The exchange of the layers -/

/-- The state with the layers exchanged. -/
def swapLayers (s : Occupation (2 * r)) : Occupation (2 * r) where
  a z x y := s.a (!z) x y
  b z x y := s.b (!z) x y
  h x y := s.h x y

omit [NeZero r] in
theorem isState_swapLayers {s : Occupation (2 * r)} (hs : IsState X s) :
    IsState X (swapLayers s) where
  sum_eq_one z x y hx := by
    have : left ((swapLayers s).a z) x y = left (s.a (!z)) x y := by cases x <;> rfl
    rw [this]
    exact hs.sum_eq_one (!z) x y hx
  a_eq_zero z x y hx := hs.a_eq_zero (!z) x y hx
  b_eq_zero z x y hx := hs.b_eq_zero (!z) x y hx
  h_eq_zero x y hx := hs.h_eq_zero x y hx

omit [NeZero r] in
theorem chirality_swapLayers (s : Occupation (2 * r)) (x : ℕ) (y : ZMod (2 * r)) :
    chirality (swapLayers s) x y = -chirality s x y := by
  rw [chirality, chirality, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [crossing, swapLayers, Bool.not_false, Bool.not_true]
  ring

theorem totalCharge_swapLayers (s : Occupation (2 * r)) :
    totalCharge X (swapLayers s) = -totalCharge X s := by
  simp only [totalCharge, chirality_swapLayers, ← sum_neg_distrib]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by simp only [swapLayers]; ring

omit [NeZero r] in
theorem swapLayers_swapLayers (s : Occupation (2 * r)) : swapLayers (swapLayers s) = s := by
  simp [swapLayers]

/-! ### Two states, one after the other -/

/-- The state `s'` after the state `s`. -/
def join (L : ℕ) (s s' : Occupation (2 * r)) : Occupation (2 * r) :=
  glue L 2 fun i ↦ if i = 0 then s else s'

section join

variable {L : ℕ} {s s' : Occupation (2 * r)}

omit [NeZero r] in
theorem isState_join (hL : 0 < L) (hs : IsState L s) (hs' : IsState L s') :
    IsState (L * 2) (join L s s') :=
  isState_glue hL fun i ↦ by split_ifs <;> assumption

omit [NeZero r] in
theorem crossing_join (hL : Even L) {j : ℕ} (hj : j < L) (y : ZMod (2 * r)) :
    crossing (join L s s') j y = crossing s j y ∧
      crossing (join L s s') (L + j) y = crossing s' j y := by
  have h0 := crossing_glue (p := fun i ↦ if i = 0 then s else s') hL
    (show 0 < 2 by norm_num) hj y
  have h1 := crossing_glue (p := fun i ↦ if i = 0 then s else s') hL
    (show 1 < 2 by norm_num) hj y
  rw [mul_zero, zero_add] at h0
  rw [mul_one] at h1
  exact ⟨by simpa [join] using h0, by simpa [join] using h1⟩

omit [NeZero r] in
theorem chirality_join (hL : Even L) {j : ℕ} (hj : j ≤ L) (y : ZMod (2 * r)) :
    chirality (join L s s') j y = chirality s j y ∧
      chirality (join L s s') (L + j) y = flux L s y + chirality s' j y := by
  have h0 {j : ℕ} (hj : j ≤ L) : chirality (join L s s') j y = chirality s j y :=
    sum_congr rfl fun k hk ↦ (crossing_join hL (by have := mem_range.1 hk; omega) y).1
  refine ⟨h0 hj, ?_⟩
  rw [chirality, sum_range_add, ← chirality, h0 le_rfl, flux]
  exact congrArg (chirality s L y + ·)
    (sum_congr rfl fun k hk ↦ (crossing_join hL (by have := mem_range.1 hk; omega) y).2)

omit [NeZero r] in
theorem h_join {j : ℕ} (hj : j < L) (y : ZMod (2 * r)) :
    (join L s s').h j y = s.h j y ∧ (join L s s').h (L + j) y = s'.h j y := by
  have h0 := glue_h (p := fun i ↦ if i = 0 then s else s') (show 0 < 2 by norm_num) hj y
  have h1 := glue_h (p := fun i ↦ if i = 0 then s else s') (show 1 < 2 by norm_num) hj y
  rw [mul_zero, zero_add] at h0
  rw [mul_one] at h1
  exact ⟨by simpa [join] using h0, by simpa [join] using h1⟩

omit [NeZero r] in
theorem flux_join (hL : Even L) :
    flux (L * 2) (join L s s') = flux L s + flux L s' := by
  funext y
  rw [mul_two]
  exact (chirality_join hL le_rfl y).2

theorem flux_const (hs : IsState L s) (y : ZMod (2 * r)) : flux L s y = flux L s 0 := by
  have h (i : ℕ) : flux L s (i : ZMod (2 * r)) = flux L s 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ, flux_add_one hs, ih]
  simpa using h y.val

theorem totalCharge_join (hL : Even L) (hs : IsState L s) (hs' : IsState L s') :
    totalCharge (L * 2) (join L s s') = totalCharge L s + totalCharge L s' := by
  have hsgn (j : ℕ) (y : ZMod (2 * r)) : sgn (L + j) y = sgn j y := by
    simpa using sgn_mul_add hL 1 j y
  rw [totalCharge, mul_two, sum_range_add]
  congr 1
  · refine sum_congr rfl fun j hj ↦ sum_congr rfl fun y _ ↦ ?_
    have hj := mem_range.1 hj
    rw [(h_join hj y).1, (chirality_join hL hj.le y).1]
  · have h1 : ∀ j ∈ range L, (∑ y, sgn (L + j) y * ((join L s s').h (L + j) y : ℤ) *
        chirality (join L s s') (L + j) y) =
        flux L s 0 * (∑ y, sgn j y * (s'.h j y : ℤ)) +
          ∑ y, sgn j y * (s'.h j y : ℤ) * chirality s' j y := by
      intro j hj
      have hj := mem_range.1 hj
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [(h_join hj y).2, (chirality_join hL hj.le y).2, hsgn, flux_const hs]
      ring
    rw [sum_congr rfl h1, sum_add_distrib, ← mul_sum, sum_charge_eq_zero hs', mul_zero, zero_add,
      totalCharge]

omit [NeZero r] in
theorem join_injective {s₁ s₂ s₁' s₂' : State L (2 * r)}
    (h : join L s₁.val s₂.val = join L s₁'.val s₂'.val) : s₁ = s₁' ∧ s₂ = s₂' := by
  have ext' {s s' : State L (2 * r)} (h : ∀ j < L, (∀ z y, s.val.a z j y = s'.val.a z j y) ∧
      (∀ z y, s.val.b z j y = s'.val.b z j y) ∧ ∀ y, s.val.h j y = s'.val.h j y) : s = s' := by
    apply Subtype.ext
    apply Occupation.ext
    · funext z x y
      by_cases hx : x < L
      · exact (h x hx).1 z y
      · rw [s.property.a_eq_zero z x y (by omega), s'.property.a_eq_zero z x y (by omega)]
    · funext z x y
      by_cases hx : x < L
      · exact (h x hx).2.1 z y
      · rw [s.property.b_eq_zero z x y (by omega), s'.property.b_eq_zero z x y (by omega)]
    · funext x y
      by_cases hx : x < L
      · exact (h x hx).2.2 y
      · rw [s.property.h_eq_zero x y (by omega), s'.property.h_eq_zero x y (by omega)]
  have key (i : ℕ) (hi : i < 2) (s s' t t' : Occupation (2 * r)) (h : join L s t = join L s' t') :
      ∀ j < L, (∀ z y, (if i = 0 then s else t).a z j y = (if i = 0 then s' else t').a z j y) ∧
        (∀ z y, (if i = 0 then s else t).b z j y = (if i = 0 then s' else t').b z j y) ∧
          ∀ y, (if i = 0 then s else t).h j y = (if i = 0 then s' else t').h j y := by
    intro j hj
    refine ⟨fun z y ↦ ?_, fun z y ↦ ?_, fun y ↦ ?_⟩
    · have h1 := glue_a (p := fun i ↦ if i = 0 then s else t) hi hj z y
      have h2 := glue_a (p := fun i ↦ if i = 0 then s' else t') hi hj z y
      rw [← h1, ← h2]
      exact congrArg (fun u : Occupation (2 * r) ↦ u.a z (L * i + j) y) h
    · have h1 := glue_b (p := fun i ↦ if i = 0 then s else t) hi hj z y
      have h2 := glue_b (p := fun i ↦ if i = 0 then s' else t') hi hj z y
      rw [← h1, ← h2]
      exact congrArg (fun u : Occupation (2 * r) ↦ u.b z (L * i + j) y) h
    · have h1 := glue_h (p := fun i ↦ if i = 0 then s else t) hi hj y
      have h2 := glue_h (p := fun i ↦ if i = 0 then s' else t') hi hj y
      rw [← h1, ← h2]
      exact congrArg (fun u : Occupation (2 * r) ↦ u.h (L * i + j) y) h
  refine ⟨ext' ?_, ext' ?_⟩
  · simpa using key 0 (by norm_num) _ _ _ _ h
  · simpa using key 1 (by norm_num) _ _ _ _ h

end join

/-! ### One more column -/

/-- The state with one more column, with dimers between the layers only. -/
def extend (X : ℕ) (s : Occupation (2 * r)) : Occupation (2 * r) where
  a z x y := s.a z x y
  b z x y := s.b z x y
  h x y := if x = X then 1 else s.h x y

omit [NeZero r] in
theorem isState_extend {s : Occupation (2 * r)} (hs : IsState X s) :
    IsState (X + 1) (extend X s) where
  sum_eq_one z x y hx := by
    have hl : left ((extend X s).a z) x y = left (s.a z) x y := rfl
    rw [hl]
    by_cases h : x = X
    · subst h
      have h1 : left (s.a z) x y = 0 := by
        rcases x with _ | x
        · rfl
        · exact hs.a_eq_zero z x y le_rfl
      simp [extend, h1, hs.a_eq_zero z x y (by omega), hs.b_eq_zero z x _ le_rfl]
    · simpa [extend, h] using hs.sum_eq_one z x y (by omega)
  a_eq_zero z x y hx := hs.a_eq_zero z x y (by omega)
  b_eq_zero z x y hx := hs.b_eq_zero z x y (by omega)
  h_eq_zero x y hx := by
    have : x ≠ X := by omega
    simp [extend, this, hs.h_eq_zero x y (by omega)]

omit [NeZero r] in
theorem flux_extend {s : Occupation (2 * r)} (hs : IsState X s) :
    flux (X + 1) (extend X s) = flux X s := by
  funext y
  have h : crossing s X y = 0 := by simp [crossing, hs.b_eq_zero _ X y le_rfl]
  change chirality s (X + 1) y = chirality s X y
  rw [chirality, sum_range_succ, h, add_zero, ← chirality]

theorem totalCharge_extend {s : Occupation (2 * r)} (hs : IsState X s) :
    totalCharge (X + 1) (extend X s) = totalCharge X s := by
  have hc (x : ℕ) (y : ZMod (2 * r)) : chirality (extend X s) x y = chirality s x y := rfl
  rw [totalCharge, sum_range_succ, totalCharge]
  have h1 : ∑ y, sgn X y * ((extend X s).h X y : ℤ) * chirality (extend X s) X y = 0 := by
    have h2 (y : ZMod (2 * r)) : chirality s X y = flux X s 0 := flux_const hs y
    have h3 (y : ZMod (2 * r)) : (extend X s).h X y = 1 := by simp [extend]
    simp only [hc, h2, h3, Nat.cast_one, mul_one]
    rw [← sum_mul, sum_sgn, zero_mul]
  rw [h1, add_zero]
  refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y _ ↦ ?_
  have h2 : (extend X s).h x y = s.h x y := by simp [extend, (mem_range.1 hx).ne]
  rw [hc, h2]

/-! ### The number of states in the sector -/

/-- The two global charges of a state. -/
def charges (s : State X (2 * r)) : ℤ × ℤ := (flux X s.val 0, totalCharge X s.val)

/-- **The states with flux and global charge zero.** -/
noncomputable def sector (X : ℕ) : Finset (State X (2 * r)) := {s | charges s = 0}

theorem card_sector_le_succ (X : ℕ) : #(sector (r := r) X) ≤ #(sector (r := r) (X + 1)) := by
  refine card_le_card_of_injOn (fun s ↦ ⟨extend X s.val, isState_extend s.property⟩)
    (fun s hs ↦ ?_) fun s _ s' _ h ↦ ?_
  · have h := (mem_filter.1 hs).2
    refine mem_filter.2 (And.intro (mem_univ _) ?_)
    rw [charges] at h ⊢
    rw [flux_extend s.property, totalCharge_extend s.property, h]
  · have h : extend X s.val = extend X s'.val := congrArg Subtype.val h
    have ha := congrArg Occupation.a h
    have hb := congrArg Occupation.b h
    apply Subtype.ext
    apply Occupation.ext
    · exact ha
    · exact hb
    · funext x y
      by_cases hx : x = X
      · rw [s.property.h_eq_zero x y (by omega), s'.property.h_eq_zero x y (by omega)]
      · have := congrArg (fun u : Occupation (2 * r) ↦ u.h x y) h
        simpa [extend, hx] using this

theorem card_sector_mono {X X' : ℕ} (h : X ≤ X') : #(sector (r := r) X) ≤ #(sector (r := r) X') :=
  monotone_nat_of_le_succ card_sector_le_succ h

/-- **Two states with the same charges give a state in the sector.** -/
theorem card_sq_le_sector {L : ℕ} (hL : Even L) (hL0 : 0 < L) :
    Fintype.card (State L (2 * r)) ^ 2 ≤
      (2 * L + 1) * (4 * r * L ^ 2 + 1) * #(sector (r := r) (L * 2)) := by
  classical
  let K : Finset (ℤ × ℤ) := Icc (-(L : ℤ)) L ×ˢ Icc (-(2 * r * (L : ℤ) ^ 2)) (2 * r * (L : ℤ) ^ 2)
  have hK : #K = (2 * L + 1) * (4 * r * L ^ 2 + 1) := by
    simp only [K, card_product, Int.card_Icc]
    have e : (2 * r * (L : ℤ) ^ 2) = ((2 * r * L ^ 2 : ℕ) : ℤ) := by push_cast; ring
    have e' : 4 * r * L ^ 2 = 2 * (2 * r * L ^ 2) := by ring
    rw [e, e']
    congr 1 <;> omega
  have hmem (s : State L (2 * r)) : charges s ∈ K := by
    refine mem_product.2 (And.intro (mem_Icc.2 ?_) (mem_Icc.2 ?_))
    · exact abs_le.1 (abs_chirality_le s.property L 0)
    · exact abs_le.1 (abs_totalCharge_le s.property)
  have h1 : Fintype.card (State L (2 * r)) = ∑ k ∈ K, #{s : State L (2 * r) | charges s = k} := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise fun s _ ↦ hmem s
  have h2 : ∑ k ∈ K, #{s : State L (2 * r) | charges s = k} ^ 2 ≤ #(sector (r := r) (L * 2)) := by
    have e (k : ℤ × ℤ) : #{s : State L (2 * r) | charges s = k} ^ 2 =
        #{p : State L (2 * r) × State L (2 * r) | charges p.1 = k ∧ charges p.2 = k} := by
      rw [sq, ← card_product]
      congr 1
      ext p
      simp
    simp only [e]
    rw [← card_biUnion]
    · refine card_le_card_of_injOn
        (fun p ↦ ⟨join L p.1.val (swapLayers p.2.val),
          isState_join hL0 p.1.property (isState_swapLayers p.2.property)⟩) (fun p hp ↦ ?_) ?_
      · obtain ⟨k, -, hp⟩ := mem_biUnion.1 hp
        obtain ⟨h1, h2⟩ := (mem_filter.1 hp).2
        have h3 := h1.trans h2.symm
        simp only [charges, Prod.mk.injEq] at h3
        refine mem_filter.2 (And.intro (mem_univ _) ?_)
        refine Prod.ext ?_ ?_
        · have e1 : flux L (swapLayers p.2.val) 0 = -flux L p.2.val 0 :=
            chirality_swapLayers _ L 0
          have e2 := congrFun (flux_join (s := p.1.val) (s' := swapLayers p.2.val) hL) 0
          rw [Pi.add_apply, e1, h3.1, add_neg_cancel] at e2
          exact e2
        · have e2 := totalCharge_join hL p.1.property (isState_swapLayers p.2.property)
          rw [totalCharge_swapLayers, h3.2, add_neg_cancel] at e2
          exact e2
      · intro p _ p' _ h
        have h := congrArg Subtype.val h
        have h1 := join_injective (s₁ := p.1) (s₁' := p'.1)
          (s₂ := ⟨swapLayers p.2.val, isState_swapLayers p.2.property⟩)
          (s₂' := ⟨swapLayers p'.2.val, isState_swapLayers p'.2.property⟩) h
        refine Prod.ext h1.1 (Subtype.ext ?_)
        have h2 := congrArg (fun u : State L (2 * r) ↦ swapLayers u.val) h1.2
        simpa only [swapLayers_swapLayers] using h2
    · intro k _ k' _ hk
      refine Finset.disjoint_left.2 fun p hp hp' ↦ hk ?_
      exact (mem_filter.1 hp).2.1.symm.trans (mem_filter.1 hp').2.1
  calc _ = (∑ k ∈ K, #{s : State L (2 * r) | charges s = k}) ^ 2 := by rw [h1]
    _ ≤ #K * ∑ k ∈ K, #{s : State L (2 * r) | charges s = k} ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by rw [hK]; exact Nat.mul_le_mul_left _ h2

/-! ### Comparison with all states -/

theorem card_paths_add_le (k : ℕ) : #(paths (k + closingLength r) (noMask : Mask r)) ≤
    pathBound r (closingLength r) * pathCount (k + closingLength r) (noMask : Mask r) := by
  have h1 : #(paths (k + closingLength r) (noMask : Mask r)) ≤
      pathBound r (closingLength r) * #(paths k (noMask : Mask r)) := by
    rw [card_eq_sum_ones, sum_paths_add, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun p _ ↦ ?_
    rw [← card_eq_sum_ones]
    exact card_paths_le _ _
  have h2 : #(paths k (noMask : Mask r)) ≤ pathCount (k + closingLength r) (noMask : Mask r) := by
    rw [card_eq_sum_ones, pathCount_add]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨q, hq, he⟩ := exists_closing (reachable_noMask.of_isPath (mem_paths.1 hp).2)
    calc 1 = if endMask (endMask noMask p) q = noMask then 1 else 0 := by rw [ite_eq_left he]
      _ ≤ _ := single_le_sum (f := fun q ↦ if endMask (endMask noMask p) q = noMask then 1 else 0)
        (fun _ _ ↦ Nat.zero_le _) hq
  exact h1.trans (Nat.mul_le_mul_left _ h2)

/-- A constant for the comparison of the numbers of states of different lengths. -/
noncomputable def lengthBound (r : ℕ) [NeZero r] : ℕ :=
  ∑ i ∈ range 4, pathBound r (i + closingLength r)

theorem pathBound_le_lengthBound {i : ℕ} (hi : i < 4) :
    pathBound r (i + closingLength r) ≤ lengthBound r :=
  single_le_sum (f := fun i ↦ pathBound r (i + closingLength r)) (fun _ _ ↦ Nat.zero_le _)
    (mem_range.2 hi)

theorem sum_le_sq {κ : Type*} (S : Finset κ) (f : κ → ℕ) (B N : ℕ) (h1 : ∀ p ∈ S, f p ≤ B * N)
    (h2 : #S ≤ B * N) : ∑ p ∈ S, f p ≤ B ^ 2 * N ^ 2 :=
  calc _ ≤ #S • (B * N) := sum_le_card_nsmul _ _ _ h1
    _ = #S * (B * N) := smul_eq_mul _ _
    _ ≤ B * N * (B * N) := Nat.mul_le_mul_right _ h2
    _ = _ := by ring

theorem card_state_le_sq (k i : ℕ) (hi : i < 4) :
    Fintype.card (State ((k + closingLength r) * 2 + i) (2 * r)) ≤
      lengthBound r ^ 2 * Fintype.card (State (k + closingLength r) (2 * r)) ^ 2 := by
  have h1 : ∀ p ∈ paths (k + closingLength r) (noMask : Mask r),
      pathCount (i + closingLength r + k) (endMask noMask p) ≤
        lengthBound r * pathCount (k + closingLength r) (noMask : Mask r) := by
    intro p hp
    have h := pathCount_le (i + closingLength r) k
      (reachable_noMask.of_isPath (mem_paths.1 hp).2)
    have e : closingLength r + k = k + closingLength r := Nat.add_comm _ _
    rw [e] at h
    exact h.trans (Nat.mul_le_mul_right _ (pathBound_le_lengthBound hi))
  have h2 : #(paths (k + closingLength r) (noMask : Mask r)) ≤
      lengthBound r * pathCount (k + closingLength r) (noMask : Mask r) := by
    have h3 := pathBound_le_lengthBound (r := r) (i := 0) (by norm_num)
    rw [zero_add] at h3
    exact (card_paths_add_le k).trans (Nat.mul_le_mul_right _ h3)
  have h := (pathCount_add (k + closingLength r) (i + closingLength r + k)
    (noMask : Mask r)).le.trans (sum_le_sq _ _ _ _ h1 h2)
  have e : k + closingLength r + (i + closingLength r + k) =
      (k + closingLength r) * 2 + i := by ring
  rw [e, ← card_state, ← card_state] at h
  exact h

omit [NeZero r] in
theorem sector_arith {L i N M B S T : ℕ} (hr : 1 ≤ r) (h1 : M ≤ B ^ 2 * N ^ 2)
    (h2 : N ^ 2 ≤ (2 * L + 1) * (4 * r * L ^ 2 + 1) * S) (h3 : S ≤ T) :
    M ≤ r * B ^ 2 * (L * 2 + i + 1) ^ 3 * T := by
  have e1 : 2 * L + 1 ≤ L * 2 + i + 1 := by omega
  have e2 : 4 * r * L ^ 2 + 1 ≤ r * (L * 2 + i + 1) ^ 2 := by
    have : 4 * L ^ 2 + 1 ≤ (L * 2 + i + 1) ^ 2 := by nlinarith
    calc 4 * r * L ^ 2 + 1 ≤ 4 * r * L ^ 2 + r := Nat.add_le_add_left hr _
      _ = r * (4 * L ^ 2 + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  calc _ ≤ B ^ 2 * N ^ 2 := h1
    _ ≤ B ^ 2 * ((L * 2 + i + 1) * (r * (L * 2 + i + 1) ^ 2) * T) :=
        Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul (Nat.mul_le_mul e1 e2) h3))
    _ = _ := by ring

theorem card_state_le_sector_of_le (X : ℕ) (hX : 2 * closingLength r + 4 ≤ X) :
    Fintype.card (State X (2 * r)) ≤
      r * lengthBound r ^ 2 * (X + 1) ^ 3 * #(sector (r := r) X) := by
  obtain ⟨c, hc⟩ := even_closingLength (r := r)
  obtain ⟨k, i, hk, hk0, hi, hX'⟩ : ∃ k i, Even (k + closingLength r) ∧
      0 < k + closingLength r ∧ i < 4 ∧ X = (k + closingLength r) * 2 + i :=
    ⟨2 * (X / 4) - closingLength r, X % 4, ⟨X / 4, by omega⟩, by omega, by omega, by omega⟩
  subst hX'
  exact sector_arith (Nat.pos_of_ne_zero (NeZero.ne r)) (card_state_le_sq k i hi)
    (card_sq_le_sector hk hk0) (card_sector_mono (Nat.le_add_right _ _))

theorem card_sector_pos (X : ℕ) : 1 ≤ #(sector (r := r) X) := by
  refine le_trans ?_ (card_sector_mono (Nat.zero_le X))
  have h : sector (r := r) 0 = univ := by
    refine filter_true_of_mem fun s _ ↦ ?_
    simp [charges, flux, chirality, totalCharge]
  rw [h, card_univ, card_state]
  rw [pathCount, paths_zero, sum_singleton]
  exact (ite_eq_left (show endMask (noMask : Mask r) [] = noMask from rfl)).ge

/-- **The sector without flux and with global charge zero is large**: it has at least the part
`1 / (A (X + 1) ^ 3)` of all states. -/
theorem exists_card_state_le_sector (r : ℕ) [NeZero r] : ∃ A : ℕ, ∀ X : ℕ,
    Fintype.card (State X (2 * r)) ≤ A * (X + 1) ^ 3 * #(sector (r := r) X) := by
  refine ⟨r * lengthBound r ^ 2 +
    ∑ X ∈ range (2 * closingLength r + 4), Fintype.card (State X (2 * r)), fun X ↦ ?_⟩
  by_cases hX : 2 * closingLength r + 4 ≤ X
  · refine (card_state_le_sector_of_le X hX).trans ?_
    gcongr
    exact Nat.le_add_right _ _
  · have h1 : Fintype.card (State X (2 * r)) ≤
        ∑ X ∈ range (2 * closingLength r + 4), Fintype.card (State X (2 * r)) :=
      single_le_sum (f := fun X ↦ Fintype.card (State X (2 * r))) (fun _ _ ↦ Nat.zero_le _)
        (mem_range.2 (not_le.1 hX))
    have h2 := card_sector_pos (r := r) X
    have h3 : 1 ≤ (X + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    generalize Fintype.card (State X (2 * r)) = N at h1 ⊢
    generalize (∑ X ∈ range (2 * closingLength r + 4), Fintype.card (State X (2 * r))) = M at h1 ⊢
    calc N ≤ (r * lengthBound r ^ 2 + M) * 1 * 1 := by
          rw [mul_one, mul_one]
          exact h1.trans (Nat.le_add_left _ _)
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h2

/-- A polynomial factor does not change an exponential decay. -/
theorem exists_poly_mul_pow_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ σ < 1 ∧ ∀ X : ℕ, ((X : ℝ) + 1) ^ 3 * ρ ^ X ≤ C * σ ^ X := by
  let σ : ℝ := (1 + ρ) / 2
  have hσ0 : 0 < σ := by simp only [σ]; linarith
  have hσ1 : σ < 1 := by simp only [σ]; linarith
  have hτ0 : 0 < ρ / σ := div_pos h0 hσ0
  have hτ1 : ρ / σ < 1 := (div_lt_one hσ0).2 (by simp only [σ]; linarith)
  obtain ⟨M, hM⟩ := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 3
    (by rwa [abs_of_pos hτ0])).bddAbove_range
  have hM0 : 0 < M := by
    have := hM ⟨1, rfl⟩
    simp only [Nat.cast_one, one_pow, one_mul, pow_one] at this
    linarith
  refine ⟨M / (ρ / σ), σ, by positivity, hσ0, hσ1, fun X ↦ ?_⟩
  have h := hM ⟨X + 1, rfl⟩
  simp only [Nat.cast_add, Nat.cast_one] at h
  have e : ρ ^ X = (ρ / σ) ^ X * σ ^ X := by rw [← mul_pow, div_mul_cancel₀ _ hσ0.ne']
  rw [e, ← mul_assoc]
  gcongr
  rw [le_div_iff₀ hτ0, mul_assoc, ← pow_succ]
  exact h

/-- **Strong fragmentation without flux**, on a cylinder of even circumference `2 r ≥ 4`: every
fragment is exponentially small compared with the states with flux zero and global charge zero. -/
theorem exists_card_fragment_le_sector (hr : 2 ≤ r) : ∃ C ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ (X : ℕ) (s : State X (2 * r)),
      ((fragment s).ncard : ℝ) ≤ C * ρ ^ X * #(sector (r := r) X) := by
  obtain ⟨C, ρ, h0, h1, h⟩ := exists_card_fragment_le hr
  obtain ⟨A, hA⟩ := exists_card_state_le_sector r
  obtain ⟨D, σ, hD, hσ0, hσ1, hσ⟩ := exists_poly_mul_pow_le h0 h1
  have key (X : ℕ) (N S : ℕ) (h2 : N ≤ A * (X + 1) ^ 3 * S) :
      C * ρ ^ X * N ≤ |C| * A * D * σ ^ X * S := by
    have h3 : (N : ℝ) ≤ A * (X + 1) ^ 3 * S := by exact_mod_cast h2
    calc C * ρ ^ X * N ≤ |C| * ρ ^ X * (A * (X + 1) ^ 3 * S) := by
          gcongr
          exact le_abs_self C
      _ = |C| * A * (((X : ℝ) + 1) ^ 3 * ρ ^ X) * S := by ring
      _ ≤ |C| * A * (D * σ ^ X) * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hσ X) (by positivity))
            (Nat.cast_nonneg _)
      _ = _ := by ring
  exact ⟨|C| * A * D, σ, hσ0, hσ1, fun X s ↦ (h X s).trans (key X _ _ (hA X))⟩

/-- **Strong fragmentation without flux, compared with all states without flux**, as in the source:
`main.tex`, line 490, compares with the states of the same flux. The case of the source's figure is
`r = 3`. -/
theorem exists_card_fragment_le_flux_zero (hr : 2 ≤ r) : ∃ C ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ (X : ℕ) (s : State X (2 * r)), ((fragment s).ncard : ℝ) ≤
      C * ρ ^ X * #{s' : State X (2 * r) | flux X s'.val 0 = 0} := by
  obtain ⟨C, ρ, h0, h1, h⟩ := exists_card_fragment_le_sector hr
  refine ⟨|C|, ρ, h0, h1, fun X s ↦ (h X s).trans ?_⟩
  have h2 : #(sector (r := r) X) ≤ #{s' : State X (2 * r) | flux X s'.val 0 = 0} :=
    card_le_card fun s' hs' ↦ mem_filter.2
      (And.intro (mem_univ _) (congrArg Prod.fst (mem_filter.1 hs').2))
  gcongr
  exact le_abs_self C

/-- The sector is a union of fragments. -/
theorem fragment_subset_sector {s : State X (2 * r)} (hs : s ∈ sector (r := r) X) :
    fragment s ⊆ ↑(sector (r := r) X) := by
  intro s' h
  have h1 := (mem_filter.1 hs).2
  refine mem_coe.2 (mem_filter.2 (And.intro (mem_univ _) ?_))
  rw [← h1, charges, charges, (Connected.conserved h).1, Connected.totalCharge_eq h]

end LGT.BilayerDimer
