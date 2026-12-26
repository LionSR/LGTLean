/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BilayerDimer.LargestFragment

/-!
# Strong fragmentation of the bilayer dimer model without flux

The bilayer dimer model of arXiv:2011.10055v1 has two global conserved quantities on an open
cylinder: the flux `W` and `𝒬 = Σ_φ φ Q_φ` (`main.tex`, line 366; `totalCharge`,
`totalCharge_eq_sum`). On the cylinder of circumference 4 the sector `W = 0`, `𝒬 = 0` has at least
the part `1 / (A (X + 1) ^ 3)` of all states (`card_state_le_sector`). With the bound of
`LGTLean/Models/BilayerDimer/LargestFragment.lean` it follows that **in this sector every fragment
has an exponentially small part of the states** (`exists_card_fragment_le_sector`).

This is strong fragmentation without flux at this circumference. The source concludes from the
values of the `Q_φ`, for the circumference 6, that "the Hilbert space is only weakly fragmented"
without flux (line 503).

**Scope restriction (circumference 4):** the circumference 6 of the figure in the source is not
treated here; see `docs/paper-gaps/bilayer_dimer_flux_free_sector.tex`, and
`docs/conjectures/bilayer_dimer_flux_free.md` for an argument on paper. Nothing is said for a
circumference that grows with the length.

**The lower bound for the sector.** If a closed state follows another one, `W` and `𝒬` add up, since
the charges of a closed state add up to zero (`sum_charge_eq_zero`). The exchange of the layers
changes the sign of both. So any two states of even length with the same `W` and `𝒬` give a state in
the sector, and there are only polynomially many values.
-/

open Finset

namespace LGT.BilayerDimer

variable {X : ℕ}

/-! ### The global charge -/

/-- **The global charge** `𝒬`: the charges of the dimers between the layers, multiplied by the
chirality. -/
def totalCharge (X : ℕ) (s : Occupation 4) : ℤ :=
  ∑ x ∈ range X, ∑ y, sgn x y * s.h x y * chirality s x y

theorem sum_zmod4 (f : ZMod 4 → ℤ) : ∑ y, f y = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f

theorem sgn_values (x : ℕ) :
    sgn x (1 : ZMod 4) = -sgn x (0 : ZMod 4) ∧ sgn x (2 : ZMod 4) = sgn x (0 : ZMod 4) ∧
      sgn x (3 : ZMod 4) = -sgn x (0 : ZMod 4) := by
  have h1 := sgn_add_one (m := 2) x (0 : ZMod 4)
  have h2 := sgn_add_one (m := 2) x (1 : ZMod 4)
  have h3 := sgn_add_one (m := 2) x (2 : ZMod 4)
  have e1 : (0 + 1 : ZMod 4) = 1 := by decide
  have e2 : (1 + 1 : ZMod 4) = 2 := by decide
  have e3 : (2 + 1 : ZMod 4) = 3 := by decide
  rw [e1] at h1
  rw [e2, h1, neg_neg] at h2
  rw [e3, h2] at h3
  exact ⟨h1, h2, h3⟩

theorem abs_sgn (x : ℕ) (y : ZMod 4) : |sgn x y| = 1 := by
  have := congrArg abs (sgn_mul_self x y)
  rw [abs_mul, abs_one] at this
  nlinarith [abs_nonneg (sgn x y)]

/-- The charges before a column are given by the dimers that arrive there. -/
theorem sum_charge {s : Occupation 4} (hs : IsState X s) {k : ℕ} (hk : k ≤ X) :
    ∑ x ∈ range k, ∑ y, sgn x y * (s.h x y : ℤ) =
      ∑ y, sgn k y * (left (s.a false) k y : ℤ) := by
  induction k with
  | zero => simp [left]
  | succ k ih =>
    have hk' : k < X := by omega
    have e0 : (0 - 1 : ZMod 4) = 3 := by decide
    have e1 : (1 - 1 : ZMod 4) = 0 := by decide
    have e2 : (2 - 1 : ZMod 4) = 1 := by decide
    have e3 : (3 - 1 : ZMod 4) = 2 := by decide
    have f (y : ZMod 4) : (s.a false k y : ℤ) + left (s.a false) k y + s.b false k y +
        s.b false k (y - 1) + s.h k y = 1 := by exact_mod_cast hs.sum_eq_one false k y hk'
    have f0 := f 0
    have f1 := f 1
    have f2 := f 2
    have f3 := f 3
    rw [e0] at f0
    rw [e1] at f1
    rw [e2] at f2
    rw [e3] at f3
    obtain ⟨g1, g2, g3⟩ := sgn_values k
    have hl (y : ZMod 4) : left (s.a false) (k + 1) y = s.a false k y := rfl
    rw [sum_range_succ, ih hk'.le, sum_zmod4, sum_zmod4, sum_zmod4]
    simp only [hl, sgn_succ, g1, g2, g3]
    linear_combination sgn k (0 : ZMod 4) * (f0 - f1 + f2 - f3)

/-- **The charges of a state add up to zero.** -/
theorem sum_charge_eq_zero {s : Occupation 4} (hs : IsState X s) :
    ∑ x ∈ range X, ∑ y, sgn x y * (s.h x y : ℤ) = 0 := by
  rw [sum_charge hs le_rfl]
  refine sum_eq_zero fun y _ ↦ ?_
  have : left (s.a false) X y = 0 := by
    rcases X with _ | X
    · rfl
    · exact hs.a_eq_zero false X y le_rfl
  simp [this]

theorem h_le_one {s : Occupation 4} (hs : IsState X s) (x : ℕ) (y : ZMod 4) : s.h x y ≤ 1 := by
  by_cases hx : x < X
  · have := hs.sum_eq_one false x y hx
    omega
  · rw [hs.h_eq_zero x y (by omega)]
    omega

theorem abs_chirality_le {s : Occupation 4} (hs : IsState X s) (x : ℕ) (y : ZMod 4) :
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
theorem totalCharge_eq_sum {s : Occupation 4} (hs : IsState X s) :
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
theorem Connected.totalCharge_eq {s s' : State X 4} (h : Connected X s s') :
    totalCharge X s.val = totalCharge X s'.val := by
  rw [totalCharge_eq_sum s.property, totalCharge_eq_sum s'.property,
    (Connected.conserved (m := 2) h).2]

theorem abs_totalCharge_le {s : Occupation 4} (hs : IsState X s) :
    |totalCharge X s| ≤ 4 * (X : ℤ) ^ 2 := by
  calc _ ≤ ∑ x ∈ range X, |∑ y, sgn x y * s.h x y * chirality s x y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ range X, ∑ _y : ZMod 4, (X : ℤ) := by
        refine sum_le_sum fun x hx ↦ (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ ↦ ?_)
        have h1 := abs_chirality_le hs x y
        have h2 := h_le_one hs x y
        have h3 := mem_range.1 hx
        rw [abs_mul, abs_mul, abs_sgn, one_mul, Nat.abs_cast]
        have h4 : ((s.h x y : ℕ) : ℤ) ≤ 1 := by exact_mod_cast h2
        have h5 : (0 : ℤ) ≤ s.h x y := Nat.cast_nonneg _
        nlinarith [abs_nonneg (chirality s x y)]
    _ = _ := by
        have : Fintype.card (ZMod 4) = 4 := ZMod.card 4
        simp [this]
        ring

/-! ### The exchange of the layers -/

/-- The state with the layers exchanged. -/
def swapLayers (s : Occupation 4) : Occupation 4 where
  a z x y := s.a (!z) x y
  b z x y := s.b (!z) x y
  h x y := s.h x y

theorem isState_swapLayers {s : Occupation 4} (hs : IsState X s) : IsState X (swapLayers s) where
  sum_eq_one z x y hx := by
    have : left ((swapLayers s).a z) x y = left (s.a (!z)) x y := by cases x <;> rfl
    rw [this]
    exact hs.sum_eq_one (!z) x y hx
  a_eq_zero z x y hx := hs.a_eq_zero (!z) x y hx
  b_eq_zero z x y hx := hs.b_eq_zero (!z) x y hx
  h_eq_zero x y hx := hs.h_eq_zero x y hx

theorem chirality_swapLayers (s : Occupation 4) (x : ℕ) (y : ZMod 4) :
    chirality (swapLayers s) x y = -chirality s x y := by
  rw [chirality, chirality, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [crossing, swapLayers, Bool.not_false, Bool.not_true]
  ring

theorem totalCharge_swapLayers (s : Occupation 4) :
    totalCharge X (swapLayers s) = -totalCharge X s := by
  simp only [totalCharge, chirality_swapLayers, ← sum_neg_distrib]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by simp only [swapLayers]; ring

theorem swapLayers_swapLayers (s : Occupation 4) : swapLayers (swapLayers s) = s := by
  simp [swapLayers]

/-! ### Two states, one after the other -/

/-- The state `s'` after the state `s`. -/
def join (L : ℕ) (s s' : Occupation 4) : Occupation 4 := glue L 2 fun i ↦ if i = 0 then s else s'

section join

variable {L : ℕ} {s s' : Occupation 4}

theorem isState_join (hL : 0 < L) (hs : IsState L s) (hs' : IsState L s') :
    IsState (L * 2) (join L s s') :=
  isState_glue hL fun i ↦ by split_ifs <;> assumption

theorem crossing_join (hL : Even L) {j : ℕ} (hj : j < L) (y : ZMod 4) :
    crossing (join L s s') j y = crossing s j y ∧
      crossing (join L s s') (L + j) y = crossing s' j y := by
  have h0 := crossing_glue (p := fun i ↦ if i = 0 then s else s') hL
    (show 0 < 2 by norm_num) hj y
  have h1 := crossing_glue (p := fun i ↦ if i = 0 then s else s') hL
    (show 1 < 2 by norm_num) hj y
  rw [mul_zero, zero_add] at h0
  rw [mul_one] at h1
  exact ⟨by simpa [join] using h0, by simpa [join] using h1⟩

theorem chirality_join (hL : Even L) {j : ℕ} (hj : j ≤ L) (y : ZMod 4) :
    chirality (join L s s') j y = chirality s j y ∧
      chirality (join L s s') (L + j) y = flux L s y + chirality s' j y := by
  have h0 {j : ℕ} (hj : j ≤ L) : chirality (join L s s') j y = chirality s j y :=
    sum_congr rfl fun k hk ↦ (crossing_join hL (by have := mem_range.1 hk; omega) y).1
  refine ⟨h0 hj, ?_⟩
  rw [chirality, sum_range_add, ← chirality, h0 le_rfl, flux]
  exact congrArg (chirality s L y + ·)
    (sum_congr rfl fun k hk ↦ (crossing_join hL (by have := mem_range.1 hk; omega) y).2)

theorem h_join {j : ℕ} (hj : j < L) (y : ZMod 4) :
    (join L s s').h j y = s.h j y ∧ (join L s s').h (L + j) y = s'.h j y := by
  have h0 := glue_h (p := fun i ↦ if i = 0 then s else s') (show 0 < 2 by norm_num) hj y
  have h1 := glue_h (p := fun i ↦ if i = 0 then s else s') (show 1 < 2 by norm_num) hj y
  rw [mul_zero, zero_add] at h0
  rw [mul_one] at h1
  exact ⟨by simpa [join] using h0, by simpa [join] using h1⟩

theorem flux_join (hL : Even L) :
    flux (L * 2) (join L s s') = flux L s + flux L s' := by
  funext y
  rw [mul_two]
  exact (chirality_join hL le_rfl y).2

theorem flux_const (hs : IsState L s) (y : ZMod 4) : flux L s y = flux L s 0 := by
  have h (i : ℕ) : flux L s (i : ZMod 4) = flux L s 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ, flux_add_one (m := 2) hs, ih]
  simpa using h y.val

theorem totalCharge_join (hL : Even L) (hs : IsState L s) (hs' : IsState L s') :
    totalCharge (L * 2) (join L s s') = totalCharge L s + totalCharge L s' := by
  have hsgn (j : ℕ) (y : ZMod 4) : sgn (L + j) y = sgn j y := by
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

theorem join_injective {s₁ s₂ s₁' s₂' : State L 4}
    (h : join L s₁.val s₂.val = join L s₁'.val s₂'.val) : s₁ = s₁' ∧ s₂ = s₂' := by
  have ext' {s s' : State L 4} (h : ∀ j < L, (∀ z y, s.val.a z j y = s'.val.a z j y) ∧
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
  have key (i : ℕ) (hi : i < 2) (s s' t t' : Occupation 4) (h : join L s t = join L s' t') :
      ∀ j < L, (∀ z y, (if i = 0 then s else t).a z j y = (if i = 0 then s' else t').a z j y) ∧
        (∀ z y, (if i = 0 then s else t).b z j y = (if i = 0 then s' else t').b z j y) ∧
          ∀ y, (if i = 0 then s else t).h j y = (if i = 0 then s' else t').h j y := by
    intro j hj
    refine ⟨fun z y ↦ ?_, fun z y ↦ ?_, fun y ↦ ?_⟩
    · have h1 := glue_a (p := fun i ↦ if i = 0 then s else t) hi hj z y
      have h2 := glue_a (p := fun i ↦ if i = 0 then s' else t') hi hj z y
      rw [← h1, ← h2]
      exact congrArg (fun u : Occupation 4 ↦ u.a z (L * i + j) y) h
    · have h1 := glue_b (p := fun i ↦ if i = 0 then s else t) hi hj z y
      have h2 := glue_b (p := fun i ↦ if i = 0 then s' else t') hi hj z y
      rw [← h1, ← h2]
      exact congrArg (fun u : Occupation 4 ↦ u.b z (L * i + j) y) h
    · have h1 := glue_h (p := fun i ↦ if i = 0 then s else t) hi hj y
      have h2 := glue_h (p := fun i ↦ if i = 0 then s' else t') hi hj y
      rw [← h1, ← h2]
      exact congrArg (fun u : Occupation 4 ↦ u.h (L * i + j) y) h
  refine ⟨ext' ?_, ext' ?_⟩
  · simpa using key 0 (by norm_num) _ _ _ _ h
  · simpa using key 1 (by norm_num) _ _ _ _ h

end join

/-! ### One more column -/

/-- The state with one more column, with dimers between the layers only. -/
def extend (X : ℕ) (s : Occupation 4) : Occupation 4 where
  a z x y := s.a z x y
  b z x y := s.b z x y
  h x y := if x = X then 1 else s.h x y

theorem isState_extend {s : Occupation 4} (hs : IsState X s) : IsState (X + 1) (extend X s) where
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

theorem flux_extend {s : Occupation 4} (hs : IsState X s) :
    flux (X + 1) (extend X s) = flux X s := by
  funext y
  have h : crossing s X y = 0 := by simp [crossing, hs.b_eq_zero _ X y le_rfl]
  change chirality s (X + 1) y = chirality s X y
  rw [chirality, sum_range_succ, h, add_zero, ← chirality]

theorem totalCharge_extend {s : Occupation 4} (hs : IsState X s) :
    totalCharge (X + 1) (extend X s) = totalCharge X s := by
  have hc (x : ℕ) (y : ZMod 4) : chirality (extend X s) x y = chirality s x y := rfl
  rw [totalCharge, sum_range_succ, totalCharge]
  have h1 : ∑ y, sgn X y * ((extend X s).h X y : ℤ) * chirality (extend X s) X y = 0 := by
    have h2 (y : ZMod 4) : chirality s X y = flux X s 0 := flux_const hs y
    obtain ⟨g1, g2, g3⟩ := sgn_values X
    have h3 (y : ZMod 4) : (extend X s).h X y = 1 := by simp [extend]
    simp only [hc, h2, h3]
    rw [sum_zmod4, g1, g2, g3]
    ring
  rw [h1, add_zero]
  refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y _ ↦ ?_
  have h2 : (extend X s).h x y = s.h x y := by simp [extend, (mem_range.1 hx).ne]
  rw [hc, h2]

/-! ### The number of states in the sector -/

/-- The two global charges of a state. -/
def charges (s : State X 4) : ℤ × ℤ := (flux X s.val 0, totalCharge X s.val)

/-- **The states with flux and global charge zero.** -/
noncomputable def sector (X : ℕ) : Finset (State X 4) := {s | charges s = 0}

theorem card_sector_le_succ (X : ℕ) : #(sector X) ≤ #(sector (X + 1)) := by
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
      · have := congrArg (fun u : Occupation 4 ↦ u.h x y) h
        simpa [extend, hx] using this

theorem card_sector_mono {X X' : ℕ} (h : X ≤ X') : #(sector X) ≤ #(sector X') :=
  monotone_nat_of_le_succ card_sector_le_succ h

/-- **Two states with the same charges give a state in the sector.** -/
theorem card_sq_le_sector {L : ℕ} (hL : Even L) (hL0 : 0 < L) :
    Fintype.card (State L 4) ^ 2 ≤ (2 * L + 1) * (8 * L ^ 2 + 1) * #(sector (L * 2)) := by
  classical
  let K : Finset (ℤ × ℤ) := Icc (-(L : ℤ)) L ×ˢ Icc (-(4 * (L : ℤ) ^ 2)) (4 * (L : ℤ) ^ 2)
  have hK : #K = (2 * L + 1) * (8 * L ^ 2 + 1) := by
    simp only [K, card_product, Int.card_Icc]
    rw [← Nat.cast_pow]
    congr 1 <;> omega
  have hmem (s : State L 4) : charges s ∈ K := by
    refine mem_product.2 (And.intro (mem_Icc.2 ?_) (mem_Icc.2 ?_))
    · exact abs_le.1 (abs_chirality_le s.property L 0)
    · exact abs_le.1 (abs_totalCharge_le s.property)
  have h1 : Fintype.card (State L 4) = ∑ k ∈ K, #{s : State L 4 | charges s = k} := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise fun s _ ↦ hmem s
  have h2 : ∑ k ∈ K, #{s : State L 4 | charges s = k} ^ 2 ≤ #(sector (L * 2)) := by
    have e (k : ℤ × ℤ) : #{s : State L 4 | charges s = k} ^ 2 =
        #{p : State L 4 × State L 4 | charges p.1 = k ∧ charges p.2 = k} := by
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
        have h2 := congrArg (fun u : State L 4 ↦ swapLayers u.val) h1.2
        simpa only [swapLayers_swapLayers] using h2
    · intro k _ k' _ hk
      refine Finset.disjoint_left.2 fun p hp hp' ↦ hk ?_
      exact (mem_filter.1 hp).2.1.symm.trans (mem_filter.1 hp').2.1
  calc _ = (∑ k ∈ K, #{s : State L 4 | charges s = k}) ^ 2 := by rw [h1]
    _ ≤ #K * ∑ k ∈ K, #{s : State L 4 | charges s = k} ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by rw [hK]; exact Nat.mul_le_mul_left _ h2

/-! ### Comparison with all states -/

/-- A number of sequences of at most 5 columns that is not exceeded after any mask. -/
def stepBound : ℕ := (range 6).sup fun j ↦ univ.sup fun m ↦ #(paths j m)

theorem card_paths_le {j : ℕ} (hj : j < 6) (m : Mask) : #(paths j m) ≤ stepBound :=
  (le_sup (f := fun m ↦ #(paths j m)) (mem_univ m)).trans
    (le_sup (f := fun j ↦ univ.sup fun m ↦ #(paths j m)) (mem_range.2 hj))

-- the bound is a number that must not be computed
attribute [irreducible] stepBound

theorem pathCount_step_le {j : ℕ} (hj : j < 6) (k : ℕ) {m : Mask} (hm : Balanced m) :
    pathCount (j + k) m ≤ stepBound * pathCount (2 + k) noMask := by
  have h1 {m' : Mask} (hm' : Balanced m') : pathCount k m' ≤ pathCount (2 + k) noMask := by
    obtain ⟨q, hq, he⟩ := exists_opening hm'
    rw [pathCount_add, ← he]
    exact single_le_sum (f := fun p ↦ pathCount k (endMask noMask p)) (fun _ _ ↦ Nat.zero_le _) hq
  rw [pathCount_add]
  calc _ ≤ ∑ _p ∈ paths j m, pathCount (2 + k) noMask :=
        sum_le_sum fun p hp ↦ h1 (hm.of_isPath (mem_paths.1 hp).2)
    _ = #(paths j m) * pathCount (2 + k) noMask := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_paths_le hj m)

theorem card_paths_add_two_le (k : ℕ) :
    #(paths (k + 2) noMask) ≤ stepBound * pathCount (k + 2) noMask := by
  have h1 : #(paths (k + 2) noMask) ≤ stepBound * #(paths k noMask) := by
    rw [card_eq_sum_ones, sum_paths_add, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun p _ ↦ ?_
    rw [← card_eq_sum_ones]
    exact card_paths_le (by norm_num) _
  have h2 : #(paths k noMask) ≤ pathCount (k + 2) noMask := by
    rw [card_eq_sum_ones, pathCount_add]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨q, hq, he⟩ := exists_closing (balanced_noMask.of_isPath (mem_paths.1 hp).2)
    calc 1 = if endMask (endMask noMask p) q = noMask then 1 else 0 := by rw [ite_eq_left he]
      _ ≤ _ := single_le_sum (f := fun q ↦ if endMask (endMask noMask p) q = noMask then 1 else 0)
        (fun _ _ ↦ Nat.zero_le _) hq
  exact h1.trans (Nat.mul_le_mul_left _ h2)

theorem sum_le_sq {κ : Type*} (S : Finset κ) (f : κ → ℕ) (B N : ℕ) (h1 : ∀ p ∈ S, f p ≤ B * N)
    (h2 : #S ≤ B * N) : ∑ p ∈ S, f p ≤ B ^ 2 * N ^ 2 :=
  calc _ ≤ #S • (B * N) := sum_le_card_nsmul _ _ _ h1
    _ = #S * (B * N) := smul_eq_mul _ _
    _ ≤ B * N * (B * N) := Nat.mul_le_mul_right _ h2
    _ = _ := by ring

theorem pathCount_le_sq (k r : ℕ) (hr : r < 4) : pathCount (k + 2 + (r + 2 + k)) noMask ≤
    stepBound ^ 2 * pathCount (k + 2) noMask ^ 2 := by
  have h1 : ∀ p ∈ paths (k + 2) noMask,
      pathCount (r + 2 + k) (endMask noMask p) ≤ stepBound * pathCount (k + 2) noMask := by
    intro p hp
    have h := pathCount_step_le (j := r + 2) (by omega) k
      (balanced_noMask.of_isPath (mem_paths.1 hp).2)
    have e : 2 + k = k + 2 := Nat.add_comm 2 k
    exact h.trans (le_of_eq (congrArg (fun i ↦ stepBound * pathCount i noMask) e))
  exact (pathCount_add (k + 2) (r + 2 + k) noMask).le.trans
    (sum_le_sq _ _ _ _ h1 (card_paths_add_two_le k))

theorem card_state_le_sq (k r : ℕ) (hr : r < 4) : Fintype.card (State ((k + 2) * 2 + r) 4) ≤
    stepBound ^ 2 * Fintype.card (State (k + 2) 4) ^ 2 := by
  have h := pathCount_le_sq k r hr
  have e : k + 2 + (r + 2 + k) = (k + 2) * 2 + r := by ring
  rw [e, ← card_state, ← card_state] at h
  exact h

theorem sector_arith {L r N M B S T : ℕ} (h1 : M ≤ B ^ 2 * N ^ 2)
    (h2 : N ^ 2 ≤ (2 * L + 1) * (8 * L ^ 2 + 1) * S) (h3 : S ≤ T) :
    M ≤ 2 * B ^ 2 * (L * 2 + r + 1) ^ 3 * T := by
  have e1 : 2 * L + 1 ≤ L * 2 + r + 1 := by omega
  have e2 : 8 * L ^ 2 + 1 ≤ 2 * (L * 2 + r + 1) ^ 2 := by nlinarith
  calc _ ≤ B ^ 2 * N ^ 2 := h1
    _ ≤ B ^ 2 * ((L * 2 + r + 1) * (2 * (L * 2 + r + 1) ^ 2) * T) :=
        Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul (Nat.mul_le_mul e1 e2) h3))
    _ = _ := by ring

/-- **The sector without flux and with global charge zero is large**: it has at least the part
`1 / (A (X + 1) ^ 3)` of all states. -/
theorem card_state_le_sector (X : ℕ) (hX : 4 ≤ X) : Fintype.card (State X 4) ≤
    2 * stepBound ^ 2 * (X + 1) ^ 3 * #(sector X) := by
  obtain ⟨k, r, hk, hr, hX'⟩ : ∃ k r, Even (k + 2) ∧ r < 4 ∧ X = (k + 2) * 2 + r :=
    ⟨2 * (X / 4 - 1), X % 4, ⟨X / 4, by omega⟩, by omega, by omega⟩
  subst hX'
  exact sector_arith (card_state_le_sq k r hr) (card_sq_le_sector hk (Nat.succ_pos _))
    (card_sector_mono (Nat.le_add_right _ _))

/-- **Strong fragmentation without flux**, on the cylinder of circumference 4: compared with the
states with flux zero and global charge zero, every fragment is exponentially small. -/
theorem exists_card_fragment_le_sector : ∃ C ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ (X : ℕ) (s : State X 4), 4 ≤ X →
      ((fragment s).ncard : ℝ) ≤ C * (X + 1) ^ 3 * ρ ^ X * #(sector X) := by
  obtain ⟨C, ρ, h0, h1, h⟩ := exists_card_fragment_le
  have key (X : ℕ) (N B S : ℕ) (h2 : N ≤ 2 * B ^ 2 * (X + 1) ^ 3 * S) :
      C * ρ ^ X * N ≤ |C| * (2 * B ^ 2) * (X + 1) ^ 3 * ρ ^ X * S := by
    have h3 : (N : ℝ) ≤ 2 * B ^ 2 * (X + 1) ^ 3 * S := by exact_mod_cast h2
    calc C * ρ ^ X * N ≤ |C| * ρ ^ X * (2 * B ^ 2 * (X + 1) ^ 3 * S) := by
          gcongr
          exact le_abs_self C
      _ = _ := by ring
  exact ⟨|C| * (2 * stepBound ^ 2), ρ, h0, h1, fun X s hX ↦
    (h X s).trans (key X _ _ _ (card_state_le_sector X hX))⟩

/-- The sector is a union of fragments. -/
theorem fragment_subset_sector {s : State X 4} (hs : s ∈ sector X) :
    fragment s ⊆ ↑(sector X) := by
  intro s' h
  have h1 := (mem_filter.1 hs).2
  refine mem_coe.2 (mem_filter.2 (And.intro (mem_univ _) ?_))
  rw [← h1, charges, charges, (Connected.conserved (m := 2) h).1, Connected.totalCharge_eq h]

end LGT.BilayerDimer
