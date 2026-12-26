/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BilayerDimer.FluxFreeSector

/-!
# The global charge of the bilayer dimer model as a sum of corner charges

arXiv:2011.10055v1 defines the global charge `𝒬` in `main.tex`, `eq:S3.5`, as a sum of local corner
charges, `¼ Σ_r (-1)^{x + y} ℓ_o(r) ∧ ℓ_i(r)`, where `ℓ_o` and `ℓ_i` are the directions of the
outgoing and the ingoing loop segment at the site `r`. On the cylinder this is
`𝒬 = Σ_φ φ Q_φ`, `eq:21` of the source: `cornerSum_eq`, together with `totalCharge_eq_sum`. So the
sector of `LGTLean/Models/BilayerDimer/FluxFreeSector.lean` is the one with vanishing flux and
vanishing sum of the corner charges (`mem_sector_iff`).

**Proof.** The chirality is a function on the plaquettes, and a site with a dimer between the layers
has the same value at its four plaquettes. The signs in one plaquette add up to zero, so the sum
over the dimers between the layers is minus the one over all other sites. There the sites are
combined in pairs by the dimers of one layer, and the difference of the chiralities at the two ends
of such a dimer is given by the dimers of the other layer that meet it at a corner. The source has a
different proof, which decomposes the configuration into loops.
-/

open Finset

namespace LGT.BilayerDimer

variable {r : ℕ} [NeZero r] {X : ℕ}

/-- The direction along the cylinder of the dimer of the layer `z` at a site, from this site to the
other one. -/
def dirX (s : Occupation (2 * r)) (z : Bool) (x : ℕ) (y : ZMod (2 * r)) : ℤ :=
  s.a z x y - left (s.a z) x y

/-- The direction around the cylinder of the dimer of the layer `z` at a site. -/
def dirY (s : Occupation (2 * r)) (z : Bool) (x : ℕ) (y : ZMod (2 * r)) : ℤ :=
  s.b z x y - s.b z x (y - 1)

/-- The layer in which a site belongs to the even sublattice. The loop goes out along the dimer of
this layer and comes in along the one of the other layer. -/
def evenLayer (x : ℕ) (y : ZMod (2 * r)) : Bool := decide (sgn x y ≠ 1)

/-- **Four times the sum of the corner charges**, `eq:S3.5` of the source:
`Σ_r (-1)^{x + y} ℓ_o(r) ∧ ℓ_i(r)`. The outgoing segment `ℓ_o` has the direction of the dimer in the
layer `evenLayer`, and the ingoing segment `ℓ_i` the opposite direction of the dimer in the other
layer. -/
def cornerSum (X : ℕ) (s : Occupation (2 * r)) : ℤ :=
  ∑ x ∈ range X, ∑ y, sgn x y *
    (dirX s (evenLayer x y) x y * -dirY s (!evenLayer x y) x y -
      dirY s (evenLayer x y) x y * -dirX s (!evenLayer x y) x y)

omit [NeZero r] in
theorem sgn_eq_one_or (x : ℕ) (y : ZMod (2 * r)) : sgn x y = 1 ∨ sgn x y = -1 := by
  have := sgn_mul_self x y
  exact mul_self_eq_one_iff.1 this

omit [NeZero r] in
/-- In terms of the layers the signs cancel. -/
theorem cornerSum_eq_layers (s : Occupation (2 * r)) [NeZero r] : cornerSum X s =
    -∑ x ∈ range X, ∑ y, (dirX s false x y * dirY s true x y -
      dirY s false x y * dirX s true x y) := by
  rw [cornerSum, ← sum_neg_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  rcases sgn_eq_one_or x y with h | h
  · simp only [evenLayer, h, ne_eq, not_true_eq_false, decide_false, Bool.not_false]
    ring
  · have h1 : ¬ ((-1 : ℤ) = 1) := by norm_num
    simp only [evenLayer, h, ne_eq, h1, not_false_eq_true, decide_true, Bool.not_true]
    ring

/-! ### Sums by parts -/

theorem sum_left_mul {s : Occupation (2 * r)} (hs : IsState X s) (z : Bool)
    (f : ℕ → ZMod (2 * r) → ℤ) :
    ∑ x ∈ range X, ∑ y, (left (s.a z) x y : ℤ) * f x y =
      ∑ x ∈ range X, ∑ y, (s.a z x y : ℤ) * f (x + 1) y := by
  have h (k : ℕ) : ∑ x ∈ range (k + 1), ∑ y, (left (s.a z) x y : ℤ) * f x y =
      ∑ x ∈ range k, ∑ y, (s.a z x y : ℤ) * f (x + 1) y := by
    rw [sum_range_succ']
    simp [left]
  have hX : ∑ y, (left (s.a z) X y : ℤ) * f X y = 0 := by
    refine sum_eq_zero fun y _ ↦ ?_
    have : left (s.a z) X y = 0 := by
      rcases X with _ | X
      · rfl
      · exact hs.a_eq_zero z X y le_rfl
    simp [this]
  rw [← h X, sum_range_succ, hX, add_zero]

theorem sum_shift_mul (g f : ZMod (2 * r) → ℤ) :
    ∑ y, g (y - 1) * f y = ∑ y, g y * f (y + 1) := by
  rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * r)))]
  simp

/-- The sum of the chiralities at the four plaquettes of a site. -/
def fourChirality (s : Occupation (2 * r)) (x : ℕ) (y : ZMod (2 * r)) : ℤ :=
  chirality s x y + chirality s (x + 1) y + (chirality s x (y - 1) + chirality s (x + 1) (y - 1))

omit [NeZero r] in
theorem chirality_succ (s : Occupation (2 * r)) (x : ℕ) (y : ZMod (2 * r)) :
    chirality s (x + 1) y = chirality s x y + crossing s x y := by
  rw [chirality, sum_range_succ, ← chirality]

/-- A dimer between the layers has the same chirality at its four plaquettes. -/
theorem fourChirality_of_h {s : Occupation (2 * r)} (hs : IsState X s) {x : ℕ} (hx : x < X)
    (y : ZMod (2 * r)) : (s.h x y : ℤ) * fourChirality s x y = 4 * (s.h x y * chirality s x y) := by
  rcases Nat.eq_zero_or_pos (s.h x y) with h | h
  · simp [h]
  have h0 := hs.of_h h false
  have h1 := hs.of_h h true
  have e := chirality_sub hs hx.le (y - 1)
  rw [sub_add_cancel, h0.2.1, h1.2.1, sub_self, mul_zero, sub_eq_zero] at e
  rw [fourChirality, chirality_succ, chirality_succ, crossing, crossing, h0.2.2.1, h1.2.2.1,
    h0.2.2.2, h1.2.2.2, e]
  ring

theorem mul_eq_zero_of_le_one {a b : ℕ} (h : a + b ≤ 1) : (a : ℤ) * b = 0 := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · simp [ha]
  · have : b = 0 := by omega
    simp [this]

/-- The two ends of a dimer along the cylinder. -/
theorem a_mul_fourChirality_sub {s : Occupation (2 * r)} (hs : IsState X s) {x : ℕ} (hx : x < X)
    (y : ZMod (2 * r)) :
    (s.a false x y : ℤ) * (sgn x y * (fourChirality s x y - fourChirality s (x + 1) y)) =
      s.a false x y * (dirY s true x y - dirY s true (x + 1) y) := by
  rcases Nat.eq_zero_or_pos (s.a false x y) with h | h
  · simp [h]
  have hx1 : x + 1 < X := by
    by_contra hx1
    have := hs.a_eq_zero false x y (by omega)
    omega
  have h1 := hs.sum_eq_one false x y hx
  have h2 := hs.sum_eq_one false (x + 1) y hx1
  have hl : left (s.a false) (x + 1) y = s.a false x y := rfl
  have b1 : s.b false x y = 0 := by omega
  have b2 : s.b false x (y - 1) = 0 := by omega
  have b3 : s.b false (x + 1) y = 0 := by omega
  have b4 : s.b false (x + 1) (y - 1) = 0 := by omega
  have g : sgn x (y - 1) = -sgn x y := by
    have := sgn_add_one x (y - 1)
    rw [sub_add_cancel] at this
    omega
  have hq := sgn_mul_self x y
  simp only [fourChirality, chirality_succ, crossing, b1, b2, b3, b4, sgn_succ, g, dirY]
  push_cast
  linear_combination (s.a false x y : ℤ) * ((s.b true x y : ℤ) - s.b true (x + 1) y -
    s.b true x (y - 1) + s.b true (x + 1) (y - 1)) * hq

/-- The two ends of a dimer around the cylinder. -/
theorem b_mul_fourChirality_sub {s : Occupation (2 * r)} (hs : IsState X s) {x : ℕ} (hx : x < X)
    (y : ZMod (2 * r)) :
    (s.b false x y : ℤ) * (sgn x y * (fourChirality s x y - fourChirality s x (y + 1))) =
      -(s.b false x y * (dirX s true x y - dirX s true x (y + 1))) := by
  rcases Nat.eq_zero_or_pos (s.b false x y) with h | h
  · simp [h]
  have h1 := hs.sum_eq_one false x y hx
  have h2 := hs.sum_eq_one false x (y + 1) hx
  rw [add_sub_cancel_right] at h2
  have a1 : s.a false x y = 0 := by omega
  have a2 : left (s.a false) x y = 0 := by omega
  have a3 : s.a false x (y + 1) = 0 := by omega
  have a4 : left (s.a false) x (y + 1) = 0 := by omega
  have g : sgn x (y - 1) = -sgn x y := by
    have := sgn_add_one x (y - 1)
    rw [sub_add_cancel] at this
    omega
  have hq := sgn_mul_self x y
  have hl (z : Bool) (y : ZMod (2 * r)) : left (s.a z) (x + 1) y = s.a z x y := rfl
  have c1 := chirality_sub hs hx.le (y - 1)
  have c2 := chirality_sub hs hx.le y
  have c3 := chirality_sub hs (show x + 1 ≤ X from hx) (y - 1)
  have c4 := chirality_sub hs (show x + 1 ≤ X from hx) y
  rw [sub_add_cancel, g, a2] at c1
  rw [a4] at c2
  rw [sub_add_cancel, sgn_succ, g, hl, hl, a1] at c3
  rw [sgn_succ, hl, hl, a3] at c4
  have e : fourChirality s x y - fourChirality s x (y + 1) =
      (chirality s x (y - 1) - chirality s x y) + (chirality s x y - chirality s x (y + 1)) +
        ((chirality s (x + 1) (y - 1) - chirality s (x + 1) y) +
          (chirality s (x + 1) y - chirality s (x + 1) (y + 1))) := by
    rw [fourChirality, fourChirality, add_sub_cancel_right]
    ring
  rw [e, c1, c2, c3, c4, dirX, dirX]
  push_cast
  linear_combination (s.b false x y : ℤ) * ((left (s.a true) x y : ℤ) -
    left (s.a true) x (y + 1) - s.a true x y + s.a true x (y + 1)) * hq

/-- **The corner charges add up to the global charge**, `eq:S3.5` and `eq:21` of the source. Both
sides are multiplied by 4. -/
theorem cornerSum_eq {s : Occupation (2 * r)} (hs : IsState X s) :
    cornerSum X s = 4 * totalCharge X s := by
  have sx (x : ℕ) (y : ZMod (2 * r)) : sgn (x + 1) y = -sgn x y := sgn_succ x y
  have sy (x : ℕ) (y : ZMod (2 * r)) : sgn x (y + 1) = -sgn x y := sgn_add_one x y
  -- the chiralities at the four plaquettes, with the signs, add up to zero
  have h0 : ∑ x ∈ range X, ∑ y, sgn x y * fourChirality s x y = 0 :=
    sum_eq_zero fun x _ ↦ sum_sgn_mul_add x fun y ↦ chirality s x y + chirality s (x + 1) y
  -- the dimers along the cylinder
  have h1 : ∑ x ∈ range X, ∑ y, ((s.a false x y : ℤ) + left (s.a false) x y) *
      (sgn x y * fourChirality s x y) = ∑ x ∈ range X, ∑ y, dirX s false x y * dirY s true x y := by
    have e1 := sum_left_mul hs false fun x y ↦ sgn x y * fourChirality s x y
    have e2 := sum_left_mul hs false fun x y ↦ dirY s true x y
    simp only [add_mul, dirX, sub_mul, sum_add_distrib, sum_sub_distrib]
    rw [e1, e2, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    have := a_mul_fourChirality_sub hs (mem_range.1 hx) y
    rw [sx]
    linear_combination this
  -- the dimers around the cylinder
  have h2 : ∑ x ∈ range X, ∑ y, ((s.b false x y : ℤ) + s.b false x (y - 1)) *
      (sgn x y * fourChirality s x y) =
        -∑ x ∈ range X, ∑ y, dirY s false x y * dirX s true x y := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x hx ↦ ?_
    have e1 := sum_shift_mul (fun y ↦ (s.b false x y : ℤ)) fun y ↦ sgn x y * fourChirality s x y
    have e2 := sum_shift_mul (fun y ↦ (s.b false x y : ℤ)) fun y ↦ dirX s true x y
    simp only [add_mul, dirY, sub_mul, sum_add_distrib, sum_sub_distrib]
    rw [e1, e2, ← sum_add_distrib, ← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    have := b_mul_fourChirality_sub hs (mem_range.1 hx) y
    rw [sy]
    linear_combination this
  have h3 : 4 * totalCharge X s = ∑ x ∈ range X, ∑ y, (sgn x y * fourChirality s x y -
      ((s.a false x y : ℤ) + left (s.a false) x y) * (sgn x y * fourChirality s x y) -
        ((s.b false x y : ℤ) + s.b false x (y - 1)) * (sgn x y * fourChirality s x y)) := by
    rw [totalCharge, mul_sum]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    have e1 := fourChirality_of_h hs (mem_range.1 hx) y
    have e2 : (s.a false x y : ℤ) + left (s.a false) x y + s.b false x y + s.b false x (y - 1) +
        s.h x y = 1 := by exact_mod_cast hs.sum_eq_one false x y (mem_range.1 hx)
    linear_combination -sgn x y * e1 + sgn x y * fourChirality s x y * e2
  rw [h3, cornerSum_eq_layers]
  simp only [sum_sub_distrib, h0, h1, h2]
  ring

/-- The sector is given by the flux and the sum of the corner charges. -/
theorem mem_sector_iff (s : State X (2 * r)) :
    s ∈ sector X ↔ flux X s.val 0 = 0 ∧ cornerSum X s.val = 0 := by
  rw [cornerSum_eq s.property]
  simp [sector, charges, Prod.ext_iff]

end LGT.BilayerDimer
