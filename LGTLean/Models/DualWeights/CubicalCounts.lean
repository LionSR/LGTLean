/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.CubicalBoundary

/-!
# Counting faces, cubes and smoothed loops

Write `A` for the number of occupied corners at a site and `C` for the number
of incident chosen cubes. If the first smoothing has `k` active loops and the
opposite smoothing has `k'`, then `2k + C ≥ A` and `3(k + k') ≥ A`. The
inequalities are checked on all cube stars. We include the `12 - A` unused
corners in `firstLoops` throughout.
-/

open Finset

namespace LGT.DualWeights.Cubical

variable {L : ℕ}

/-- Number of matching pairs at a link, excluding the dummy equalities. -/
def pairs : Pattern → ℕ
  | .empty => 0
  | .pair _ _ => 1
  | .four _ => 2

/-- Number of active plaquette corners at a vertex. -/
def incidence (x : Star) := (arms.map fun a ↦ pairs (pattern (sectors x a))).sum

/-- Number of chosen cubes around a vertex, with multiplicity for extent one. -/
def localCount (x : Star) := (List.ofFn fun i ↦ (x i).toNat).sum

/-- Swap the chosen cube color. -/
def flip (x : Star) : Star := fun i ↦ !x i

private def loopBounds (x : Star) : Prop :=
  24 ≤ 2 * firstLoops x + incidence x + localCount x ∧
  72 ≤ 3 * (firstLoops x + firstLoops (flip x)) + 5 * incidence x

private instance (x : Star) : Decidable (loopBounds x) := by unfold loopBounds; infer_instance

private theorem bounds_fff : ∀ d e f g h : Bool,
    loopBounds ![false, false, false, d, e, f, g, h] := by
  decide +kernel

private theorem bounds_fft : ∀ d e f g h : Bool,
    loopBounds ![false, false, true, d, e, f, g, h] := by
  decide +kernel

private theorem bounds_ftf : ∀ d e f g h : Bool,
    loopBounds ![false, true, false, d, e, f, g, h] := by
  decide +kernel

private theorem bounds_ftt : ∀ d e f g h : Bool,
    loopBounds ![false, true, true, d, e, f, g, h] := by
  decide +kernel

private theorem bounds_tff : ∀ d e f g h : Bool,
    loopBounds ![true, false, false, d, e, f, g, h] := by
  decide +kernel

private theorem bounds_tft : ∀ d e f g h : Bool,
    loopBounds ![true, false, true, d, e, f, g, h] := by
  decide +kernel

private theorem bounds_ttf : ∀ d e f g h : Bool,
    loopBounds ![true, true, false, d, e, f, g, h] := by
  decide +kernel

private theorem bounds_ttt : ∀ d e f g h : Bool, loopBounds ![true, true, true, d, e, f, g, h] := by
  decide +kernel

private theorem all_bounds : ∀ a b c d e f g h : Bool, loopBounds ![a, b, c, d, e, f, g, h]
  | false, false, false => bounds_fff
  | false, false, true => bounds_fft
  | false, true, false => bounds_ftf
  | false, true, true => bounds_ftt
  | true, false, false => bounds_tff
  | true, false, true => bounds_tft
  | true, true, false => bounds_ttf
  | true, true, true => bounds_ttt

theorem loop_bounds (x : Star) :
    24 ≤ 2 * firstLoops x + incidence x + localCount x ∧
    72 ≤ 3 * (firstLoops x + firstLoops (flip x)) + 5 * incidence x := by
  have hx : ![x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] = x := by
    funext i; fin_cases i <;> rfl
  exact hx ▸ all_bounds (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)

private theorem degree (r : Fin 4 → Bool) :
    2 * pairs (pattern r) = ∑ i, (r i != r (i - 1)).toNat := by
  have hr : r = ![r 0, r 1, r 2, r 3] := by funext i; fin_cases i <;> rfl
  rw [hr]
  generalize r 0 = a, r 1 = b, r 2 = c, r 3 = d
  revert a b c d
  decide +kernel

variable [NeZero L]

/-- The number of plaquettes of the surface. -/
def area (h : Region L) : ℕ := ∑ p, (active h p).toNat

/-- The number of cubes selected. -/
def cubeCount (h : Region L) : ℕ := ∑ v, (h v).toNat

theorem sum_pairs (h : Region L) :
    ∑ e, pairs (pattern (ringColors h e)) = 2 * area h := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [mul_sum]
  simp_rw [degree]
  have haddr := Equiv.sum_comp (addressEquiv L)
    (fun z ↦ (active h z.1).toNat)
  rw [Fintype.sum_prod_type] at haddr
  conv_rhs at haddr => rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (haddr.trans ?_)
  · exact sum_congr rfl fun e _ ↦ sum_congr rfl fun i _ ↦
      congrArg Bool.toNat (address_orientation h e i).1.symm
  · simp only [area, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
    omega

omit [NeZero L] in
theorem incidence_eq_sum (x : Star) : incidence x = ∑ a, pairs (pattern (sectors x a)) := by
  simp only [incidence, arms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, add_assoc]

theorem sum_patterns (h : Region L) (f : Pattern → ℕ) :
    ∑ v, ∑ a, f (pattern (sectors (atSite h v) a)) = 2 * ∑ e, f (pattern (ringColors h e)) := by
  rw [← sum_ends]
  have hcol (e : Link 3 L) :
      sectors (atSite h (e.1 + torusUnit e.2)) (e.2, true) = ringColors h e := by
    rw [← ringColors_column, add_sub_cancel_right]
  simp only [hcol, show ∀ e : Link 3 L, sectors (atSite h e.1) (e.2, false) = ringColors h e
    from fun _ ↦ rfl, sum_add_distrib, two_mul]

theorem sum_incidence (h : Region L) :
    ∑ v, incidence (atSite h v) = 4 * area h := by
  simp only [incidence_eq_sum, sum_patterns, sum_pairs]
  omega

/-- Four occupied plaquettes meet at the link precisely when this is one. -/
def singular (p : Pattern) : ℕ := pairs p / 2

/-- The number of links with four incident plaquettes. -/
def singularLinks (h : Region L) := ∑ e, singular (pattern (ringColors h e))

theorem singularLinks_le (h : Region L) : singularLinks h ≤ area h := by
  have hs : 2 * singularLinks h ≤ ∑ e, pairs (pattern (ringColors h e)) := by
    rw [singularLinks, mul_sum]
    exact sum_le_sum fun _ _ ↦ Nat.mul_div_le _ _
  rw [sum_pairs] at hs
  omega

theorem sum_localCount (h : Region L) :
    ∑ v, localCount (atSite h v) = 8 * cubeCount h := by
  let offset : Fin 8 → TorusSite 3 L :=
    ![0, torusUnit 0, torusUnit 1, torusUnit 0 + torusUnit 1, torusUnit 2,
      torusUnit 0 + torusUnit 2, torusUnit 1 + torusUnit 2,
      torusUnit 0 + (torusUnit 1 + torusUnit 2)]
  have hx (v : TorusSite 3 L) (i : Fin 8) : atSite h v i = h (v - offset i) := by
    fin_cases i <;> simp [atSite, offset, sub_sub, add_assoc]
  have hs (i : Fin 8) : ∑ v, (h (v - offset i)).toNat = cubeCount h :=
    Equiv.sum_comp (Equiv.subRight (offset i)) fun v ↦ (h v).toNat
  simp only [localCount, List.sum_ofFn, hx]
  rw [sum_comm]
  simp [hs]

/-- Choose the complementary set of cubes. -/
def opposite (h : Region L) : Region L := fun v ↦ !h v

omit [NeZero L] in
theorem active_opposite (h : Region L) (p : Plaquette 3 L) :
    active (opposite h) p = active h p := by simp [active, opposite]

omit [NeZero L] in
theorem atSite_opposite (h : Region L) (v : TorusSite 3 L) :
    atSite (opposite h) v = flip (atSite h v) := by
  funext i
  fin_cases i <;> rfl

/-- Powers of `N` coming from the unused corner variables. -/
def padPower (h : Region L) := ∑ p, if active h p then 0 else 4

/-- Power dividing the color sum after including the first-channel link coefficients. -/
def normalPower (h : Region L) := padPower h + 2 * area h

/-- Power obtained from choosing every first channel. -/
def firstPower (h : Region L) := ∑ v, firstLoops (atSite h v)

theorem normalPower_opposite (h : Region L) :
    normalPower (opposite h) = normalPower h := by
  simp [normalPower, padPower, area, active_opposite]

theorem normalPower_add (h : Region L) :
    normalPower h + 2 * area h = 12 * Fintype.card (TorusSite 3 L) := by
  have h₁ (p : Plaquette 3 L) : (if active h p then 0 else 4) + 4 * (active h p).toNat = 4 := by
    cases active h p <;> rfl
  have h₂ : Fintype.card (Plaquette 3 L) = Fintype.card (TorusSite 3 L) * 3 := by
    rw [Fintype.card_prod, ← Fintype.card_congr axes, Fintype.card_fin]
  have he := sum_congr (s₁ := univ) rfl fun p _ ↦ h₁ p
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, h₂, smul_eq_mul] at he
  unfold normalPower padPower area
  omega

theorem firstPower_bounds (h : Region L) :
    normalPower h ≤ firstPower h + 4 * cubeCount h ∧
    6 * normalPower h ≤ 3 * (firstPower h + firstPower (opposite h)) + 8 * area h := by
  have h₁ := sum_le_sum (s := univ) fun v _ ↦ (loop_bounds (atSite h v)).1
  have h₂ := sum_le_sum (s := univ) fun v _ ↦ (loop_bounds (atSite h v)).2
  simp only [sum_const, card_univ, smul_eq_mul, sum_add_distrib, ← mul_sum,
    sum_incidence, sum_localCount, ← atSite_opposite] at h₁ h₂
  unfold firstPower
  have := normalPower_add h
  omega

end LGT.DualWeights.Cubical
