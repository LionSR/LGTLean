/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.FourPoint

/-!
# Averaging over the first vertex of a minimal switch

For fixed edge differences, one first terminal per half step is removed
from the active copy. We account for the unused terminals by induction.
Averaging over the possible starting vertices p cancels
the length of the walk.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {V E X : Type*} [DecidableEq V] [Fintype V] [PseudoMetricSpace X]
local notation "𝕊" => V → ZMod 2

variable {src dst : E → V} {P : Finset V} {w : Finset E → (V → ZMod 2) → ℝ}
  {h : (V → ZMod 2) → ℝ} {f : (V → ZMod 2) → X}
  {D F : Finset E}

def fromPivot (P : Finset V) (w : Finset E → 𝕊 → ℝ) (h : 𝕊 → ℝ)
    (f : 𝕊 → X) (D F : Finset E) (p x : V) : ℝ :=
  ∑ y ∈ P, charge w h f D F x p y

private theorem fromPivot_nonneg (hw : ∀ D u, 0 ≤ w D u) (D F : Finset E) (p x : V) :
    0 ≤ fromPivot P w h f D F p x :=
  sum_nonneg fun _ _ ↦ charge_nonneg hw _ _ _ _ _

private theorem first_le (hw : ∀ D u, 0 ≤ w D u) {a : 𝕊} {x p y : V}
    (hx : a x ≠ 0) (hy : a y ≠ 0) (hne : x ≠ y)
    (hxP : x ∈ P) (hyP : y ∈ P) :
    charge w h f D F x p y + (∑ z ∈ live P (a + pairCharge x y), fromPivot P w h f D F p z) ≤
      ∑ z ∈ live P a, fromPivot P w h f D F p z := by
  have hx' : x ∈ live P a := mem_live.mpr ⟨hxP, hx⟩
  rw [← add_sum_erase _ _ hx']
  refine add_le_add ?_ (sum_le_sum_of_subset_of_nonneg
    (live_removed hx hy hne) (fun _ _ _ ↦ fromPivot_nonneg hw _ _ _ _))
  exact single_le_sum (f := charge w h f D F x p)
    (fun _ _ ↦ charge_nonneg hw _ _ _ _ _) hyP

omit [Fintype V] in
private theorem update_count {a : 𝕊} {x y : V} (hx : a x ≠ 0) (hy : a y ≠ 0)
    (hne : x ≠ y) (hxP : x ∈ P) (hyP : y ∈ P) :
    2 ≤ #(live P a) ∧ #(live P (a + pairCharge x y)) < #(live P a) := by
  have hx' : x ∈ live P a := mem_live.mpr ⟨hxP, hx⟩
  have hy' : y ∈ (live P a).erase x := mem_erase.mpr ⟨hne.symm, mem_live.mpr ⟨hyP, hy⟩⟩
  have := card_pos.mpr ⟨y, hy'⟩
  have := card_erase_add_one hx'
  have := card_le_card (live_removed (P := P) hx hy hne)
  omega

private theorem update_cost {n x y z u v : ℝ} (hn : 0 < n)
    (h₁ : n * x ≤ (n + 1) * (n * y + z)) (h₂ : z ≤ n * u) (h₃ : y + u ≤ v) :
    x ≤ (n + 1) * v := by
  apply le_of_mul_le_mul_left _ hn
  calc
    _ ≤ _ := h₁
    _ ≤ (n + 1) * (n * y + n * u) := by gcongr
    _ = n * ((n + 1) * (y + u)) := by ring
    _ ≤ _ := by gcongr

/-- No nonempty proper subset of C occurs as a simultaneous switch. -/
def MinimalSwitch (src dst : E → V) (P : Finset V) (D F : Finset E) (C : Finset V) : Prop :=
  ∀ a, Common src dst P D F a → live P a ⊆ C → #(live P a) < #C → a = 0

omit [Fintype V] in
theorem MinimalSwitch.swap {C : Finset V} (hs : MinimalSwitch src dst P D F C) :
    MinimalSwitch src dst P F D C := fun a ha ↦ hs a ha.swap

private theorem live_bound (hw : ∀ D u, 0 ≤ w D u) (hs : IsSwitchable src dst P w)
    (n : ℕ) {a b : 𝕊} {C : Finset V} {p : V}
    (ha : CanSwitch src dst D a) (hb : CanSwitch src dst F b)
    (ha' : Supported P a) (hb' : Supported P b) (hab : Alternating p a b)
    (hC : MinimalSwitch src dst P D F C) (hA : live P a ⊆ C) (hB : live P b ⊆ C)
    (hn : #(live P a) + #(live P b) ≤ n) :
    remaining w h f D F a b ≤ (n : ℝ) *
      ((∑ z ∈ live P a, fromPivot P w h f D F p z) +
        ∑ z ∈ live P b, fromPivot P w h f F D p z) := by
  induction n generalizing a b D F with
  | zero =>
    obtain ⟨x, hx, _⟩ := hab
    have := card_pos.mpr ⟨x, (mem_live.mpr ⟨ha' x hx, hx⟩ : x ∈ live P a)⟩
    omega
  | succ n ih =>
    obtain ⟨x, y, hx, he, hne, hy, hxy, halt⟩ := hab.step ha
    have hxP := ha' x hx
    have hyP := ha' y hy
    obtain ⟨h₂, hlt⟩ := update_count hx hy hne hxP hyP
    have hn' : 0 < n := by omega
    let d := a + pairCharge x y
    have hd : live P d ⊆ C := (live_removed hx hy hne).trans ((erase_subset _ _).trans hA)
    have hd' : Supported P d := ha'.add (supported_pair hxP hyP)
    have hlu : remaining w h f F D b d ≤ (n : ℝ) *
        ((∑ z ∈ live P b, fromPivot P w h f F D p z) +
          ∑ z ∈ live P d, fromPivot P w h f D F p z) := by
      rcases halt with h₀ | halt
      · change b = d at h₀
        have hdc : Common src dst P D F d := ⟨hd', ha.add hxy, h₀ ▸ hb⟩
        have hdz := hC d hdc hd (hlt.trans_le (card_le_card hA))
        simp [h₀, hdz, live, remaining_self]
      exact ih hb (ha.add hxy) hb' hd' halt hC.swap hB hd (by unfold d; omega)
    rw [Nat.cast_succ]
    have hstep := hs.step (h := h) (f := f) (F := F) hw he hxy hxP hyP (Nat.cast_nonneg n)
    apply update_cost (by positivity) hstep hlu
    have hc := first_le (h := h) (f := f) (D := D) (F := F) (p := p) hw hx hy hne hxP hyP
    unfold d
    linarith only [hc]
private theorem sum_pivots (hw : ∀ D u, 0 ≤ w D u) (D F : Finset E) (a : 𝕊) :
    (∑ p ∈ live P a, ∑ x ∈ live P a, fromPivot P w h f D F p x) ≤
      ∑ x ∈ live P a, fromVertex P w h f D F x := by
  rw [sum_comm]
  exact sum_le_sum fun x _ ↦ sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun p _ _ ↦ fromPivot_nonneg hw _ _ _ _)

omit [Fintype V] [DecidableEq V] in
theorem live_positive {a : 𝕊} (ha : Supported P a) (hn : a ≠ 0) : 0 < #(live P a) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  exact card_pos.mpr ⟨x, mem_live.mpr ⟨ha x hx, hx⟩⟩

theorem MinimalSwitch.average {a : 𝕊} (hC : MinimalSwitch src dst P D F (live P a))
    (hw : ∀ D u, 0 ≤ w D u) (hs : IsSwitchable src dst P w)
    (ha : Common src dst P D F a) (hne : a ≠ 0) :
    remaining w h f D F a a ≤
    2 * ((∑ x ∈ live P a, fromVertex P w h f D F x) +
         (∑ x ∈ live P a, fromVertex P w h f F D x)) := by
  have hh (p) (hp : p ∈ live P a) := live_bound (h := h) (f := f) hw hs (2*#(live P a))
    ha.2.1 ha.2.2 ha.1 ha.1 (p := p) ⟨p, (mem_live.mp hp).2, by simp⟩
    hC Subset.rfl Subset.rfl (by omega)
  have hc := sum_le_sum hh
  simp only [sum_const, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, ← mul_sum,
    sum_add_distrib] at hc
  have hp : (0 : ℝ) < #(live P a) := Nat.cast_pos.mpr (live_positive ha.1 hne)
  apply le_of_mul_le_mul_left _ hp
  refine hc.trans ?_
  rw [mul_assoc, mul_left_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (sum_pivots hw _ _ _) (sum_pivots hw _ _ _)) two_pos.le) hp.le

end LGT.Ising.Boundary
