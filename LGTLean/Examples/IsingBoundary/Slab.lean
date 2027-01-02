/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingEvenGap

/-!
# A spatial torus with two free temporal faces

Keep every horizontal bond of the space-time torus, including those
at the two ends. Remove only the bonds from time −1 to time 0.
The variables w and τ are the vertical and horizontal bond parameters
in the high-temperature expansion.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (sides)

variable {L N : ℕ} [NeZero L] [NeZero N] {w τ : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝔹" => Box (sides L N)
local notation "𝔼" => Box (sides L N) × Option (Fin 2)

/-- The vertical parameter at each time, including the cut. -/
def openTime (w : ℝ) (s : ZMod N) : ℝ := if s + 1 = 0 then 0 else w

omit [NeZero L] [NeZero N] in
theorem openTime_bounds (hw : 0 ≤ w) (hw' : w < 1) (s : ZMod N) :
    0 ≤ openTime w s ∧ openTime w s < 1 := by
  unfold openTime
  split
  · exact ⟨le_rfl, zero_lt_one⟩
  · exact ⟨hw, hw'⟩

/-- All the parameters in the slab. -/
def slabCoupling (L N : ℕ) (w τ : ℝ) (e : Box (sides L N) × Option (Fin 2)) : ℝ :=
  match e.2 with
  | none => openTime w (e.1 none)
  | some _ => τ

omit [NeZero L] [NeZero N] in
theorem slabCoupling_bounds (hw : 0 ≤ w) (hw' : w < 1) (ht : 0 ≤ τ) (ht' : τ < 1) (e : 𝔼) :
    0 ≤ slabCoupling L N w τ e ∧ slabCoupling L N w τ e < 1 := by
  rcases e with ⟨x, _ | μ⟩
  · exact openTime_bounds hw hw' (x none)
  · exact ⟨ht, ht'⟩

/-- The two-point function on the slab. -/
def slabPair (L N : ℕ) [NeZero L] [NeZero N] (w τ : ℝ) (x y : Box (sides L N)) :=
  mean (bsrc _) (bdst _) (slabCoupling L N w τ) (fun σ ↦ spin {x} σ * spin {y} σ)

theorem slab_comm (x y : 𝔹) : slabPair L N w τ x y = slabPair L N w τ y x := by
  unfold slabPair
  exact congrArg _ (funext fun _ ↦ mul_comm _ _)

variable (hw : 0 ≤ w) (hw' : w < 1) (ht : 0 ≤ τ) (ht' : τ < 1)

include hw hw' ht ht'

theorem slab_nonneg (x y : 𝔹) : 0 ≤ slabPair L N w τ x y :=
  mean_nonneg (fun e ↦ (slabCoupling_bounds hw hw' ht ht' e).1)
    (fun e ↦ (slabCoupling_bounds hw hw' ht ht' e).2.le)
    ((isPositive_spin _).mul (isPositive_spin _))

theorem slab_pos :
    0 < ∑ σ, weight (bsrc _) (bdst _) (slabCoupling L N w τ) σ :=
  sum_weight_pos (fun e ↦ (slabCoupling_bounds hw hw' ht ht' e).1)
    (fun e ↦ (slabCoupling_bounds hw hw' ht ht' e).2.le)

theorem slab_self (x : 𝔹) : slabPair L N w τ x x = 1 := by
  have he (σ) : spin {x} σ * spin {x} σ = 1 := by
    rcases spin_eq {x} σ with h | h <;> rw [h] <;> norm_num
  rw [slabPair, mean_eq]
  simp only [he, one_mul]
  exact div_self (slab_pos hw hw' ht ht').ne'

theorem slab_mul (x y z : 𝔹) :
    slabPair L N w τ x y * slabPair L N w τ y z ≤ slabPair L N w τ x z := by
  have he (σ) : spin {x} σ * spin {y} σ * (spin {y} σ * spin {z} σ) = spin {x} σ * spin {z} σ := by
    rcases spin_eq {y} σ with h | h <;> rw [h] <;> ring
  have hc := coupledMean_mul_coupledMean_le
    (S := fun e ↦ symmDiff {bsrc (sides L N) e} {bdst (sides L N) e})
    (fun e ↦ (slabCoupling_bounds hw hw' ht ht' e).1)
    (fun e ↦ (slabCoupling_bounds hw hw' ht ht' e).2.le)
    ((isPositive_spin {x}).mul (isPositive_spin {y}))
    ((isPositive_spin {y}).mul (isPositive_spin {z}))
  simp only [he] at hc
  exact hc

theorem slab_vertical (p : 𝕍) {s : ℕ} (hs : s + 1 < N) :
    w ≤ slabPair L N w τ (pt L N p s) (pt L N p (s + 1 : ℕ)) := by
  let e : 𝔼 := (pt L N p s, none)
  have he : bdst (sides L N) e = pt L N p (s + 1 : ℕ) := by
    rw [Nat.cast_succ]
    exact columnEquiv_add_time p _
  have hu : (s : ZMod N) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    intro h
    have := ZMod.val_natCast_of_lt hs
    rw [h, ZMod.val_zero] at this
    omega
  have hc : slabCoupling L N w τ e = w := ite_eq_right hu
  have hv := le_mean_bond (src := bsrc (sides L N)) (dst := bdst (sides L N))
    (fun e ↦ (slabCoupling_bounds hw hw' ht ht' e).1)
    (fun e ↦ (slabCoupling_bounds hw hw' ht ht' e).2.le) e
  rw [hc] at hv
  refine hv.trans_eq (congrArg _ (funext fun σ ↦ ?_))
  rw [bond, ← spin_mul_spin, he]
  rfl

end LGT.Ising.Boundary
