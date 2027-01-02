/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingEvenGap

/-!
# The Ising model on a spatial torus with two free temporal ends

The slab is the classical Ising model on `(ℤ/L)² × {0, …, N−1}`, periodic in space and free at the
two ends of the time direction, with bond parameter `τ` on spatial bonds and `w` on temporal bonds
(`slabCoupling L N w τ`). `pt L N p s` is the vertex at position `p` and time `s`, and
`slabPair L N w τ x y = ⟨σ_x σ_y⟩` is the two-point function. All spatial bonds are kept, including
those in the first and in the last time slice; only the temporal bonds from time `N − 1` to time `0`
are removed from the torus `(ℤ/L)² × ℤ/N`.

For `0 ≤ w, τ < 1` the two-point function is nonnegative, equals `1` on the diagonal, satisfies
`⟨σ_x σ_y⟩ ⟨σ_y σ_z⟩ ≤ ⟨σ_x σ_z⟩` by Griffiths' inequality, and is at least `w` for the ends of a
temporal bond.

## Main definitions

* `LGT.Ising.Boundary.openTime`: the parameter of the temporal bond that starts at a given time.
* `LGT.Ising.Boundary.slabCoupling`: the bond parameters of the slab.
* `LGT.Ising.Boundary.slabPair`: the two-point function.

## Main results

* `LGT.Ising.Boundary.slab_mul`: the product inequality for the two-point function.
* `LGT.Ising.Boundary.slab_vertical`: the lower bound for a temporal bond.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (sides)

variable {L N : ℕ} [NeZero L] [NeZero N] {w τ : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝔹" => Box (sides L N)
local notation "𝔼" => Box (sides L N) × Option (Fin 2)

/-- The parameter of the temporal bond from time `s` to time `s + 1`: it is `w`, except for the bond
from the last time to time `0`, where it is zero. -/
def openTime (w : ℝ) (s : ZMod N) : ℝ := if s + 1 = 0 then 0 else w

omit [NeZero L] [NeZero N] in
theorem openTime_bounds (hw : 0 ≤ w) (hw' : w < 1) (s : ZMod N) :
    0 ≤ openTime w s ∧ openTime w s < 1 := by
  unfold openTime
  split
  · exact ⟨le_rfl, zero_lt_one⟩
  · exact ⟨hw, hw'⟩

/-- The bond parameters of the slab: `τ` on spatial bonds, `w` on temporal bonds, and `0` on the
temporal bonds that would close the time direction. -/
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

/-- The two-point function `⟨σ_x σ_y⟩` of the slab. -/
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

/-- Griffiths' inequality `⟨σ_x σ_y⟩ ⟨σ_y σ_z⟩ ≤ ⟨σ_x σ_z⟩` on the slab, for `0 ≤ w, τ < 1`. -/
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

/-- For `0 ≤ w, τ < 1` and `s + 1 < N`, the correlation of the two ends of the temporal bond at
position `p` from time `s` to time `s + 1` is at least `w`. -/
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
