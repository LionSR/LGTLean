/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.SlabSymmetry

/-!
# Correlations in a box bounded by correlations in a slab

The slab is the classical Ising model on `(ℤ/L)² × {0, …, N−1}`, periodic in space and free at the
two ends of the time direction, with bond parameter `τ` on spatial bonds and `w` on temporal bonds
(`slabCoupling L N w τ`). `pt L N p s` is the vertex at position `p` and time `s`, and
`slabPair L N w τ x y = ⟨σ_x σ_y⟩` is the two-point function.

Let `B` be a box in the space-time torus `(ℤ/L)² × ℤ/N` with centre at time `t + 1` and temporal
radius `t`, so that its temporal faces are at the times `1` and `2t + 1`. `freePair w τ B` is the
two-point function of the Ising model restricted to `B`, with the same bond parameters. By
Griffiths' inequality it is at most the two-point function of a slab that contains `B`. Translating
by one time step, or reflecting in time, moves the lower or the upper face of `B` to the free face
of the slab at time `0`, and the centre to time `t`.

## Main definitions

* `LGT.Ising.Boundary.freePair`: the two-point function of the model restricted to a set.

## Main results

* `LGT.Ising.Boundary.box_lower`: correlations of the centre, after a translation in time.
* `LGT.Ising.Boundary.box_upper`: correlations of the centre with the upper face.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (sides)

variable {L N : ℕ} [NeZero L] [NeZero N] {w τ : ℝ} {K r t : ℕ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝔹" => Box (sides L N)
local notation "𝔼" => Box (sides L N) × Option (Fin 2)
local notation "B" => centredBox (sides L N) (sides K (t + 1)) (sides r t)

/-- The two-point function of the Ising model on `(ℤ/L)² × ℤ/N` with only the bonds that have both
ends in the set `S`. -/
def freePair (w τ : ℝ) (S : Finset (𝔹)) (x y : 𝔹) :=
  mean (bsrc _) (bdst _) (Ising.inner (bsrc _) (bdst _) S
    (dirCoupling _ (spaceTime τ w))) (fun σ ↦ spin {x} σ * spin {y} σ)

variable (hw : 0 ≤ w) (hw' : w < 1) (ht : 0 ≤ τ) (ht' : τ < 1)

include hw hw' ht ht'

omit hw' ht' in
private theorem compare {S : Finset (𝔹)} {g : 𝔼 → ℝ} (hg : ∀ e, 0 ≤ g e ∧ g e < 1)
    (hi : ∀ e, bsrc _ e ∈ S → bdst _ e ∈ S → dirCoupling _ (spaceTime τ w) e = g e)
    (x y : 𝔹) :
    freePair w τ S x y ≤ mean (bsrc _) (bdst _) g (fun σ ↦ spin {x} σ * spin {y} σ) := by
  apply mean_mono _ _ (fun e ↦ (hg e).2) ((isPositive_spin _).mul (isPositive_spin _))
  · intro e
    unfold Ising.inner
    split
    · rcases e with ⟨v, _ | i⟩
      exacts [hw, ht]
    exact le_rfl
  · intro e
    unfold Ising.inner
    split
    · rename_i h
      exact (hi e h.1 h.2).le
    exact (hg e).1

/-- For `0 ≤ w, τ < 1`, the correlation in the box of the spins at `(p, t + 1)` and `(q, s)` is at
most the correlation in the slab of the spins at `(p, t)` and `(q, s − 1)`. -/
theorem box_lower (p q : 𝕍) (s : ZMod N) :
    freePair w τ B (pt L N p (t + 1 : ℕ)) (pt L N q s) ≤
      slabPair L N w τ (pt L N p t) (pt L N q (s - 1)) := by
  let k := slabCoupling L N w τ
  let u := pt L N 0 (-1)
  have he := translate_box k u (pt L N p (t + 1 : ℕ)) (pt L N q s)
  unfold u at he
  rw [pt_add, pt_add, add_zero, add_zero, Nat.cast_succ, add_neg_cancel_right,
    ← sub_eq_add_neg, ← Nat.cast_succ] at he
  rw [slabPair, ← he]
  refine compare (L := L) (N := N) hw ht (fun _ ↦
    slabCoupling_bounds (L := L) (N := N) hw hw' ht ht' _) ?_ _ _
  rintro ⟨v, _ | i⟩ hv _
  · have hs : t + 1 ≤ (v none).val + t := ((mem_filter.mp hv).2 none).2
    have hz : v none ≠ 0 := by
      intro h
      rw [h, ZMod.val_zero] at hs
      omega
    change w = openTime w (v none + -1)
    unfold openTime
    rw [neg_add_cancel_right, ite_eq_right hz]
  · rfl

/-- For `0 ≤ w, τ < 1` and `2t + 2 < N`, the correlation in the box of the spins at `(p, t + 1)` and
`(q, 2t + 1)`, on the upper face, is at most the correlation in the slab of the spins at `(p, t)`
and `(q, 0)`. -/
theorem box_upper (hn : 2 * t + 2 < N) (p q : 𝕍) :
    freePair w τ B (pt L N p (t + 1 : ℕ)) (pt L N q (2 * t + 1 : ℕ)) ≤
      slabPair L N w τ (pt L N p t) (pt L N q 0) := by
  let k := slabCoupling L N w τ
  let c : ZMod N := (2 * t + 1 : ℕ)
  let R := boxReflection (M := sides L N) none c
  have hp (v : 𝕍) (s : ZMod N) : R (pt L N v s) = pt L N v (c - s) := by
    funext j
    rcases j with _ | i <;> simp [R, boxReflection] <;> rfl
  have he := reflect_box k none c (pt L N p (t + 1 : ℕ)) (pt L N q c)
  have hc : c - (t + 1 : ℕ) = (t : ZMod N) := by
    unfold c
    push_cast
    ring
  rw [hp, hp, hc, sub_self] at he
  rw [slabPair, ← he]
  refine compare (L := L) (N := N) hw ht (fun _ ↦
    slabCoupling_bounds (L := L) (N := N) hw hw' ht ht' _) ?_ _ _
  rintro ⟨v, _ | i⟩ _ hv
  · have hs : ((v + Pi.single none 1 : 𝔹) none).val ≤ t + 1 + t := ((mem_filter.mp hv).2 none).1
    have hz : v none ≠ c := by
      intro h
      rw [Pi.add_apply, Pi.single_eq_same, h] at hs
      change ((c + 1 : ZMod N)).val ≤ _ at hs
      unfold c at hs
      rw [← Nat.cast_succ, ZMod.val_natCast_of_lt hn] at hs
      omega
    change w = openTime w ((R v - Pi.single none 1 : 𝔹) none)
    rw [Pi.sub_apply, Pi.single_eq_same, openTime, sub_add_cancel]
    refine (ite_eq_right ?_).symm
    simp only [R, boxReflection, Equiv.coe_fn_mk, Function.update_self]
    exact sub_ne_zero.mpr (Ne.symm hz)
  · rfl

end LGT.Ising.Boundary
