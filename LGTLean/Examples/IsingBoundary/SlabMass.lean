/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.SlabSymmetry

/-!
# The total correlation of a boundary spin with a time slice

The slab is the classical Ising model on `(ℤ/L)² × {0, …, N−1}`, periodic in space and free at the
two ends of the time direction, with bond parameter `τ` on spatial bonds and `w` on temporal bonds
(`slabCoupling L N w τ`). `pt L N p s` is the vertex at position `p` and time `s`. The correlation
with the spin at the origin of the free face is `faceResponse L N w τ s p = ⟨σ_{(0,0)} σ_{(p,s)}⟩`.

Let `m(s) = ∑_p faceResponse L N w τ s p` (`faceMass`). For `0 ≤ w, τ < 1` one has `m(0) ≥ 1`, and
one step in time, for `s + 1 < N`, reduces it by at most the factor `w`, `m(s + 1) ≥ w m(s)`. So if
`w ≥ 1/2` and `m` takes a value at most `1/8` at some time up to `S`, then at the first such time
`m(t) ≥ 1/16`, and since the slice has `L²` sites some correlation at time `t` is at least
`1/(16 L²)`.

## Main definitions

* `LGT.Ising.Boundary.faceMass`: the sum `m(s)` of the correlations with a time slice.

## Main results

* `LGT.Ising.Boundary.faceMass_step`: the bound for one time step.
* `LGT.Ising.Boundary.faceMass_balance`: a time with simultaneous upper and lower bounds.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

variable {L N : ℕ} [NeZero L] [NeZero N] {w τ : ℝ}

local notation "𝕍" => Fin 2 → ZMod L

/-- The sum over all positions `p` of the correlation of the spin at the origin of the free face
with the spin at position `p` and time `s`. -/
def faceMass (L N : ℕ) [NeZero L] [NeZero N] (w τ : ℝ) (s : ZMod N) :=
  ∑ p, faceResponse L N w τ s p

variable (hw : 0 ≤ w) (hw' : w < 1) (ht : 0 ≤ τ) (ht' : τ < 1)

include hw hw' ht ht'

/-- For `0 ≤ w, τ < 1`, the sum at time `0` is at least `1`, the contribution of the spin at the
origin itself. -/
theorem faceMass_zero : 1 ≤ faceMass L N w τ 0 := by
  refine le_trans ?_ (single_le_sum (f := faceResponse L N w τ 0)
    (fun p _ ↦ slab_nonneg hw hw' ht ht' _ _) (mem_univ 0))
  exact (slab_self hw hw' ht ht' _).ge

/-- For `0 ≤ w, τ < 1` and `s + 1 < N`, the sum at time `s + 1` is at least `w` times the sum at
time `s`. -/
theorem faceMass_step {s : ℕ} (hs : s + 1 < N) :
    faceMass L N w τ s * w ≤ faceMass L N w τ (s + 1 : ℕ) := by
  rw [faceMass, faceMass, sum_mul]
  exact sum_le_sum fun p _ ↦
    (mul_le_mul_of_nonneg_left (slab_vertical hw hw' ht ht' p hs)
      (slab_nonneg hw hw' ht ht' _ _)).trans (slab_mul hw hw' ht ht' _ _ _)

/-- Let `1/2 ≤ w < 1`, `0 ≤ τ < 1` and `S < N`. If the sum is at most `1/8` at some time up to `S`,
then there are a time `t ≤ S` at which it is at most `1/8` and a position `u` with
`faceResponse t u ≥ 1/(16 L²)`. -/
theorem faceMass_balance (hw₀ : 1 / 2 ≤ w) {S : ℕ} (hs : S < N)
    (hex : ∃ t ≤ S, faceMass L N w τ t ≤ 1 / 8) :
    ∃ t ≤ S, faceMass L N w τ t ≤ 1 / 8 ∧
      ∃ u, 1 / (16 * (L : ℝ) ^ 2) ≤ faceResponse L N w τ t u := by
  classical
  let t := Nat.find hex
  obtain ⟨hts, hm⟩ : t ≤ S ∧ faceMass L N w τ t ≤ 1 / 8 := Nat.find_spec hex
  have hm' : 1 / 16 ≤ faceMass L N w τ t := by
    have hne : t ≠ 0 := by
      intro h
      rw [h, Nat.cast_zero] at hm
      linarith only [hm, faceMass_zero (L := L) (N := N) hw hw' ht ht']
    obtain ⟨s, he⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hu : 1 / 8 ≤ faceMass L N w τ s := le_of_not_gt fun h ↦
      Nat.find_min hex (m := s) (by change s < t; omega) ⟨by omega, h.le⟩
    rw [he]
    refine le_trans ?_ (faceMass_step hw hw' ht ht' (s := s) (by omega))
    exact (by norm_num : (1 : ℝ) / 16 = 1 / 8 * (1 / 2)).le.trans
      (mul_le_mul hu hw₀ (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1 / 8).trans hu))
  refine ⟨t, hts, hm, ?_⟩
  obtain ⟨u, _, hu⟩ := exists_max_image univ (faceResponse L N w τ t) univ_nonempty
  have hc := hm'.trans (sum_le_sum hu)
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Nat.cast_pow] at hc
  refine ⟨u, ?_⟩
  have hL := NeZero.pos L
  rw [div_le_iff₀ (by positivity)]
  linarith only [hc]

end LGT.Ising.Boundary
