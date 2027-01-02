/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.SlabExit
import LGTLean.Examples.IsingBoundary.SlabLong

/-!
# A polynomial lower bound on free face correlations when the exit test fails

The slab is the classical Ising model on `(ℤ/L)² × {0, …, N−1}`, periodic in space and free at the
two ends of the time direction, with bond parameter `τ` on spatial bonds and `w` on temporal bonds
(`slabCoupling L N w τ`). `pt L N p s` is the vertex at position `p` and time `s`, and
`slabPair L N w τ x y = ⟨σ_x σ_y⟩` is the two-point function. The correlation with the spin at the
origin of the free face is `faceResponse L N w τ s p = ⟨σ_{(0,0)} σ_{(p,s)}⟩`.

On the space-time torus `(ℤ/L)² × ℤ/N` with the same bond parameters, the exit weight
`exitWeight _ _ U x` is the sum, over the bonds `e` leaving the set `U`, of the parameter of `e`
times the correlation of the spins at `x` and at the end of `e` in `U`, in the model restricted to
`U`. Assume that all exit weights of sets that avoid the coordinate planes through the origin
(`walls`) are larger than `1/2`. If `1/2 ≤ w < 1`, `0 < τ < 1`, `S ≥ 128 L⁵ (1 + τ)²/τ`,
`2S + 2 < N`, `N τ ≤ C L⁵` with `C ≥ 1`, and `2 (r + 1) ≤ L`, then for one of the two directions `i`
the correlation on the free face of the spins at `0` and `2r e_i` is at least `1/(65536 C² L¹⁶)`.

Let `m(s)` be the sum of the correlations of a boundary spin with the slice at time `s`. If
`m(s) ≥ 1/8` up to time `S`, the infrared bound gives the result. Otherwise take the first time `t`
with `m(t) ≤ 1/8`. The temporal faces of a box of temporal radius `t` contribute at most `1/4` to
its exit weight, so some correlation with a spatial face is large. A reflection gives a pair at
distance `2r` at time `t`, and two correlations of size `1/(16 L²)` join it to the free face.

## Main results

* `LGT.Ising.Boundary.slab_bound`: the lower bound.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (sides)

variable {L N : ℕ} [NeZero L] [NeZero N] {w τ C : ℝ} {K r t S : ℕ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝔹" => Box (sides L N)
local notation "B" => centredBox (sides L N) (sides K (t + 1)) (sides r t)

private theorem side_bound (hw : 0 ≤ w) (hw' : w < 1) (ht : 0 ≤ τ) (ht' : τ < 1)
    (hk : r < K) (hl : 2 * K ≤ L) (hn : 2 * t + 2 < N)
    (hc : 1 ≤ C) (hc' : N * τ ≤ C * (L : ℝ) ^ 5)
    (hm : faceMass L N w τ t ≤ 1 / 8)
    (he : 1 / 2 < exitWeight (sides L N) (spaceTime τ w) B (pt L N (fun _ ↦ K) (t + 1 : ℕ))) :
    ∃ (s : ZMod N) (p : 𝕍) (i : Fin 2), (p i = r ∨ p i = -r) ∧
      1 / (16 * C * (L : ℝ) ^ 6) ≤ slabPair L N w τ (pt L N 0 t) (pt L N p s) := by
  let α := 1 / (16 * C * (L : ℝ) ^ 6)
  have hp := NeZero.pos L
  have ha : 0 < α := by unfold α; positivity
  by_contra! h
  have hu := exit_slab hw hw' ht ht' hk hl hn ha.le fun s p i hi ↦ (h _ _ _ hi).le
  have hs : 4 * L * N * τ * α ≤ 1 / 4 := by
    unfold α
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg L)]
  linarith only [hs, he, hu, hm]

private theorem face_internal (hk : r < K) (hl : 2 * K ≤ L) (hn : 2 * t + 2 < N) :
    Disjoint B (walls _) ∧ pt L N (fun _ ↦ K) (t + 1 : ℕ) ∈ B := by
  have hr (i) : sides r t i < sides K (t + 1) i := by
    cases i
    exacts [Nat.lt_succ_self _, hk]
  have hs (i) : sides K (t + 1) i < sides L N i := by
    cases i
    · change t + 1 < N
      omega
    change K < L
    omega
  constructor
  · refine disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨i, hi⟩ := (mem_filter.mp hv').2
    have hu := ((mem_filter.mp hv).2 i).2
    rw [hi, ZMod.val_zero, zero_add] at hu
    exact (hr i).not_ge hu
  refine mem_filter.mpr ⟨mem_univ _, fun i ↦ ?_⟩
  have hv : (pt L N (fun _ ↦ K) (t + 1 : ℕ) i).val = sides K (t + 1) i := by
    convert ZMod.val_natCast_of_lt (hs i) using 2
    cases i <;> rfl
  rw [hv]
  exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-- Let `1/2 ≤ w < 1`, `0 < τ < 1`, `r < K`, `2K ≤ L`, `128 L⁵ (1 + τ)²/τ ≤ S`, `2S + 2 < N`,
`C ≥ 1` and `N τ ≤ C L⁵`. If no set that avoids the coordinate planes through the origin has an exit
weight at most `1/2`, then there is a direction `i` such that the correlation of the spins at `0`
and `2r e_i` on the free face is at least `1/(65536 C² L¹⁶)`. -/
theorem slab_bound (hw : 1 / 2 ≤ w) (hw' : w < 1) (ht : 0 < τ) (ht' : τ < 1)
    (hk : r < K) (hl : 2 * K ≤ L) (hn : 2 * S + 2 < N)
    (hs : 128 * (L : ℝ) ^ 5 * ((1 + τ) ^ 2 / τ) ≤ S)
    (hc : 1 ≤ C) (hc' : N * τ ≤ C * (L : ℝ) ^ 5)
    (hno : ¬ ∃ U : Finset (𝔹), Disjoint U (walls _) ∧ ∃ x ∈ U,
      exitWeight _ (spaceTime τ w) U x ≤ 1 / 2) :
    ∃ i : Fin 2, 1 / (65536 * C ^ 2 * (L : ℝ) ^ 16) ≤
      faceResponse L N w τ 0 (Pi.single i (2 * r)) := by
  have hw₀ : 0 ≤ w := le_trans (by norm_num) hw
  have hp := NeZero.pos L
  by_cases hex : ∃ t ≤ S, faceMass L N w τ t ≤ 1 / 8
  · obtain ⟨t, hts, hm, u, hu⟩ := faceMass_balance hw₀ hw' ht.le ht' hw (by omega) hex
    have hn' : 2 * t + 2 < N := by omega
    obtain ⟨h₁, h₂⟩ := face_internal hk hl hn'
    have he := lt_of_not_ge fun h ↦ hno ⟨_, h₁, _, h₂, h⟩
    obtain ⟨s, p, i, hi, hs⟩ := side_bound hw₀ hw' ht.le ht' hk hl hn' hc hc' hm he
    refine ⟨i, ?_⟩
    have hnᵢ : (-p) i = r ∨ (-p) i = -r := by
      rw [Pi.neg_apply]
      rcases hi with h | h <;> simp [h]
    rw [slab_comm] at hs
    have he' := slab_add (w := w) (τ := τ) 0 (-p) p s (t : ZMod N)
    rw [zero_add, neg_add_cancel] at he'
    rw [he'] at hs
    have hj := (pow_le_pow_left₀ (by positivity) hs 2).trans
      (square_side (L := L) (N := N) (r := r) hw₀ hw' ht.le ht' s t (-p) i hnᵢ)
    have hu' := pow_le_pow_left₀ (by positivity) hu 2
    have hh := (mul_le_mul hu' hj (sq_nonneg _) (sq_nonneg _)).trans
      (attach_face (N := N) hw₀ hw' ht.le ht' t u (Pi.single i (2 * r)))
    exact le_trans (le_of_eq (by ring)) hh
  have hm (s : ℕ) (h : s ≤ S) : 1 / 8 ≤ faceMass L N w τ s :=
    le_of_not_gt fun h' ↦ hex ⟨s, h, h'.le⟩
  refine ⟨0, le_trans ?_ (large_face (S := S) (N := N) hw₀ hw' ht ht' (by omega) hs hm _)⟩
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hp
  have hC : 256 ≤ 65536 * C ^ 2 := by nlinarith
  gcongr
  norm_num

end LGT.Ising.Boundary
