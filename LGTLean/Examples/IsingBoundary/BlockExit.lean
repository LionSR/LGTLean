/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.BlockBox

/-!
# Failure of the exit test bounds block correlations from below

Consider the classical ferromagnetic Ising model on the torus `(ℤ/L)² × ℤ/N`, with bond parameter
`tanh y` on spatial bonds and `w` on temporal bonds, `0 ≤ w < 1`, `y ≥ 0`. The exit weight
`exitWeight _ _ S x` of a set `S` of vertices and `x ∈ S` is the sum, over the bonds `e` leaving
`S`, of the parameter of `e` times the correlation of the spins at `x` and at the end of `e` in `S`,
in the model restricted to `S`.

Assume that every set `S` which avoids the coordinate planes through the origin has all its exit
weights larger than `1/2`. Let `D = [0, 3R)²` with `4R ≤ L`, and let `B(t)` be the correlation of
the sums of the spins over `D` at two times with separation `t` (`timeBlock w y D 0 t`). Then, for
`h < k` and `2k ≤ N`, `R³/2 ≤ 4 (2h + 1) tanh y · B(0) + 2R · B(h)`.

For the proof one applies the assumption to the boxes of spatial radius `r < R` and temporal radius
`h` with centres `(u, k)`, `u ∈ [R, 2R)²`, and sums over `r` and `u`. Each point lies on a spatial
face for at most two radii in each of the two directions, which bounds the contribution of the
spatial faces by that of the whole square without a factor `R`.

## Main results

* `LGT.Ising.Boundary.block_exit`: the inequality above.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement

variable {L N : ℕ} [NeZero L] [NeZero N] {w y : ℝ} {R r h k : ℕ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝔹" => Box (sides L N)
local notation "D" => boxSites L 0 (3 * R)
local notation "W" => blockWindow N k h

variable (hw : 0 ≤ w) (hw₁ : w < 1) (hy : 0 ≤ y) (hl : 4 * R ≤ L) (hn : 2 * k ≤ N)
  (hh : h < k)
  (hno : ¬ ∃ U : Finset (Box (sides L N)), Disjoint U (walls _) ∧ ∃ x ∈ U,
    exitWeight _ (spaceTime (Real.tanh y) w) U x ≤ 1 / 2)

include hw hw₁ hy hl hn hh hno

private theorem radius_exit {u : 𝕍} (hu : u ∈ boxSites L R (2 * R)) (hr : r < R) :
    1 / 2 ≤ ∑ q ∈ D, ∑ z ∈ W, (faceCount z.val k h * w +
      (∑ i, faceCount (q i).val (u i).val r) * Real.tanh y) *
      timePair L N w y (pt L N u k) (pt L N q z) := by
  obtain ⟨hb, hx⟩ := block_internal hl hn hu hr hh
  have he := lt_of_not_ge fun h ↦ hno ⟨_, hb, _, hx, h⟩
  have he' := exitWeight_centredBox_le_sum (M := sides L N)
    (t := spaceTime (Real.tanh y) w)
    (fun i ↦ (spaceTime_mem hw hw₁ hy i).1) (fun i ↦ (spaceTime_mem hw hw₁ hy i).2)
    (block_radii hl hu hr hh) (block_bounds hl hn hu) (pt L N u k)
  refine he.le.trans (he'.trans ?_)
  refine (sum_le_sum_of_subset_of_nonneg (block_inside hl hu hr) (fun v _ _ ↦
    sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (faceCount_nonneg _ _ _)
      (spaceTime_mem hw hw₁ hy i).1) (timePair_nonneg hw hw₁ hy _ _))).trans ?_
  rw [sum_image (columnEquiv L N).injective.injOn, sum_product]
  refine le_of_eq (sum_congr rfl fun q _ ↦ sum_congr rfl fun z _ ↦ ?_)
  rw [Fintype.sum_option, ← sum_mul, ← add_mul, sum_mul]
  rfl

private theorem centre_exit {u : 𝕍} (hu : u ∈ boxSites L R (2 * R)) :
    R / 2 ≤ ∑ q ∈ D, ∑ z ∈ W, (4 * Real.tanh y + R * faceCount z.val k h) *
      timePair L N w y (pt L N u k) (pt L N q z) := by
  have he := sum_le_sum (s := range R) fun r hr ↦
    radius_exit hw hw₁ hy hl hn hh hno hu (mem_range.mp hr)
  rw [sum_const, card_range, nsmul_eq_mul, mul_one_div, sum_comm] at he
  refine he.trans (sum_le_sum fun q _ ↦ ?_)
  rw [sum_comm]
  refine sum_le_sum fun z _ ↦ ?_
  rw [← sum_mul, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul,
    sum_comm, Fin.sum_univ_two, add_comm]
  refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (timePair_nonneg hw hw₁ hy _ _)
  · refine mul_le_mul_of_nonneg_right ?_ (tanh_nonneg hy)
    linarith only [sum_faceCount (q 0).val (u 0).val R, sum_faceCount (q 1).val (u 1).val R]
  · gcongr
    exact mul_le_of_le_one_right (faceCount_nonneg _ _ _) hw₁.le

private theorem block_exit_sum :
    R ^ 3 / 2 ≤ ∑ z ∈ W, (4 * Real.tanh y + R * faceCount z.val k h) *
      timeBlock w y D (k : ZMod N) z := by
  have he := sum_le_sum (s := boxSites L R (2 * R)) fun _ hu ↦
    centre_exit hw hw₁ hy hl hn hh hno hu
  rw [sum_const, nsmul_eq_mul, card_boxSites R (by omega : 2 * R ≤ L),
    show 2 * R - R = R by omega, Nat.cast_pow] at he
  have he' := he.trans (sum_le_sum_of_subset_of_nonneg (boxSites_middle hl)
    (fun p _ _ ↦ sum_nonneg fun q _ ↦ sum_nonneg fun z _ ↦ mul_nonneg
      (add_nonneg (mul_nonneg (by norm_num) (tanh_nonneg hy))
        (mul_nonneg (Nat.cast_nonneg _) (faceCount_nonneg _ _ _)))
      (timePair_nonneg hw hw₁ hy _ _)))
  rw [sum_congr rfl fun _ _ ↦ sum_comm, sum_comm] at he'
  refine le_trans (le_of_eq ?_) (he'.trans (le_of_eq ?_))
  · ring
  · simp only [timeBlock, mul_sum]

omit hw hw₁ hy hl hn hh hno in
private theorem face_time_sum :
    ∑ z ∈ W, faceCount z.val k h ≤ 2 := by
  have h₁ : ((W).filter fun z ↦ z.val = k + h).card ≤ 1 := by
    refine card_le_one.mpr fun z hz z' hz' ↦ ?_
    exact ZMod.val_injective N ((mem_filter.mp hz).2.trans (mem_filter.mp hz').2.symm)
  have h₂ : ((W).filter fun z ↦ z.val + h = k).card ≤ 1 := by
    refine card_le_one.mpr fun z hz z' hz' ↦ ZMod.val_injective N ?_
    exact Nat.add_right_cancel ((mem_filter.mp hz).2.trans (mem_filter.mp hz').2.symm)
  simp only [faceCount, sum_add_distrib, sum_boole]
  exact_mod_cast show _ + _ ≤ 2 by exact Nat.add_le_add h₁ h₂

omit hw hw₁ hy hl hn hh hno in
private theorem face_time_eq (z : ZMod N) :
    faceCount z.val k h * timeBlock w y D (k : ZMod N) z =
      faceCount z.val k h * timeBlock w y D (0 : ZMod N) h := by
  by_cases h₁ : z.val = k + h
  · have hz : z - k = (h : ZMod N) := by
      rw [← ZMod.natCast_zmod_val z, h₁, Nat.cast_add, add_sub_cancel_left]
    rw [timeBlock_shift _ _ _ (k : ZMod N), hz]
  by_cases h₂ : z.val + h = k
  · have hz : k - z = (h : ZMod N) := by
      rw [← h₂, Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel_left]
    rw [timeBlock_comm _ _ _ (k : ZMod N), timeBlock_shift _ _ _ z, hz]
  simp only [faceCount, ite_eq_right h₁, ite_eq_right h₂, add_zero, zero_mul]

/-- Let `4R ≤ L`, `h < k` and `2k ≤ N`, and suppose that no set avoiding the coordinate planes
through the origin has an exit weight at most `1/2`. Then
`R³/2 ≤ 4 (2h + 1) tanh y · B(0) + 2R · B(h)`, where `B(t)` is the correlation of the sums of the
spins over `[0, 3R)²` at time separation `t`. The first term comes from the spatial faces of the
boxes, the second from the two temporal faces. -/
theorem block_exit :
    R ^ 3 / 2 ≤ 4 * (2 * h + 1) * Real.tanh y * timeBlock w y D (0 : ZMod N) 0 +
      2 * R * timeBlock w y D (0 : ZMod N) h := by
  have he := block_exit_sum hw hw₁ hy hl hn hh hno
  simp only [add_mul, sum_add_distrib, mul_assoc (R : ℝ), face_time_eq] at he
  refine he.trans (add_le_add ?_ ?_)
  · have ht := tanh_nonneg hy
    refine (sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (timeBlock_le hw hw₁ hy D k z)
      (mul_nonneg (by norm_num) ht)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hn' := timeBlock_nonneg (N := N) hw hw₁ hy D 0 0
    exact (mul_le_mul_of_nonneg_right (card_window_le N k h) (by positivity)).trans
      (le_of_eq (by ring))
  · rw [← mul_sum, ← sum_mul, ← mul_assoc, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left face_time_sum (Nat.cast_nonneg _))
      (timeBlock_nonneg hw hw₁ hy _ _ _)

end LGT.Ising.Boundary
