/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Examples.CompactQEDWindingCost

/-!
# Static wall energy as a finite minimum over windings

Let `W(r)` be the neutral winding energies on an `M` by `N` torus
relative to the vacuum. Consider the concave function

  `V(s) = min_{0 ≤ r ≤ N} [ W(r) + g² (N/2 - r) s ]`.

For an integer `0 ≤ s ≤ M`, this is the exact cost of putting one
unit of horizontal flux on any `s` columns and prescribing its
divergence as the static charge. Only the charges are prescribed.
The Hamiltonian still acts on the entire untruncated sector.
For two opposite walls separated by `s` columns, use a consecutive
set of columns. Between integer arguments the formula defines a
concave interpolation.

These statements are deductions for the compact QED Hamiltonian in
arXiv:1503.02312v2, line 726, with Gauss law as in lines 749–752.
-/

open Finset

noncomputable section

namespace LGT.CompactQED

variable {M N : ℕ} [NeZero M] [NeZero N] {g s : ℝ}

/-- The affine cost at a given opposing winding. -/
def wallLine (M N : ℕ) [NeZero M] [NeZero N] (g s : ℝ) (r : ℤ) : ℝ :=
  windingCost M N g r + g ^ 2 * ((N : ℝ) / 2 - r) * s

/-- The extension of the static wall energy to real separations by
the lower envelope of the `N+1` relevant winding sectors. -/
def wallPotential (M N : ℕ) [NeZero M] [NeZero N] (g s : ℝ) : ℝ :=
  (Icc (0 : ℤ) N).inf' ⟨0, by simp⟩ (wallLine M N g s)

theorem wallPotential_le (M N : ℕ) [NeZero M] [NeZero N] (g s : ℝ) {r : ℤ}
    (hr : 0 ≤ r) (hr' : r ≤ N) : wallPotential M N g s ≤ wallLine M N g s r :=
  inf'_le _ (mem_Icc.mpr ⟨hr, hr'⟩)

/-- At every separation at least one of the indicated sectors
realizes the minimum. -/
theorem exists_wallLine (M N : ℕ) [NeZero M] [NeZero N] (g s : ℝ) :
    ∃ r : ℤ, 0 ≤ r ∧ r ≤ N ∧ wallPotential M N g s = wallLine M N g s r := by
  obtain ⟨r, hr, he⟩ := exists_mem_eq_inf'
    (show (Icc (0 : ℤ) N).Nonempty from ⟨0, by simp⟩) (wallLine M N g s)
  exact ⟨r, (mem_Icc.mp hr).1, (mem_Icc.mp hr).2, he⟩

/-- Windings outside this interval cannot lower the energy.
Only separations in `[0,M]` are used here. -/
theorem wallPotential_le_all (hg : g ≠ 0) (hs : 0 ≤ s) (hs' : s ≤ M) (r : ℤ) :
    wallPotential M N g s ≤ wallLine M N g s r := by
  by_cases hr : 0 ≤ r
  · by_cases hr' : r ≤ N
    · exact wallPotential_le M N g s hr hr'
    let j := r - (N : ℤ)
    have hj : 0 < j := by unfold j; omega
    have hh := windingCost_add_period M N g j
    rw [show j + (N : ℤ) = r by unfold j; omega] at hh
    refine (wallPotential_le M N g s (r := N) (by omega) le_rfl).trans ?_
    have he : (r : ℝ) = j + (N : ℝ) := by simp [j]
    rw [wallLine, wallLine, hh, windingCost_period M N hg, he, Int.cast_natCast]
    have hn : 0 ≤ g ^ 2 * (j : ℝ) * ((M : ℝ) - s) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hs')
    linarith only [hn, windingCost_nonneg M N hg j]
  · refine (wallPotential_le M N g s (r := 0) le_rfl (by omega)).trans ?_
    have hn : (r : ℝ) ≤ 0 := by exact_mod_cast (show r ≤ 0 by omega)
    rw [wallLine, wallLine, windingCost_zero M N hg, Int.cast_zero]
    linarith only [windingCost_nonneg M N hg r,
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg g) hn) hs]

/-- At fixed first two moments, the charged sector is described by
the wall potential plus a classical scalar. -/
theorem columnPotential_eq_wallPotential (N : ℕ) [NeZero N] (hg : g ≠ 0) (u : ZMod M → ℤ)
    (hu : ∑ x, (u x : ℝ) = s) (hs : 0 ≤ s) (hs' : s ≤ M) :
    columnPotential N g u = wallPotential M N g s +
      g ^ 2 * N / 2 * ((∑ x, (u x : ℝ) ^ 2) - s) := by
  have he (r : ℤ) : windingCost M N g r + columnShift N g u r =
      wallLine M N g s r + g ^ 2 * N / 2 * ((∑ x, (u x : ℝ) ^ 2) - s) := by
    rw [wallLine, columnShift, hu]
    ring
  refine le_antisymm ?_ (le_columnPotential u fun r ↦ ?_)
  · obtain ⟨r, _, _, hr⟩ := exists_wallLine M N g s
    rw [hr, ← he]
    exact columnPotential_le N g u r
  · rw [he]
    exact add_le_add_left (wallPotential_le_all hg hs hs' r) _

/-- At integral separations the lower envelope gives the exact
potential of any binary pattern of that cardinality. -/
theorem columnPotential_binary (N : ℕ) [NeZero N] (hg : g ≠ 0) (u : ZMod M → ℤ)
    (hb : ∀ i, u i = 0 ∨ u i = 1) :
    columnPotential N g u = wallPotential M N g (∑ i, (u i : ℝ)) := by
  have hs : 0 ≤ ∑ i, (u i : ℝ) := by
    refine sum_nonneg fun i _ ↦ ?_
    rcases hb i with h | h <;> simp [h]
  have hs' : ∑ i, (u i : ℝ) ≤ M := by
    have hh : ∑ _ : ZMod M, (1 : ℝ) = M := by simp [ZMod.card]
    refine le_trans (sum_le_sum fun i _ ↦ ?_) hh.le
    rcases hb i with h | h <;> simp [h]
  have hsq : ∑ i, (u i : ℝ) ^ 2 = ∑ i, (u i : ℝ) := by
    refine sum_congr rfl fun i _ ↦ ?_
    rcases hb i with h | h <;> simp [h]
  rw [columnPotential_eq_wallPotential N hg u rfl hs hs', hsq, sub_self, mul_zero, add_zero]

/-- Concavity, including the physically relevant integer separations. -/
theorem concave_wallPotential (M N : ℕ) [NeZero M] [NeZero N] (g : ℝ) :
    ConcaveOn ℝ Set.univ (wallPotential M N g) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  obtain ⟨r, hr, hr', he⟩ := exists_wallLine M N g (a • x + b • y)
  rw [he]
  simp only [smul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (wallPotential_le M N g x hr hr') ha)
    (mul_le_mul_of_nonneg_left (wallPotential_le M N g y hr hr') hb)).trans_eq ?_
  unfold wallLine
  linear_combination windingCost M N g r * hab

/-- The electrostatic lower bound and two flux trials. In particular
the cost per unit area lies between `g² (1-s/M)/2` and `g²/2` for
`0 < s ≤ M/2`. -/
theorem wallPotential_bounds (M N : ℕ) [NeZero M] [NeZero N] (hg : g ≠ 0) (s : ℝ) :
    wallPotential M N g s ∈ Set.Icc (g ^ 2 * N / 2 * s * (1 - s / M))
      (g ^ 2 * N / 2 * min s (M - s)) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hn : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  constructor
  · obtain ⟨r, _, _, he⟩ := exists_wallLine M N g s
    rw [he, wallLine]
    refine le_trans ?_ (add_le_add_left (windingCost_lower M N hg r) _)
    have hsq := mul_nonneg (sq_nonneg g) (sq_nonneg ((M : ℝ) * r - N * s))
    field_simp
    linarith only [hsq]
  · have h₀ := wallPotential_le M N g s (r := 0) le_rfl (by omega)
    have h₁ := wallPotential_le M N g s (r := N) (by omega) le_rfl
    rw [wallLine, windingCost_zero M N hg, Int.cast_zero] at h₀
    rw [wallLine, windingCost_period M N hg, Int.cast_natCast] at h₁
    rcases le_total s ((M : ℝ) - s) with h | h
    · rw [min_eq_left h]
      linarith only [h₀]
    · rw [min_eq_right h]
      linarith only [h₁]

/-- Equality in the elementary flux trial is equivalent to a family
of lower bounds for the winding energies. No regularity or strict
convexity of these energies is assumed. -/
theorem wallPotential_eq_iff (hg : g ≠ 0) (hs : 0 ≤ s) (hs' : s ≤ M) :
    wallPotential M N g s = g ^ 2 * N / 2 * s ↔
      ∀ r : ℤ, 0 < r → g ^ 2 * s * r ≤ windingCost M N g r := by
  constructor
  · intro h r _
    have ht := wallPotential_le_all (N := N) hg hs hs' r
    rw [h, wallLine] at ht
    linarith only [ht]
  intro hw
  refine le_antisymm ?_ ?_
  · have ht := wallPotential_le M N g s (r := 0) le_rfl (by omega)
    rw [wallLine, windingCost_zero M N hg, Int.cast_zero] at ht
    linarith only [ht]
  · obtain ⟨r, hr, _, h⟩ := exists_wallLine M N g s
    rw [h, wallLine]
    rcases hr.eq_or_lt with h0 | hp
    · subst r
      rw [windingCost_zero M N hg, Int.cast_zero]
      exact le_of_eq (by ring)
    · linarith only [hw r hp]

/-- Flux quantization makes the parallel-wall energy exactly linear
out to separation `M/(2N)` at every nonzero coupling. -/
theorem wallPotential_linear (hg : g ≠ 0) (hs : 0 ≤ s) (hk : 2 * N * s ≤ M) :
    wallPotential M N g s = g ^ 2 * N / 2 * s := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hm : s ≤ M := by nlinarith
  apply (wallPotential_eq_iff hg hs hm).mpr
  intro r hr
  refine le_trans ?_ (windingCost_linear M N hg r hr.le)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [le_div_iff₀ (by linarith : 0 < 2 * (N : ℝ))]
  linarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg g)]

end LGT.CompactQED
