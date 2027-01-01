/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Examples.CompactQEDColumns
import LGTLean.Examples.CompactQEDStaticPotential

/-!
# The cost of the horizontal winding of compact QED

Let `W(r)` be the neutral energy at horizontal winding `-r` minus
the vacuum energy. On an `M` by `N` torus the diamagnetic inequality
gives `W(r) ≥ g² M r²/(2N)`. Translation by a constant horizontal
field gives an exact relation between `W(r+N)` and `W(r)`. Together
these statements give `W(0)=0` and reduce a minimization over all
integers to one period.

These are results for the Hamiltonian of arXiv:1503.02312v2, line 726,
with winding as in arXiv:2006.10038v2, lines 160–162.
-/

open Finset

noncomputable section

namespace LGT.CompactQED

open FluxTail AbelianDuality RectangularTorus

variable {M N : ℕ} [NeZero M] [NeZero N] {g : ℝ}

/-- The real electrostatic cost of the prescribed flux is a lower
bound at all nonzero couplings. -/
theorem windingCost_lower (M N : ℕ) [NeZero M] [NeZero N] (hg : g ≠ 0) (r : ℤ) :
    g ^ 2 * M / (2 * N) * (r : ℝ) ^ 2 ≤ windingCost M N g r := by
  let T := rectangularTorus M N
  let u := fun _ : ZMod M ↦ -(r : ℝ) / N
  have hc (l) (hl : l ∈ windingSector M N r) :
      ∑ e, columns N u e * (l e : ℝ) = (M : ℝ) * (-(r : ℝ) / N) * -r := by
    have hh : T.divergence l = 0 := funext hl.1
    rw [sum_columns_mul hh, show horizontal l = -r from hl.2]
    simp [u, ZMod.card]
  have h := add_le_groundEnergy_linear (Λ := T) (plaq := torusPlaquettes M N)
    hg (windingSector_nonempty M N r) (columns N u) hc
  rw [sum_sq_columns] at h
  simp only [u, sum_const, card_univ, nsmul_eq_mul, ZMod.card] at h
  rw [windingCost, le_sub_iff_add_le, add_comm]
  refine le_trans (le_of_eq ?_) h
  congr 1
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp
  ring

theorem windingCost_nonneg (M N : ℕ) [NeZero M] [NeZero N] (hg : g ≠ 0) (r : ℤ) :
    0 ≤ windingCost M N g r :=
  le_trans (by positivity) (windingCost_lower M N hg r)

/-- The neutral vacuum energy is attained at zero horizontal winding.
A strictly positive lower bound in this sector would extend to every
winding because the other windings cost at least `g²M/(2N)`. -/
theorem windingCost_zero (M N : ℕ) [NeZero M] [NeZero N] (hg : g ≠ 0) :
    windingCost M N g 0 = 0 := by
  refine le_antisymm ?_ (windingCost_nonneg M N hg 0)
  by_contra! h
  let T := rectangularTorus M N
  let u : ZMod M → ℤ := 0
  have hz : columnPotential N g u = 0 := by
    simp only [columnPotential, staticPotential, u, columnCharge, Pi.zero_apply, sub_self,
      groundEnergy_gauss hg]
  have hm := NeZero.pos M
  have hn := NeZero.pos N
  have hmin : 0 < min (windingCost M N g 0) (g ^ 2 * M / (2 * N)) :=
    lt_min h (by positivity)
  apply (not_lt_of_ge (show min (windingCost M N g 0) (g ^ 2 * M / (2 * N)) ≤
      columnPotential N g u from ?_)) (hz.symm ▸ hmin)
  apply le_columnPotential
  intro r
  simp only [columnShift, u, Pi.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sum_const_zero, mul_zero, zero_div, sub_self, add_zero]
  by_cases hr : r = 0
  · rw [hr]
    exact min_le_left _ _
  refine (min_le_right _ _).trans (le_trans ?_ (windingCost_lower M N hg r))
  have hr' : 1 ≤ (r : ℝ) ^ 2 := by
    have hsq : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    exact_mod_cast (show (1 : ℤ) ≤ r ^ 2 by omega)
  exact le_mul_of_one_le_right (by positivity) hr'

/-- The nonquadratic part of the winding cost is periodic with
period `N`. This equality holds at the level of all Rayleigh bounds
by `mem_minMaxBounds_columns_iff`. -/
theorem windingCost_add_period (M N : ℕ) [NeZero M] [NeZero N] (g : ℝ) (r : ℤ) :
    windingCost M N g (r + N) = windingCost M N g r + g ^ 2 * M * (r + (N : ℝ) / 2) := by
  let u : ZMod M → ℤ := fun _ ↦ -1
  have he : columnSector N u r = windingSector M N (r + N) := by
    simp [columnSector, windingSector, columnCharge, u, sub_eq_add_neg, add_comm]
  have hh := groundEnergy_columns N g u r
  rw [he] at hh
  simp only [columnShift, u, Int.cast_neg, Int.cast_one, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul] at hh
  simp only [windingCost, hh]
  ring

/-- Translating the zero-winding vacuum by one unit on every horizontal
edge realizes the exact cost of winding `-N`. -/
theorem windingCost_period (M N : ℕ) [NeZero M] [NeZero N] (hg : g ≠ 0) :
    windingCost M N g N = g ^ 2 * M * (N : ℝ) / 2 := by
  have h := windingCost_add_period M N g 0
  rw [zero_add, windingCost_zero M N hg, Int.cast_zero, zero_add, zero_add] at h
  rw [h]
  ring

/-- At every coupling a unit of winding has a positive cost. -/
theorem windingCost_linear (M N : ℕ) [NeZero M] [NeZero N] (hg : g ≠ 0) (r : ℤ)
    (hr : 0 ≤ r) : g ^ 2 * M / (2 * N) * r ≤ windingCost M N g r := by
  refine le_trans ?_ (windingCost_lower M N hg r)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : r ≤ r ^ 2 := by
    nlinarith [show 0 ≤ r * (r - 1) by
      by_cases h : r = 0
      · simp [h]
      · exact mul_nonneg hr (by omega)]
  exact_mod_cast he

end LGT.CompactQED
