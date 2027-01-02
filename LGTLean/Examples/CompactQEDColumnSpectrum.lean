/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Examples.CompactQEDWindingCost

/-!
# Low energies of compact QED in the presence of charges constant along columns

Let `H` be the untruncated Hamiltonian of arXiv:1503.02312v2, line 726, on an `M × N` torus:
`(g²/2) ∑_e l_e²` on the integer fluxes `l` of the links, plus the shifts of `l` by the plaquette
boundaries with the coefficient `-1/(2 g²)`. Let `E₀` be its ground-state energy. For
`u : ℤ/M → ℤ` put the static charge `u(x) - u(x - 1)` on every site of the column `x`
(`columnCharge`).

Let `σ |r|` be a lower bound of the energy cost of a horizontal flux `-r` around the torus
(`windingCost`), and let `g² |∑_x u(x)| ≤ σ`. Then

* the least energy with these charges exceeds `E₀` by the classical energy
  `V = g² N ∑_x u(x)² / 2` of the field `u`;
* the min–max values with these charges, minus `V`, agree with those without charges, as far as
  they are below `E₀ + σ - g² |∑_x u(x)|`.

No bound on `∑ u(x)²` is needed. The proof translates the flux by `u` (see
`LGTLean/Examples/CompactQEDColumns.lean`), which changes the energy in the sector of horizontal
flux `-r` by `V - g² r ∑_x u(x)`.

## Main results

* `LGT.CompactQED.columnPotential_of_windingCost`: the first statement.
* `LGT.CompactQED.mem_minMaxBounds_column_low_iff`, `LGT.CompactQED.minMaxValue_column_low`: the
  second statement.
* `LGT.CompactQED.windingCost_abs`: at every coupling one can take `σ = g² M / (2 N)`.
-/

open Finset

noncomputable section

namespace LGT.CompactQED

open FluxTail Compression ZNLimit AbelianDuality RectangularTorus

variable {M N : ℕ} [NeZero M] [NeZero N] {g : ℝ}

local notation "T" => rectangularTorus M N
local notation "P" => torusPlaquettes M N
local notation "H" => hopData T P g
local notation "K" => hamiltonianKS T P g

variable {σ : ℝ}

private theorem windingCost_margin
    (hw : ∀ r : ℤ, σ * |(r : ℝ)| ≤ windingCost M N g r) (u : ZMod M → ℤ)
    (hu : g ^ 2 * |∑ i, (u i : ℝ)| ≤ σ) (r : ℤ) (hr : r ≠ 0) :
    columnShift N g u 0 + (σ - g ^ 2 * |∑ i, (u i : ℝ)|) ≤
      windingCost M N g r + columnShift N g u r := by
  have hr' : 1 ≤ |(r : ℝ)| := by
    have hp := abs_pos.mpr hr
    exact_mod_cast (show (1 : ℤ) ≤ |r| by omega)
  have hc := le_mul_of_one_le_right (sub_nonneg.mpr hu) hr'
  have hb := mul_le_mul_of_nonneg_left (le_abs_self ((r : ℝ) * ∑ i, (u i : ℝ))) (sq_nonneg g)
  rw [abs_mul] at hb
  simp only [columnShift, Int.cast_zero]
  linarith only [hc, hb, hw r]

/-- Suppose that the cost of the horizontal flux `-r` is at least `σ |r|` for all `r`, and that
`g² |∑_x u(x)| ≤ σ`. Then the least energy with the column charges of `u` exceeds the ground-state
energy by `g² N ∑_x u(x)² / 2`. -/
theorem columnPotential_of_windingCost (hg : g ≠ 0)
    (hw : ∀ r : ℤ, σ * |(r : ℝ)| ≤ windingCost M N g r) (u : ZMod M → ℤ)
    (hu : g ^ 2 * |∑ i, (u i : ℝ)| ≤ σ) :
    columnPotential N g u = g ^ 2 * ((N : ℝ) * (∑ i, (u i : ℝ) ^ 2) / 2) := by
  have h0 := windingCost_zero M N hg
  rw [show g ^ 2 * ((N : ℝ) * (∑ i, (u i : ℝ) ^ 2) / 2) = columnShift N g u 0 by
    simp [columnShift]]
  refine le_antisymm (by simpa only [h0, zero_add] using columnPotential_le N g u 0)
    (le_columnPotential u fun r ↦ ?_)
  by_cases hr : r = 0
  · rw [hr, h0, zero_add]
  exact (le_add_of_nonneg_right (sub_nonneg.mpr hu)).trans (windingCost_margin hw u hu r hr)

private theorem mem_minMaxBounds_column_fiber
    (hw : ∀ r : ℤ, σ * |(r : ℝ)| ≤ windingCost M N g r) (u : ZMod M → ℤ)
    (hu : g ^ 2 * |∑ i, (u i : ℝ)| ≤ σ) (k : ℕ) {a : ℝ}
    (ha : a < (H).groundEnergy Set.univ + (σ - g ^ 2 * |∑ i, (u i : ℝ)|)) :
    a + columnShift N g u 0 ∈ minMaxBounds K {l | ∀ v, (T).divergence l v = columnCharge N u v} k ↔
      a ∈ minMaxBounds K (windingSector M N 0) k := by
  refine Iff.trans ?_ (mem_minMaxBounds_columns_iff u 0 k a)
  unfold columnSector
  rw [sub_zero]
  apply mem_minMaxBounds_fiber_iff horizontal horizontal_plaquette
  intro c hc _
  let r := (N : ℤ) * u 0 - c
  have hh := windingCost_margin hw u hu r (sub_ne_zero.mpr (Ne.symm hc))
  have he : a + columnShift N g u 0 < (H).groundEnergy (columnSector N u r) := by
    rw [groundEnergy_columns]
    simp only [windingCost] at hh
    linarith only [ha, hh]
  simpa only [columnSector, r, sub_sub_cancel] using he

/-- Suppose that the cost of the horizontal flux `-r` is at least `σ |r|` for all `r`, and that
`g² |∑_x u(x)| ≤ σ`. Let `a < E₀ + σ - g² |∑_x u(x)|`, `E₀` the ground-state energy, and
`V = columnPotential N g u`. Then `a + V` bounds the form of `H` on some `(k + 1)`-dimensional space
of states with the column charges if and only if `a` does without charges. -/
theorem mem_minMaxBounds_column_low_iff (hg : g ≠ 0)
    (hw : ∀ r : ℤ, σ * |(r : ℝ)| ≤ windingCost M N g r) (u : ZMod M → ℤ)
    (hu : g ^ 2 * |∑ i, (u i : ℝ)| ≤ σ) (k : ℕ) {a : ℝ}
    (ha : a < (H).groundEnergy Set.univ + (σ - g ^ 2 * |∑ i, (u i : ℝ)|)) :
    a + columnPotential N g u ∈
      minMaxBounds K {l | ∀ v, (T).divergence l v = columnCharge N u v} k ↔
      a ∈ minMaxBounds K {l | ∀ v, (T).divergence l v = 0} k := by
  have h0 : 0 ≤ σ := (by positivity : 0 ≤ g ^ 2 * |∑ i, (u i : ℝ)|).trans hu
  have ha' : a < (H).groundEnergy Set.univ + σ :=
    ha.trans_le (add_le_add_right (sub_le_self _ (by positivity)) _)
  have hn := mem_minMaxBounds_column_fiber hw 0 (by simpa using h0) k
    (a := a) (by simpa using ha')
  have hc := mem_minMaxBounds_column_fiber hw u hu k ha
  rw [columnPotential_of_windingCost hg hw u hu]
  simp only [columnShift, Int.cast_zero, zero_mul, sub_zero, columnCharge, Pi.zero_apply,
    sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, mul_zero,
    zero_div, add_zero] at hn hc
  exact hc.trans hn.symm

/-- For every `g ≠ 0` the cost of the horizontal flux `-r` around the `M × N` torus is at least
`g² M |r| / (2 N)`. -/
theorem windingCost_abs (M N : ℕ) [NeZero M] [NeZero N] (hg : g ≠ 0) (r : ℤ) :
    g ^ 2 * M / (2 * N) * |(r : ℝ)| ≤ windingCost M N g r := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (windingCost_lower M N hg r)
  have h : |r| ≤ r ^ 2 := by
    rw [← sq_abs]
    exact Int.le_self_sq _
  exact_mod_cast h

/-- The sector with the column charges of `u` is infinite dimensional: for every `k` some
`(k + 1)`-dimensional space of finitely supported states has a bounded form. -/
theorem minMaxBounds_column_nonempty (u : ZMod M → ℤ) (k : ℕ) :
    (minMaxBounds K {l | ∀ v, (T).divergence l v = columnCharge N u v} k).Nonempty := by
  choose x hx using columnSector_nonempty N u
  have hf : Function.Injective x := by
    intro r s he
    have hr : horizontal (x r) = (N : ℤ) * u 0 - r := (hx r).2
    have hs : horizontal (x s) = (N : ℤ) * u 0 - s := (hx s).2
    rw [he] at hr
    omega
  obtain ⟨s, hs, hk⟩ := (Set.infinite_range_of_injective hf).exists_subset_card_eq (k + 1)
  apply minMaxBounds_nonempty _ _ hk.ge
  intro l hl
  obtain ⟨r, rfl⟩ := hs hl
  exact (hx r).1

/-- Suppose that the cost of the horizontal flux `-r` is at least `σ |r|` for all `r`, and that
`g² |∑_x u(x)| ≤ σ`. Let `a = E₀ + σ - g² |∑_x u(x)|`. For every `k`, the `k`-th min–max value with
the column charges minus the static energy `columnPotential N g u`, and the one without charges,
have the same minimum with `a`. -/
theorem minMaxValue_column_low (hg : g ≠ 0)
    (hw : ∀ r : ℤ, σ * |(r : ℝ)| ≤ windingCost M N g r) (u : ZMod M → ℤ)
    (hu : g ^ 2 * |∑ i, (u i : ℝ)| ≤ σ) (k : ℕ) :
    let a := (H).groundEnergy Set.univ + (σ - g ^ 2 * |∑ i, (u i : ℝ)|)
    min a (minMaxValue K {l | ∀ v, (T).divergence l v = columnCharge N u v} k -
      columnPotential N g u) = min a (minMaxValue K {l | ∀ v, (T).divergence l v = 0} k) := by
  intro a
  have hn := minMaxBounds_column_nonempty (N := N) (g := g) (0 : ZMod M → ℤ) k
  simp only [columnCharge, Pi.zero_apply, sub_self] at hn
  have hb (s : Set (TorusLink M N → ℤ)) : BddBelow (minMaxBounds K s k) :=
    ⟨_, fun _ he ↦ StrongCoupling.neg_le_of_mem_minMaxBounds_hamiltonianKS T P he⟩
  apply le_antisymm
  · refine le_min (min_le_left _ _) (le_csInf hn fun b h ↦ ?_)
    by_cases hba : b < a
    · have h' := (mem_minMaxBounds_column_low_iff hg hw u hu k hba).mpr h
      exact (min_le_right _ _).trans (sub_le_iff_le_add.mpr (csInf_le (hb _) h'))
    exact (min_le_left _ _).trans (le_of_not_gt hba)
  · refine le_min (min_le_left _ _) (le_sub_iff_add_le.mpr
      (le_csInf (minMaxBounds_column_nonempty u k) fun b h ↦ ?_))
    rw [← le_sub_iff_add_le]
    by_cases hba : b - columnPotential N g u < a
    · have h' := (mem_minMaxBounds_column_low_iff hg hw u hu k hba).mp
        (by rwa [sub_add_cancel])
      exact (min_le_right _ _).trans (csInf_le (hb _) h')
    exact (min_le_left _ _).trans (le_of_not_gt hba)

end LGT.CompactQED
