/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Examples.CompactQEDConservedLabel
import LGTLean.Examples.CompactQEDIntegralGradient
import LGTLean.Examples.TorusTopologicalDegeneracy
import LGTLean.Gauge.Lattices.RectangularTorusColumns

/-!
# Static charges on columns and the neutral winding energies

Consider the Hamiltonian of arXiv:1503.02312v2, line 726, with no
electric cutoff, on an `M` by `N` torus. Assign the integer charge
`u(x) - u(x-1)` at each site of column `x`. On a neutral flux of
horizontal winding `-r` add the field `u(x)` on all horizontal links
of column `x`. This changes every level by

  `g² (N ∑ u(x)² / 2 - r ∑ u(x))`.

In particular the static potential is the infimum of the neutral
winding costs plus these constants. Only the horizontal winding
is fixed. The vertical winding is free throughout.
-/

open Finset

noncomputable section

namespace LGT.CompactQED

open FluxTail Compression ZNLimit AbelianDuality RectangularTorus

variable {M N : ℕ} [NeZero M] [NeZero N] {g : ℝ}

/-- The neutral sector with horizontal flux `-r`. The sign convention
makes positive `r` oppose positive flux on the charged strip. -/
def windingSector (M N : ℕ) [NeZero M] [NeZero N] (r : ℤ) : Set (TorusLink M N → ℤ) :=
  {l | ∀ v, (rectangularTorus M N).divergence l v = 0} ∩ {l | horizontal l = -r}

/-- The sector reached by adding the field `u` to `windingSector M N r`. -/
def columnSector (N : ℕ) [NeZero N] (u : ZMod M → ℤ) (r : ℤ) : Set (TorusLink M N → ℤ) :=
  {l | ∀ v, (rectangularTorus M N).divergence l v = columnCharge N u v} ∩
    {l | horizontal l = (N : ℤ) * u 0 - r}

/-- The energy of a winding, relative to the unrestricted ground level. -/
def windingCost (M N : ℕ) [NeZero M] [NeZero N] (g : ℝ) (r : ℤ) : ℝ :=
  let H := hopData (rectangularTorus M N) (torusPlaquettes M N) g
  H.groundEnergy (windingSector M N r) - H.groundEnergy Set.univ

/-- The static potential for the prescribed charges on the columns. -/
def columnPotential (N : ℕ) [NeZero N] (g : ℝ) (u : ZMod M → ℤ) : ℝ :=
  staticPotential (rectangularTorus M N) (torusPlaquettes M N) g (columnCharge N u)

/-- The change of electric energy at fixed initial winding `-r`. -/
def columnShift (N : ℕ) (g : ℝ) (u : ZMod M → ℤ) (r : ℤ) : ℝ :=
  g ^ 2 * ((N : ℝ) * (∑ x, (u x : ℝ) ^ 2) / 2 - r * (∑ x, (u x : ℝ)))

theorem windingSector_nonempty (M N : ℕ) [NeZero M] [NeZero N] (r : ℤ) :
    (windingSector M N r).Nonempty := by
  obtain ⟨l, hl, hr⟩ := exists_horizontal M N (-r)
  exact ⟨l, fun v ↦ congrFun hl v, hr⟩

theorem mem_columns_iff (u : ZMod M → ℤ) (r : ℤ) (l : TorusLink M N → ℤ) :
    l + columns N u ∈ columnSector N u r ↔ l ∈ windingSector M N r := by
  simp only [columnSector, windingSector, Set.mem_inter_iff, Set.mem_ofPred, Lattice.divergence_add,
    divergence_columns, add_eq_right, map_add, horizontal_columns]
  exact and_congr_right fun _ ↦ by omega

theorem columnSector_nonempty (N : ℕ) [NeZero N] (u : ZMod M → ℤ) (r : ℤ) :
    (columnSector N u r).Nonempty := by
  obtain ⟨l, hl⟩ := windingSector_nonempty M N r
  exact ⟨_, (mem_columns_iff u r l).mpr hl⟩

theorem diag_add_columns (u : ZMod M → ℤ) (r : ℤ) (l : TorusLink M N → ℤ)
    (hl : l ∈ windingSector M N r) :
    let H := hopData (rectangularTorus M N) (torusPlaquettes M N) g
    H.diag (l + columns N u) = H.diag l + columnShift N g u r := by
  have hd : (rectangularTorus M N).divergence l = 0 := funext hl.1
  have hw : horizontal l = -r := hl.2
  simp only [hopData, sum_sq_add_columns hd, hw, Int.cast_neg, columnShift]
  ring

/-- Every min–max bound in a winding sector is transported to the
charged sector at the cost of the same scalar. -/
theorem mem_minMaxBounds_columns_iff (u : ZMod M → ℤ) (r : ℤ) (k : ℕ) (a : ℝ) :
    let T := hamiltonianKS (rectangularTorus M N) (torusPlaquettes M N) g
    a + columnShift N g u r ∈ minMaxBounds T (columnSector N u r) k ↔
      a ∈ minMaxBounds T (windingSector M N r) k :=
  mem_minMaxBounds_translate_iff (mem_columns_iff u r) (diag_add_columns u r) a

/-- The energy of a charged winding sector in terms of a neutral one. -/
theorem groundEnergy_columns (N : ℕ) [NeZero N] (g : ℝ) (u : ZMod M → ℤ) (r : ℤ) :
    let H := hopData (rectangularTorus M N) (torusPlaquettes M N) g
    H.groundEnergy (columnSector N u r) =
      H.groundEnergy (windingSector M N r) + columnShift N g u r :=
  groundEnergy_translate (mem_columns_iff u r) (diag_add_columns u r)
    (windingSector_nonempty M N r)

/-- Resolving the winding can only increase the charged ground energy. -/
theorem columnPotential_le (N : ℕ) [NeZero N] (g : ℝ) (u : ZMod M → ℤ) (r : ℤ) :
    columnPotential N g u ≤ windingCost M N g r + columnShift N g u r := by
  let H := hopData (rectangularTorus M N) (torusPlaquettes M N) g
  have h0 (l) : 0 ≤ H.diag l := by simp only [H, hopData]; positivity
  have hh : H.groundEnergy {l | ∀ v, (rectangularTorus M N).divergence l v = columnCharge N u v} ≤
      H.groundEnergy (columnSector N u r) :=
    groundEnergy_anti h0 _ (columnSector_nonempty N u r) Set.inter_subset_left
  rw [groundEnergy_columns] at hh
  unfold columnPotential staticPotential windingCost
  dsimp only [H] at hh
  linarith only [hh]

/-- Conversely a lower bound for all the neutral winding costs with
the linear term added bounds the static potential. -/
theorem le_columnPotential (u : ZMod M → ℤ) {a : ℝ}
    (h : ∀ r, a ≤ windingCost M N g r + columnShift N g u r) :
    a ≤ columnPotential N g u := by
  let T := rectangularTorus M N
  let P := torusPlaquettes M N
  let H := hopData T P g
  rw [columnPotential, staticPotential, le_sub_iff_add_le]
  apply le_groundEnergy_of_fibers horizontal horizontal_plaquette
    ⟨columns N u, fun v ↦ congrFun (divergence_columns u) v⟩
  intro c _
  let r := (N : ℤ) * u 0 - c
  have he : a + H.groundEnergy Set.univ ≤ H.groundEnergy (columnSector N u r) := by
    rw [groundEnergy_columns]
    have hh := h r
    simp only [windingCost] at hh
    dsimp only [H, T, P]
    linarith only [hh]
  simpa only [columnSector, r, sub_sub_cancel] using he

/-- Exact duality between the static potential and the energy as a
function of one winding, without a gap or a small-coupling assumption. -/
theorem columnPotential_isGLB (N : ℕ) [NeZero N] (g : ℝ) (u : ZMod M → ℤ) :
    IsGLB (Set.range fun r : ℤ ↦ windingCost M N g r + columnShift N g u r)
      (columnPotential N g u) :=
  ⟨by rintro _ ⟨r, rfl⟩; exact columnPotential_le N g u r,
    fun _ h ↦ le_columnPotential u fun r ↦ h ⟨r, rfl⟩⟩

/-- Reordering the column values preserves all Rayleigh bounds.
More generally only the first two moments of the column field enter. -/
theorem minMaxBounds_columns_eq (N : ℕ) [NeZero N] (g : ℝ) {u v : ZMod M → ℤ}
    (huv : ∑ i, u i = ∑ i, v i) (hs : ∑ i, (u i : ℝ) ^ 2 = ∑ i, (v i : ℝ) ^ 2)
    (k : ℕ) :
    let T := rectangularTorus M N
    let H := hamiltonianKS T (torusPlaquettes M N) g
    minMaxBounds H {l | ∀ w, T.divergence l w = columnCharge N u w} k =
      minMaxBounds H {l | ∀ w, T.divergence l w = columnCharge N v w} k := by
  intro T H
  obtain ⟨φ, hφ⟩ := columns_gradient (N := N) (u - v) (by simp [sum_sub_distrib, huv])
  have he : columns N v + T.intGradient φ = columns N u := by
    rw [← hφ]
    ext e
    cases h : e.2 <;> simp [columns, h]
  have hh (f : ZMod M → ℤ) :
      (hopData T (torusPlaquettes M N) g).diag (columns N f) =
        g ^ 2 / 2 * (N * ∑ i, (f i : ℝ) ^ 2) := by
    simp only [hopData]
    congr 1
    simpa [columns] using sum_sq_columns (N := N) (fun i ↦ (f i : ℝ))
  ext a
  have h := mem_minMaxBounds_add_gradient_iff (Λ := T) (pl := torusPlaquettes M N)
    (g := g) (k := k) (b := columns N v) (w := T.intGradient φ) (φ := φ) (fun _ ↦ rfl) a
  rwa [he, hh, hh, hs, sub_self, add_zero, divergence_columns, divergence_columns] at h

/-- The same moment conditions give equal static potentials. -/
theorem columnPotential_eq (N : ℕ) [NeZero N] (g : ℝ) {u v : ZMod M → ℤ}
    (huv : ∑ i, u i = ∑ i, v i) (hs : ∑ i, (u i : ℝ) ^ 2 = ∑ i, (v i : ℝ) ^ 2) :
    columnPotential N g u = columnPotential N g v := by
  have he : ∑ i, (u i : ℝ) = ∑ i, (v i : ℝ) := by exact_mod_cast huv
  have hh := columnPotential_isGLB N g u
  simp only [columnShift, he, hs] at hh
  exact hh.unique (columnPotential_isGLB N g v)

end LGT.CompactQED
