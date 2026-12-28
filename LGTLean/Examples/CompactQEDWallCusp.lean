/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Examples.CompactQEDPairing
import LGTLean.Examples.CompactQEDWallPotential
import LGTLean.Gauge.Lattices.RectangularTorusWalls

/-!
# The wall potential at half separation

With an odd number of rows there is no horizontal winding equal to
half the number of rows. This has two consequences. The interpolated
wall potential has a cusp at the midpoint. For an even number of columns
the midpoint corresponds to actual charges, and every energy level
of their Hamiltonian occurs in pairs. A pair of opposite charged
columns and an alternating charge on the whole lattice have the same
spectrum. These are finite-volume statements for the untruncated
Hamiltonian of arXiv:1503.02312v2, line 726.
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

private theorem minMaxBounds_neg (r : ℤ) (k : ℕ) :
    minMaxBounds K (windingSector M N r) k ⊆ minMaxBounds K (windingSector M N (-r)) k := by
  let e := Equiv.subLeft (0 : TorusLink M N → ℤ)
  have he : Set.MapsTo e (windingSector M N r) (windingSector M N (-r)) := by
    intro l hl
    have hh : horizontal l = -r := hl.2
    change 0 - l ∈ windingSector M N (-r)
    exact ⟨fun v ↦ by rw [Lattice.divergence_sub, Lattice.divergence_zero, hl.1 v, sub_self],
      by change horizontal (0 - l) = _; rw [map_sub, map_zero, hh, zero_sub]⟩
  intro a ha
  rw [← add_zero a]
  apply add_mem_minMaxBounds_of_reindex e he _ ha
  intro x hx l
  have hx' : ∀ i ∉ StrongCoupling.fluxSector T (0 : ZMod M × ZMod N → ℤ), x i = 0 :=
    fun i hi ↦ hx i fun h ↦ hi (funext h.1)
  have h := hamiltonianKS_reflect (pl := P) (g := g) (φ := 0) (w := 0)
    (fun _ ↦ by simp) (fun v ↦ by simp [Lattice.divergence_zero]) x hx' (0 - l)
  simpa [e] using h

/-- Reversing all fluxes reverses the winding and preserves its energy. -/
theorem windingCost_neg (M N : ℕ) [NeZero M] [NeZero N] (g : ℝ) (r : ℤ) :
    windingCost M N g (-r) = windingCost M N g r := by
  let Λ := rectangularTorus M N
  let pl := torusPlaquettes M N
  have h0 (l) : 0 ≤ (hopData Λ pl g).diag l := by simp only [hopData]; positivity
  have he : minMaxBounds (hamiltonianKS Λ pl g) (windingSector M N (-r)) 0 =
      minMaxBounds (hamiltonianKS Λ pl g) (windingSector M N r) 0 :=
    Set.Subset.antisymm (by
      simpa only [neg_neg] using minMaxBounds_neg (M := M) (N := N) (g := g) (-r) 0)
      (minMaxBounds_neg r 0)
  dsimp only [windingCost]
  rw [← minMaxValue_zero_eq_groundEnergy
    (hamiltonianKS_apply Λ pl g) h0 (windingSector_nonempty M N (-r)),
    ← minMaxValue_zero_eq_groundEnergy (hamiltonianKS_apply Λ pl g) h0
      (windingSector_nonempty M N r), minMaxValue, minMaxValue, he]

variable (M N g) in
theorem wallLine_reflect (s : ℝ) (r : ℤ) :
    wallLine M N g s (N - r) = wallLine M N g (M - s) r := by
  rw [wallLine, wallLine, sub_eq_neg_add, windingCost_add_period, windingCost_neg]
  push_cast
  ring

variable (M N g) in
/-- The two ways round the torus are equivalent. -/
theorem wallPotential_reflect (s : ℝ) :
    wallPotential M N g (M - s) = wallPotential M N g s := by
  have h (x : ℝ) : wallPotential M N g x ≤ wallPotential M N g (M - x) := by
    obtain ⟨r, hr, hr', he⟩ := exists_wallLine M N g (M - x)
    rw [he, ← wallLine_reflect]
    exact wallPotential_le M N g x (by omega) (by omega)
  exact le_antisymm (by simpa only [sub_sub_cancel] using h (M - s)) (h s)

/-- At odd circumference the midpoint is a strict cusp. The slope
on its left is at least `g²/2`, even between physical separations. -/
theorem wallPotential_cusp (hN : Odd N) (s : ℝ) :
    wallPotential M N g s + g ^ 2 / 2 * |s - M / 2| ≤ wallPotential M N g (M / 2) := by
  obtain ⟨r, hr, hr', he⟩ := exists_wallLine M N g (M / 2)
  have h1 := wallPotential_le M N g s hr hr'
  have h2 := wallPotential_le M N g s (r := N - r) (by omega) (by omega)
  rw [wallLine_reflect] at h2
  rw [he]
  simp only [wallLine] at h1 h2 ⊢
  have ho : (1 : ℝ) ≤ |(N : ℝ) - 2 * r| := by
    obtain ⟨k, hk⟩ := hN
    have hh : (1 : ℤ) ≤ |(N : ℤ) - 2 * r| := by
      rw [le_abs]
      omega
    exact_mod_cast hh
  have hn := mul_le_mul_of_nonneg_right ho (abs_nonneg (s - M / 2))
  rw [one_mul, ← abs_mul] at hn
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hn
    (show 0 ≤ g ^ 2 / 2 by positivity)) _) ?_
  rcases le_total 0 (((N : ℝ) - 2 * r) * (s - M / 2)) with h | h
  · rw [abs_of_nonneg h]
    linarith only [h2]
  rw [abs_of_nonpos h]
  linarith only [h1]

/-- At mean column flux one half and odd circumference, all the
eigenvalues of the self-adjoint charge-sector Hamiltonian occur in
pairs. The column field need not be binary. -/
theorem hasPairedSpectrum_columns (hg : g ≠ 0) (hN : Odd N)
    (u : ZMod M → ℤ) (hu : 2 * ∑ i, u i = (M : ℤ)) :
    HasPairedSpectrum T P g (columnCharge N u) := by
  let b := fun i ↦ 2 * u i - 1
  have hb : ∑ i, b i = 0 := by
    simp [b, sum_sub_distrib, ← mul_sum, hu, ZMod.card]
  obtain ⟨φ, hφ⟩ := columns_gradient (N := N) b hb
  refine hasPairedSpectrum_of_odd (w := columns N b) (φ := φ) horizontal hg
    (congrFun hφ) ?_ horizontal_plaquette ?_
  · intro v
    rw [divergence_columns]
    simp only [columnCharge, b]
    ring
  intro a
  rw [horizontal_columns]
  have ho : Odd ((N : ℤ) * b 0) := by
    apply Int.odd_mul.mpr
    exact ⟨by exact_mod_cast hN, u 0 - 1, by unfold b; ring⟩
  exact fun ha ↦ Int.not_even_iff_odd.mpr ho ⟨a, ha⟩

/-- The charge on two opposite columns and alternating charges on
every site give the very same variational bounds at every index. -/
theorem minMaxBounds_opposite_eq_alternating {k : ℕ} (hk : M = 2 * k) (j : ℕ) :
    minMaxBounds K {l | ∀ v, (T).divergence l v =
      (if v.1 = 0 then 1 else 0) - (if v.1 = k then 1 else 0)} j =
    minMaxBounds K {l | ∀ v, (T).divergence l v = 2 * stripe ⟨k, hk⟩ v - 1} j := by
  have hm := NeZero.pos M
  have he := (sum_strip (show k ≤ M by omega)).trans (sum_evenColumns hk).symm
  have hs (u : ZMod M → ℤ) (hu : ∀ i, u i = 0 ∨ u i = 1) :
      ∑ i, (u i : ℝ) ^ 2 = ((∑ i, u i : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rcases hu i with h | h <;> simp [h]
  have h := minMaxBounds_columns_eq N g he (by
    rw [hs _ (strip_binary k), hs _ (evenColumns_binary _), he]) j
  simpa only [columnCharge_strip (show k < M by omega), columnCharge_evenColumns] using h

end LGT.CompactQED
