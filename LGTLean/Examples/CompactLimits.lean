/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.KernelCorner

/-!
# The energy per vertex for a compact gauge group

Let `G` be a compact group with a countable base and the normalized Haar measure `μ`, for instance
`SU(N)` with a fixed `N`, and `B ⊆ G` an open set that contains `1` and is invariant under
conjugation and inversion. On `L²` of the links of the torus `(ℤ/L)^d`, `d ≥ 2`, let

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`

be the energy in two fields of `LGTLean/Models/PureGauge/CompactTwoField.lean`: `P_e` is the average
over `U_e`, `R_v` that over the gauge transformations at `v`, and `Q_p` and `P'_e` are the
projections on the functions that vanish unless the holonomy of `p`, or `U_e`, is in `B`. Let `e` be
the limit of the lowest energy per vertex (`LGT.CompactGroup.IsCompactDensity`).

* `LGT.CompactGroup.IsCompactDensity.bounds`: `(1 - √μ(B)) m ≤ e ≤ m`, `m` the least of three
  energies.
* `LGT.CompactGroup.exists_small_ball`: an infinite compact Hausdorff group has such sets `B` of
  arbitrarily small measure.
-/

open MeasureTheory Finset Function Filter
open scoped ENNReal Topology

noncomputable section

namespace LGT.CompactGroup

open Hypercubic GroupElement

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (B : Set G) {d : ℕ}

/-- **`x` is the lowest energy per vertex** in the limit of large tori. The limit exists
(`LGT.CompactGroup.exists_compactEnergyDensity`). -/
def IsCompactDensity (d : ℕ) (a b J h x : ℝ) : Prop :=
  ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], E₀ L =
    lowestEnergy μ (hypercubicTorus L d) (hypercubicSquares L d) B ⊤ a b J h) →
      Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ d) atTop (𝓝 x)

/-- The lowest energies for all sides. -/
def torusEnergy (d : ℕ) (a b J h : ℝ) (L : ℕ) : ℝ :=
  if hL : L = 0 then 0 else
    have : NeZero L := ⟨hL⟩
    lowestEnergy μ (hypercubicTorus L d) (hypercubicSquares L d) B ⊤ a b J h

omit [SecondCountableTopology G] in
theorem torusEnergy_eq (a b J h : ℝ) (L : ℕ) [NeZero L] : torusEnergy μ B d a b J h L =
    lowestEnergy μ (hypercubicTorus L d) (hypercubicSquares L d) B ⊤ a b J h := by
  rw [torusEnergy, dite_eq_right (NeZero.ne L)]

variable {μ B} {a b J h : ℝ}

omit [SecondCountableTopology G] in
theorem IsCompactDensity.tendsto {x : ℝ} (hx : IsCompactDensity μ B d a b J h x) :
    Tendsto (fun L : ℕ ↦ torusEnergy μ B d a b J h L / (L : ℝ) ^ d) atTop (𝓝 x) :=
  hx _ fun L _ ↦ torusEnergy_eq μ B a b J h L

/-- The sum of all couplings for each vertex. -/
def vertexWeight (d : ℕ) (a b J h : ℝ) : ℝ := d * a + squaresPerVertex d * b + J + d * h

theorem torusWeight_eq (hd : 2 ≤ d) (L : ℕ) [NeZero L] (a b J h : ℝ) :
    torusWeight L d a b J h = vertexWeight d a b J h * (L : ℝ) ^ d := by
  obtain ⟨c0, c1, c2⟩ := cards_hypercubic (L := L) hd
  rw [torusWeight, totalWeight, c0, c1, c2, vertexWeight, squaresPerVertex]
  ring

/-- The two-sided bound of the energy per vertex. -/
theorem IsCompactDensity.bounds {x : ℝ} (hx : IsCompactDensity μ B d a b J h x) (hB : IsBall B)
    (hd : 2 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) :
    (1 - √(μ.real B)) * leastOfThree d a b J h ≤ x ∧ x ≤ leastOfThree d a b J h := by
  have h1 : ∀ᶠ L : ℕ in atTop, (1 - √(μ.real B)) * leastOfThree d a b J h ≤
      torusEnergy μ B d a b J h L / (L : ℝ) ^ d ∧
        torusEnergy μ B d a b J h L / (L : ℝ) ^ d ≤ leastOfThree d a b J h := by
    filter_upwards [eventually_ge_atTop 2] with L hL
    have : NeZero L := ⟨by omega⟩
    have h2 : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (by omega)) d
    have h3 := lowestEnergy_dimensions (μ := μ) hB.isOpen.measurableSet
      (hB.isOpen.mem_nhds hB.one_mem) hB.conj hd hL ha hb hJ hh
    rw [torusEnergy_eq, le_div_iff₀ h2, div_le_iff₀ h2]
    exact h3
  exact ⟨ge_of_tendsto hx.tendsto (h1.mono fun _ h ↦ h.1),
    le_of_tendsto hx.tendsto (h1.mono fun _ h ↦ h.2)⟩

theorem tendsto_div_natDiv (L₀ : ℕ) (hL₀ : 0 < L₀) (d : ℕ) :
    Tendsto (fun M : ℕ ↦ ((M / L₀ : ℕ) : ℝ) ^ d / (M : ℝ) ^ d) atTop (𝓝 ((1 / (L₀ : ℝ)) ^ d)) := by
  have h0 : (0 : ℝ) < L₀ := Nat.cast_pos.2 hL₀
  have h1 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / (L₀ : ℝ))
    (by positivity)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (h1.pow d).congr fun M ↦ ?_
  simp only [comp_apply]
  rw [one_div, inv_mul_eq_div, Nat.floor_div_eq_div, div_pow]

/-- **Small balls around one** in an infinite compact group. -/
theorem exists_small_ball {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [T1Space G] [Infinite G] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {θ : ℝ} (hθ : 0 < θ) :
    ∃ B : Set G, IsBall B ∧ μ.real B ≤ θ := by
  obtain ⟨B, -, hB1, hconj, hμ⟩ := exists_small_neighbourhood (μ := μ) hθ
  have hc : ∀ k, ∀ g ∈ interior B, k * g * k⁻¹ ∈ interior B := fun k g hg ↦ by
    have h1 : IsOpen {x | k⁻¹ * x * k ∈ interior B} :=
      isOpen_interior.preimage ((continuous_const_mul _).mul_const _)
    refine interior_maximal (fun x hx ↦ ?_) h1 ?_
    · have h2 := hconj k _ (interior_subset hx)
      convert h2 using 1
      group
    · change k⁻¹ * (k * g * k⁻¹) * k ∈ interior B
      convert hg using 1
      group
  have h1 := mem_interior_iff_mem_nhds.2 hB1
  refine ⟨interior B ∩ (fun g ↦ g⁻¹) ⁻¹' interior B,
    ⟨isOpen_interior.inter (isOpen_interior.preimage continuous_inv), ⟨h1, by simpa using h1⟩,
      fun k g hg ↦ ⟨hc k g hg.1, ?_⟩, fun g hg ↦ ⟨hg.2, by simpa using hg.1⟩⟩,
    (measureReal_mono (Set.inter_subset_left.trans interior_subset)).trans hμ.le⟩
  have h2 := hc k _ hg.2
  change (k * g * k⁻¹)⁻¹ ∈ interior B
  convert h2 using 1
  group

end LGT.CompactGroup

end
