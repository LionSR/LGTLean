/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LargeGroupDimensions
import LGTLean.Models.PureGauge.CompactTwoField

/-!
# The lowest energy for a compact gauge group in every space dimension

Let `G` be a compact group with a countable base, for instance `SU(N)`, and `B` a measurable
neighbourhood of `1` that is invariant under conjugation, `μ(B)` its normalized Haar measure. On the
torus `(ℤ/L)^d`, `d, L ≥ 2`, take the energy in two fields of
`LGTLean/Models/PureGauge/CompactTwoField.lean`, with the conditions `U_p ∈ B` and `U_e ∈ B` in
place of `U_p = 1` and `U_e = 1`.

* `LGT.CompactGroup.lowestEnergy_dimensions`: **the infimum of the energy is between
  `(1 - √μ(B)) m L^d` and `m L^d`**,
  `m = min (d a + d h) (min (d (d - 1) b / 2 + d h) (d a + J))`.
* `LGT.CompactGroup.lowestEnergy_pure_dimensions`: the same for the pure theory on the
  gauge-invariant functions, `m = min (d a) (d (d - 1) b / 2)`.

So for a fixed continuous group and a small `B` the energy per vertex is near a function with
corners, uniformly in `L`. The error depends on `μ(B)` only, not on `G` or `L`.

**Scope.** This is not a phase transition: for a fixed `B` the bounds allow a continuous change in a
window of the relative width `√μ(B)`. The electric term is a projection, not the Casimir operator.
-/

open MeasureTheory

noncomputable section

namespace LGT.CompactGroup

open GroupElement (cards_hypercubic nonempty_plane hasUniformLinks_hypercubic)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {B : Set G} {L d : ℕ} [NeZero L]

omit [NeZero L] in
/-- A plaquette of `(ℤ/L)^d` follows four links, none of them twice. -/
theorem card_links_eq_length [Fact (1 < L)] (p : (Fin d → ZMod L) × Plane d) :
    (hypercubicSquares L d p).2.links.card = (hypercubicSquares L d p).2.length := by
  rw [card_links_hypercubicSquares]
  simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length]

/-- **The lowest energy in two fields in every dimension.** See the module docstring. -/
theorem lowestEnergy_dimensions (hB : MeasurableSet B) (hB1 : B ∈ nhds 1)
    (hconj : ∀ k, ∀ g ∈ B, k * g * k⁻¹ ∈ B) (hd : 2 ≤ d) (hL : 2 ≤ L) {a b J h : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) :
    let m := min (d * a + d * h) (min (d * (d - 1) / 2 * b + d * h) (d * a + J))
    let E₀ := lowestEnergy μ (hypercubicTorus L d) (hypercubicSquares L d) B ⊤ a b J h
    (1 - √(μ.real B)) * m * L ^ d ≤ E₀ ∧ E₀ ≤ m * L ^ d := by
  have : Fact (1 < L) := ⟨hL⟩
  have := nonempty_plane hd
  intro m E₀
  obtain ⟨h0, h1, h2⟩ := cards_hypercubic (L := L) hd
  have h4 := lowestEnergy_mem (μ := μ) (plaq := hypercubicSquares L d) hB hB1 hconj four_pos
    card_links_eq_length card_links_hypercubicSquares
    (fun e ↦ by convert card_filter_mem_links_hypercubicSquares e)
    (hasUniformLinks_hypercubic hL hd) ha hb hJ hh
  have h3 : min (a * (Fintype.card ((Fin d → ZMod L) × Fin d) : ℝ) +
      h * Fintype.card ((Fin d → ZMod L) × Fin d))
        (min (b * Fintype.card ((Fin d → ZMod L) × Plane d) +
          h * Fintype.card ((Fin d → ZMod L) × Fin d))
            (a * Fintype.card ((Fin d → ZMod L) × Fin d) + J * Fintype.card (Fin d → ZMod L))) =
      m * L ^ d := by
    rw [h0, h1, h2, min_mul_of_nonneg _ _ (by positivity), min_mul_of_nonneg _ _ (by positivity)]
    congr 1
    · ring
    · congr 1 <;> ring
  simp only at h4
  rw [h3, ← mul_assoc] at h4
  exact h4

/-- **The lowest energy of the pure gauge theory in every dimension**, over the gauge-invariant
functions. -/
theorem lowestEnergy_pure_dimensions (hB : MeasurableSet B) (hB1 : B ∈ nhds 1)
    (hconj : ∀ k, ∀ g ∈ B, k * g * k⁻¹ ∈ B) (hd : 2 ≤ d) (hL : 2 ≤ L) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    let m := min (d * a) (d * (d - 1) / 2 * b)
    let E₀ := lowestEnergy μ (hypercubicTorus L d) (hypercubicSquares L d) B
      (gaugeInvariantL2 μ (hypercubicTorus L d)) a b 0 0
    (1 - √(μ.real B)) * m * L ^ d ≤ E₀ ∧ E₀ ≤ m * L ^ d := by
  have : Fact (1 < L) := ⟨hL⟩
  have := nonempty_plane hd
  intro m E₀
  obtain ⟨-, h1, h2⟩ := cards_hypercubic (L := L) hd
  have h4 := lowestEnergy_pure_mem (μ := μ) (plaq := hypercubicSquares L d) hB hB1 hconj four_pos
    card_links_eq_length card_links_hypercubicSquares
    (fun e ↦ by convert card_filter_mem_links_hypercubicSquares e)
    (hasUniformLinks_hypercubic hL hd) ha hb
  have h3 : min (a * Fintype.card ((Fin d → ZMod L) × Fin d))
      (b * Fintype.card ((Fin d → ZMod L) × Plane d)) = m * L ^ d := by
    rw [h1, h2, min_mul_of_nonneg _ _ (by positivity)]
    congr 1 <;> ring
  rw [h3, ← mul_assoc] at h4
  exact h4

end LGT.CompactGroup

end
