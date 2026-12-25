/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.GaugeInvariantEnergy
import LGTLean.Models.Orbifold.HamiltonianLattice

/-!
# The orbifold Hamiltonian on gauge-invariant functions

The magnetic and mass terms of the orbifold Hamiltonian of arXiv:2506.00755v4 are invariant under
the gauge transformations of a spatial lattice whose shifts commute. Hence the infinite-mass limit
of the ground energy (`LGT.Orbifold.tendsto_orbifold_groundEnergy`) also holds when the
functions on both sides obey the Gauss law (`LGT.Orbifold.tendsto_orbifold_gaugeGroundEnergy`).
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Orbifold

variable {n Λ D : Type*} [Fintype n] [DecidableEq n] [Fintype Λ] [DecidableEq Λ] [Fintype D]
  [LinearOrder D] (e : D → Equiv.Perm Λ) (P : Couplings)

/-- The spatial lattice as an oriented graph: the link `(x, j)` runs from `x` to `e j x`. -/
def shiftLattice : Lattice Λ (Λ × D) where
  src l := l.1
  dst l := e l.2 l.1

/-- **The magnetic terms are gauge invariant**, for shifts that commute. -/
theorem magneticPotential_gaugeLinks (he : ∀ j k x, e k (e j x) = e j (e k x))
    (k : Λ → specialUnitaryGroup n ℂ) (Z : Λ × D → Matrix n n ℂ) :
    magneticPotential e P (gaugeLinks (shiftLattice e) k Z) = magneticPotential e P Z := by
  have hZ : ∀ x j, gaugeLinks (shiftLattice e) k Z (x, j) =
      (k x : Matrix n n ℂ) * Z (x, j) * (k (e j x) : Matrix n n ℂ)ᴴ := fun _ _ ↦ rfl
  have hT : ∀ (a b : specialUnitaryGroup n ℂ) (A : Matrix n n ℂ),
      ‖(a : Matrix n n ℂ) * A * (b : Matrix n n ℂ)ᴴ‖ = ‖A‖ := fun a b A ↦
    (twoSided a b).norm_map A
  have hc : ∀ (a : specialUnitaryGroup n ℂ) (A : Matrix n n ℂ),
      (a : Matrix n n ℂ)ᴴ * ((a : Matrix n n ℂ) * A) = A := fun a A ↦ by
    rw [← Matrix.mul_assoc, unitary_left, Matrix.one_mul]
  have h1 : ∀ x, ∑ j, (gaugeLinks (shiftLattice e) k Z (x, j) *
        (gaugeLinks (shiftLattice e) k Z (x, j))ᴴ -
      (gaugeLinks (shiftLattice e) k Z ((e j).symm x, j))ᴴ *
        gaugeLinks (shiftLattice e) k Z ((e j).symm x, j)) =
      (k x : Matrix n n ℂ) * (∑ j, (Z (x, j) * (Z (x, j))ᴴ -
        (Z ((e j).symm x, j))ᴴ * Z ((e j).symm x, j))) * (k x : Matrix n n ℂ)ᴴ := by
    intro x
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hZ, Equiv.apply_symm_apply, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hc]
  have h2 : ∀ x i j, gaugeLinks (shiftLattice e) k Z (x, i) *
        gaugeLinks (shiftLattice e) k Z (e i x, j) -
      gaugeLinks (shiftLattice e) k Z (x, j) * gaugeLinks (shiftLattice e) k Z (e j x, i) =
      (k x : Matrix n n ℂ) * (Z (x, i) * Z (e i x, j) - Z (x, j) * Z (e j x, i)) *
        (k (e j (e i x)) : Matrix n n ℂ)ᴴ := by
    intro x i j
    simp only [hZ, he j i x, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hc]
  unfold magneticPotential
  simp only [h1, h2, hT]

variable [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν]

/-- **The infinite-mass limit of the ground energy of the orbifold Hamiltonian with the Gauss law**
(arXiv:2506.00755v4, Section 3), in units of `1 / (2 c)`. On a finite spatial lattice with commuting
shifts, for every `N ≥ 1` and every fixed ratio `m²_U(1) / m² = κ / 4 > 0`, the ground energy on
gauge-invariant functions with the magnetic terms minus the one of the scalars without them
converges, as `m² → ∞`, to the ground energy of the Kogut–Susskind Hamiltonian of `SU(N)` on
functions that obey the Gauss law. -/
theorem tendsto_orbifold_gaugeGroundEnergy [Nonempty n] [ν.IsHaarMeasure]
    (he : ∀ j k x, e k (e j x) = e j (e k x))
    (μ : Measure (Λ × D → Matrix n n ℂ)) [μ.IsAddHaarMeasure] {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun m2 : ℝ ↦
      gaugeGroundEnergy (shiftLattice e) μ (fun Y ↦ 2 * P.scale D *
        (massHamiltonian P m2 (κ / 4 * m2) (√(P.scale D) • Y) +
          magneticPotential e P (√(P.scale D) • Y))) -
      gaugeGroundEnergy (shiftLattice e) μ (fun Y ↦ 2 * P.scale D *
        massHamiltonian P m2 (κ / 4 * m2) (√(P.scale D) • Y))) atTop
      (𝓝 (gaugeKogutSusskindEnergy (shiftLattice e) ν fun Y ↦
        2 * P.scale D * magneticPotential e P (√(P.scale D) • Y))) := by
  have hc : 0 < P.scale D := P.scale_pos
  set c := P.scale D with hcdef
  have hS0 : ∀ Y : Λ × D → Matrix n n ℂ, 0 ≤ 2 * c * magneticPotential e P (√c • Y) := fun Y ↦
    mul_nonneg (by positivity) (magneticPotential_nonneg e P _)
  have hSc : Continuous fun Y : Λ × D → Matrix n n ℂ ↦ 2 * c * magneticPotential e P (√c • Y) :=
    continuous_const.mul ((continuous_magneticPotential e P).comp (continuous_const_smul _))
  have hinv : ∀ (k : Λ → specialUnitaryGroup n ℂ) (Y : Λ × D → Matrix n n ℂ),
      2 * c * magneticPotential e P (√c • gaugeLinks (shiftLattice e) k Y) =
        2 * c * magneticPotential e P (√c • Y) := fun k Y ↦ by
    rw [← map_smul, magneticPotential_gaugeLinks e P he]
  have h := tendsto_gaugeGroundEnergy_sub (shiftLattice e) ν (μ := μ) hκ hS0 hSc hinv
  have ht : Tendsto (fun m2 : ℝ ↦ √(m2 * (c ^ 2 / 2))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_mul_const (by positivity))
  refine (h.comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with m2 hm
  have hsq : √(m2 * (c ^ 2 / 2)) ^ 2 = m2 * (c ^ 2 / 2) := Real.sq_sqrt (by positivity)
  have e1 : ∀ Y : Λ × D → Matrix n n ℂ, 2 * c * massHamiltonian P m2 (κ / 4 * m2) (√c • Y) =
      √(m2 * (c ^ 2 / 2)) ^ 2 * massPotential κ Y := fun Y ↦ by
    rw [hsq, hcdef, massHamiltonian_smul]; ring
  simp only [Function.comp, mul_add, e1]

end LGT.Orbifold
