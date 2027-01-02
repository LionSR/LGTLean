/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Instances.Matrix

/-!
# Center subsets of lattice QCD configurations

arXiv:1508.03522 studies lattice QCD at strong coupling with staggered quarks at a chemical
potential `μ`. The weight of a configuration of `SU(3)` links is the determinant of the staggered
Dirac operator, which is not positive for `μ ≠ 0`. The configurations are gathered into subsets: all
temporal links are multiplied by independent elements of the center `ℤ_3`, and the weight of the
subset is the average of the `3^V` determinants.

* `Site Nt N`: the sites of the periodic lattice `Nt × N_1 × ⋯ × N_d`.
* `dirac`: the staggered Dirac operator, equation `eq:Dirac_op`, with antiperiodic boundary
  conditions in time. The source counts the coordinates from one; so do the signs here.
* `subsetWeight`: the weight of a subset, equation `eq:QCD_subsets_partition`.
* `CenterSubsetPositivity`: the conjecture of the source, that the weights are positive on all
  lattices with even extents. The source proves it for `Nt = 2`.

The library's Hamiltonian conventions do not enter; this is the Euclidean formulation of the source.
-/

open Matrix

namespace LGT.CenterSubsets

/-- The sites of the lattice `Nt × N_1 × ⋯ × N_d`: the time and the spatial coordinates. -/
abbrev Site (Nt : ℕ) {d : ℕ} (N : Fin d → ℕ) : Type := Fin Nt × ((i : Fin d) → Fin (N i))

/-- The gauge group. -/
abbrev SU3 : Type := specialUnitaryGroup (Fin 3) ℂ

section Lattice

variable {Nt d : ℕ} [NeZero Nt] {N : Fin d → ℕ} [∀ i, NeZero (N i)]

/-- The neighbor of a site in the time direction. -/
def timeShift (x : Site Nt N) : Site Nt N := (x.1 + 1, x.2)

/-- The neighbor of a site in a spatial direction. -/
def spaceShift (i : Fin d) (x : Site Nt N) : Site Nt N := (x.1, Function.update x.2 i (x.2 i + 1))

/-- The sign of the antiperiodic boundary condition: `-1` on the last time slice. -/
def timeSign (x : Site Nt N) : ℤ := if x.1.val + 1 = Nt then -1 else 1

/-- The staggered sign `η_i(x) = (-1)^{x_0 + x_1 + ⋯ + x_{i-1}}`, with coordinates that start at
one. -/
def stagger (i : Fin d) (x : Site Nt N) : ℤ :=
  (-1) ^ (x.1.val + 1 + ∑ j : Fin d, if j < i then (x.2 j).val + 1 else 0)

/-- **The staggered Dirac operator** with the temporal links `U₀`, the spatial links `U`, the
chemical potential `μ` and the mass `m`, arXiv:1508.03522, equation `eq:Dirac_op`. -/
noncomputable def dirac (U₀ : Site Nt N → SU3) (U : Fin d → Site Nt N → SU3) (μ m : ℝ) :
    Matrix (Site Nt N × Fin 3) (Site Nt N × Fin 3) ℂ := fun x y ↦
  (if y.1 = timeShift x.1 then
      Complex.exp μ * timeSign x.1 * (U₀ x.1 : Matrix (Fin 3) (Fin 3) ℂ) x.2 y.2 else 0) -
    (if x.1 = timeShift y.1 then
      Complex.exp (-μ) * timeSign y.1 * (U₀ y.1 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ x.2 y.2 else 0) +
    ∑ i, stagger i x.1 * ((if y.1 = spaceShift i x.1 then
        (U i x.1 : Matrix (Fin 3) (Fin 3) ℂ) x.2 y.2 else 0) -
      (if x.1 = spaceShift i y.1 then
        (U i y.1 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ x.2 y.2 else 0)) +
    if x = y then 2 * (m : ℂ) else 0

end Lattice

/-! ### The center -/

/-- The third root of unity `e^{2πi/3}`. -/
noncomputable def cubeRoot : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem isPrimitiveRoot_cubeRoot : IsPrimitiveRoot cubeRoot 3 := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  simpa [cubeRoot] using h

theorem cubeRoot_pow_three : cubeRoot ^ 3 = 1 := isPrimitiveRoot_cubeRoot.pow_eq_one

theorem cubeRoot_ne_zero : cubeRoot ≠ 0 := isPrimitiveRoot_cubeRoot.ne_zero (by norm_num)

theorem cubeRoot_sq : cubeRoot ^ 2 = -1 - cubeRoot := by
  have h := isPrimitiveRoot_cubeRoot.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h
  linear_combination h

theorem star_cubeRoot : star cubeRoot = cubeRoot⁻¹ := by
  have h : ‖cubeRoot‖ = 1 := isPrimitiveRoot_cubeRoot.norm'_eq_one (by norm_num)
  rw [Complex.star_def, Complex.inv_def, Complex.normSq_eq_norm_sq, h]
  simp

/-- The center element `e^{2πik/3}` of `SU(3)`. -/
noncomputable def centerElement (k : ℕ) : SU3 :=
  ⟨cubeRoot ^ k • 1, by
    have h1 : star (cubeRoot ^ k) * cubeRoot ^ k = 1 := by
      rw [star_pow, star_cubeRoot, ← mul_pow, inv_mul_cancel₀ cubeRoot_ne_zero, one_pow]
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff']
    refine ⟨?_, ?_⟩
    · rw [star_smul, star_one, smul_mul_smul_comm, h1, one_smul, one_mul]
    · rw [det_smul, det_one, mul_one, Fintype.card_fin, ← pow_mul, mul_comm, pow_mul,
        cubeRoot_pow_three, one_pow]⟩

@[simp]
theorem coe_centerElement (k : ℕ) :
    (centerElement k : Matrix (Fin 3) (Fin 3) ℂ) = cubeRoot ^ k • 1 := rfl

section Lattice

variable {Nt d : ℕ} [NeZero Nt] {N : Fin d → ℕ} [∀ i, NeZero (N i)]

/-- **The weight of a center subset**: the average of the determinants over the independent
multiplication of all temporal links by center elements, arXiv:1508.03522, equation
`eq:QCD_subsets_partition`. -/
noncomputable def subsetWeight (U₀ : Site Nt N → SU3) (U : Fin d → Site Nt N → SU3) (μ m : ℝ) : ℂ :=
  1 / 3 ^ Fintype.card (Site Nt N) *
    ∑ k : Site Nt N → Fin 3, (dirac (fun x ↦ centerElement (k x) * U₀ x) U μ m).det

end Lattice

/-- **The conjecture of arXiv:1508.03522**: the weight of every center subset is positive, on every
lattice with even extents, for every chemical potential and mass. -/
def CenterSubsetPositivity : Prop :=
  ∀ (Nt d : ℕ) (N : Fin d → ℕ) [NeZero Nt] [∀ i, NeZero (N i)], Even Nt → (∀ i, Even (N i)) →
    ∀ (U₀ : Site Nt N → SU3) (U : Fin d → Site Nt N → SU3) (μ m : ℝ),
      0 < (subsetWeight U₀ U μ m).re

end LGT.CenterSubsets
