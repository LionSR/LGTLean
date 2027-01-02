/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.TreeFourier

/-!
# Simultaneous diagonalization of the plaquette and vertex projections

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. Let `Q_v = flatTest G v` be the projection onto trivial flux through the plaquette at `v`,
and `R_v = starMean G v` the average over the gauge transformations at `v`. The columns of the
unitary matrix `synthesis`, labelled by configurations `z`, have the fluxes `magnetic z` and the
charges `electric z`. Hence they are common eigenvectors:

    Q_v ψ_z = [magnetic z v = 1] ψ_z,    R_v ψ_z = [electric z v = 1] ψ_z.

For arbitrary real weights `b v` and `J v` the matrix
`weighted G b J = ∑ v, b v (1 - Q_v) + ∑ v, J v (1 - R_v)` has the eigenvectors `ψ_z` with the
eigenvalues

    energy b J z = ∑ {v | magnetic z v ≠ 1}, b v + ∑ {v | electric z v ≠ 1}, J v.

For constant weights it is the Hamiltonian at zero fields, `twoFieldMatrix G L 0 b J 0`.

## Main definitions

* `LGT.AbelianFields.FourierTree.weighted`: the Hamiltonian with weights.
* `LGT.AbelianFields.FourierTree.cost`, `LGT.AbelianFields.FourierTree.energy`: the eigenvalues.

## Main results

* `LGT.AbelianFields.FourierTree.flat_synthesis`, `LGT.AbelianFields.FourierTree.star_synthesis`:
  the eigenvalues of the projections.
* `LGT.AbelianFields.FourierTree.weighted_synthesis`: the eigenvalues of the Hamiltonian.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields.FourierTree

open AbelianDuality AbelianPotts GroupElement QuantumDouble QuantumDouble.TreeRegisters
open QuantumDouble.TreeRegisters.Seam ManyBody.Reversible
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => TorusLink L L
local notation "𝒲" => TorusLink L L → G

open scoped Classical in
/-- The number one if `x = 1`, and zero otherwise. -/
def test {A : Type} [One A] (x : A) : ℂ := if x = 1 then 1 else 0

theorem flat_entry (v : 𝒱) (g z : 𝒲) :
    (flatTest G v * (synthesis : LinkMatrix G L)) g z = synthesis g z * test (magnetic z v) := by
  rw [flatTest, diagonal_mul]
  by_cases h : synthesis g z = 0
  · rw [h, zero_mul, mul_zero]
  · rw [synthesis_flux h, mul_comm, test]
    congr

theorem star_entry (v : 𝒱) (g z : 𝒲) :
    (starMean G v * (synthesis : LinkMatrix G L)) g z = synthesis g z * test (electric z v) := by
  change (starMean G v *ᵥ (fun y ↦ synthesis y z)) g = _
  rw [starMean_mulVec]
  have he (x : G) : synthesis (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v x) g) z =
      chr (electric z v) x * synthesis g z :=
    (synthesis_gauge g z (Pi.mulSingle v x)).trans (by rw [single_phase])
  simp only [he, ← Finset.sum_mul, sum_chr, test]
  split
  · rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul, mul_one]
  · rw [zero_mul, mul_zero, mul_zero]

/-- The column `z` of `synthesis` is an eigenvector of `flatTest G v`, with the eigenvalue one if
the flux `magnetic z v` is trivial and zero otherwise. -/
theorem flat_synthesis (v : 𝒱) :
    flatTest G v * synthesis = synthesis * diagonal (fun z ↦ test (magnetic z v)) := by
  ext g z
  rw [flat_entry, mul_diagonal]

/-- The column `z` of `synthesis` is an eigenvector of `starMean G v`, with the eigenvalue one if
the charge `electric z v` is trivial and zero otherwise. -/
theorem star_synthesis (v : 𝒱) :
    starMean G v * synthesis = synthesis * diagonal (fun z ↦ test (electric z v)) := by
  ext g z
  rw [star_entry, mul_diagonal]

/-- The Hamiltonian `∑ v, b v (1 - Q_v) + ∑ v, J v (1 - R_v)` with arbitrary real weights. -/
def weighted (G : Type) [CommGroup G] [Fintype G] [DecidableEq G]
    (b J : 𝒱 → ℝ) : LinkMatrix G L :=
  (∑ v, b v • (1 - flatTest G v)) + ∑ v, J v • (1 - starMean G v)

open scoped Classical in
/-- The sum of the weights `b i` over the indices with `s i ≠ 1`. -/
def cost {I A : Type} [Fintype I] [One A] (b : I → ℝ) (s : I → A) : ℝ :=
  ∑ i, if s i = 1 then 0 else b i

/-- The eigenvalue of the column `z`: the weights `b v` of the nontrivial fluxes plus the weights
`J v` of the nontrivial charges. -/
def energy (b J : 𝒱 → ℝ) (z : 𝒲) : ℝ :=
  cost b (magnetic z) + cost J (electric z)

private theorem cost_mul {I A : Type} [Fintype I] [One A] (b : I → ℝ)
    (s : I → A) (x : ℂ) :
    (∑ i, (b i : ℂ) * (x - x * test (s i))) = x * (cost b s : ℂ) := by
  rw [cost, Complex.ofReal_sum, Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : s i = 1 <;> simp [test, h, mul_comm]

/-- **Diagonalization for arbitrary weights.** The column `z` of `synthesis` is an eigenvector of
`weighted G b J` with the eigenvalue `energy b J z`. -/
theorem weighted_synthesis (b J : 𝒱 → ℝ) :
    weighted G b J * synthesis = synthesis * diagonal (fun z ↦ (energy b J z : ℂ)) := by
  ext g z
  simp only [weighted, Matrix.add_mul, Matrix.sum_mul, smul_mul_assoc, Matrix.sub_mul,
    Matrix.one_mul, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
    Complex.real_smul, flat_entry, star_entry, mul_diagonal, energy, Complex.ofReal_add]
  rw [cost_mul b (magnetic z), cost_mul J (electric z), mul_add]

/-- For constant weights the Hamiltonian is `twoFieldMatrix G L 0 b J 0`. -/
theorem weighted_const (G : Type) [CommGroup G] [Fintype G] [DecidableEq G] (b J : ℝ) :
    weighted G (fun _ : 𝒱 ↦ b) (fun _ ↦ J) = twoFieldMatrix G L 0 b J 0 := by
  simp only [weighted, ← Finset.smul_sum, twoFieldMatrix, zero_smul, zero_add, add_zero]

/-- The column `z` of `synthesis` is an eigenvector of `twoFieldMatrix G L 0 b J 0` with the
eigenvalue `energy b J z` for constant weights. -/
theorem zeroField_synthesis (b J : ℝ) :
    twoFieldMatrix G L 0 b J 0 * synthesis =
      synthesis * diagonal (fun z ↦ (energy (fun _ ↦ b) (fun _ ↦ J) z : ℂ)) := by
  rw [← weighted_const, weighted_synthesis]

end LGT.AbelianFields.FourierTree

end
