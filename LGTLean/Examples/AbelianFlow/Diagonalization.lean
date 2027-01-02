/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.JointSpectrum
import LGTLean.Net.SpectralLabels

/-!
# Multiplicities of the eigenvalues at zero field

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. Consider the Hamiltonian `weighted G b J = ∑ v, b v (1 - Q_v) + ∑ v, J v (1 - R_v)` with
real weights, where `Q_v` projects onto trivial flux through the plaquette at `v` and `R_v` averages
over the gauge transformations at `v`. It has an orthonormal basis of eigenvectors labelled by
configurations `z`, with the eigenvalues `energy b J z`. An eigenvalue depends only on the fluxes
`s` and the charges `q` of `z`, and is the sum `cost b s + cost J q` of the weights of the
nontrivial ones.

Every family `s` of fluxes with product one and every family `q` of charges with product one belong
to exactly `|G| ^ 2` labels. Hence the dimension of the eigenspace at a real number `e` is `|G| ^ 2`
times the number of the pairs `(s, q)` with `cost b s + cost J q = e`, including accidental
coincidences. The trace of the exponential is the sum of `exp (t · energy b J z)` over all `z`.

## Main results

* `LGT.AbelianFields.FourierTree.sum_labels`: sums of functions of the energy.
* `LGT.AbelianFields.FourierTree.multiplicity_neutral`: the dimension of an eigenspace.
* `LGT.AbelianFields.FourierTree.trace_weighted`: the trace of the exponential.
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

/-- The columns of `synthesis` form an orthonormal basis of eigenvectors of `weighted G b J` with
the eigenvalues `energy b J z`. -/
theorem weighted_labels (b J : 𝒱 → ℝ) :
    SpectralLabels (weighted G b J) synthesis (energy b J) :=
  ⟨synthesis_unitary, weighted_synthesis b J⟩

/-- The same statement for the Hamiltonian `twoFieldMatrix G L 0 b J 0` with constant weights. -/
theorem uniform_labels (b J : ℝ) :
    SpectralLabels (twoFieldMatrix G L 0 b J 0) synthesis
      (energy (fun _ ↦ b) (fun _ ↦ J)) :=
  ⟨synthesis_unitary, zeroField_synthesis b J⟩

omit [DecidableEq G] in
/-- The energy of a label does not depend on its values at the two corner links. -/
theorem energy_eq (b J : 𝒱 → ℝ) {z w : 𝒲} (he : ∀ e ∈ (controls L)ᶜ, z e = w e) :
    energy b J z = energy b J w := by
  obtain ⟨hm, he⟩ := (fields_eq_iff z w).2 he
  rw [energy, hm, he, energy]

open scoped Classical in
/-- The sum of `F (energy b J z)` over all labels `z` is `|G| ^ 2` times the sum of
`F (cost b s + cost J q)` over the families `s` of fluxes and `q` of charges with product one. -/
theorem sum_labels (b J : 𝒱 → ℝ) (F : ℝ → ℂ) :
    ∑ z : 𝒲, F (energy b J z) = (Fintype.card G : ℂ) ^ 2 *
      ∑ s : Neutral 𝒱 G, ∑ q : Neutral 𝒱 (Dual G), F (cost b s.val + cost J q.val) := by
  let f := fun x : Neutral 𝒱 G × Neutral 𝒱 (Dual G) × G × G ↦
    F (cost b x.1.val + cost J x.2.1.val)
  calc
    _ = ∑ x, f x := Equiv.sum_comp labelEquiv f
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, f, sum_const, card_univ, nsmul_eq_mul,
        sq, Finset.mul_sum, Fintype.card_prod, Nat.cast_mul, mul_assoc]

open scoped Classical in
/-- The dimension of the eigenspace at `e` is the number of labels with the energy `e`. -/
theorem multiplicity_sum (b J : 𝒱 → ℝ) (e : ℝ) :
    (Module.finrank ℂ (groundSpace (weighted G b J) e) : ℂ) =
      ∑ z : 𝒲, if energy b J z = e then (1 : ℂ) else 0 := by
  rw [(weighted_labels b J).multiplicity, Nat.card_eq_fintype_card, ← sum_filter, sum_const,
    nsmul_eq_mul, mul_one, Fintype.card_subtype]

open scoped Classical in
/-- **The dimension of an eigenspace.** It is `|G| ^ 2` times the number of pairs of families of
fluxes and charges, each with product one, such that `cost b s + cost J q = e`. -/
theorem multiplicity_neutral (b J : 𝒱 → ℝ) (e : ℝ) :
    (Module.finrank ℂ (groundSpace (weighted G b J) e) : ℂ) =
      (Fintype.card G : ℂ) ^ 2 * ∑ s : Neutral 𝒱 G, ∑ q : Neutral 𝒱 (Dual G),
        if cost b s.val + cost J q.val = e then (1 : ℂ) else 0 := by
  rw [multiplicity_sum]
  exact sum_labels b J fun x ↦ if x = e then 1 else 0

/-- For complex `t`, the trace of `exp (t · weighted G b J)` is the sum over the labels `z` of
`exp (t · energy b J z)`. -/
theorem trace_weighted (b J : 𝒱 → ℝ) (t : ℂ) :
    (NormedSpace.exp (t • weighted G b J)).trace =
      ∑ z : 𝒲, Complex.exp (t * energy b J z) :=
  (weighted_labels b J).trace_exp t

end LGT.AbelianFields.FourierTree

end
