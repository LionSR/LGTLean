/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.JointSpectrum
import LGTLean.Net.SpectralLabels

/-!
# All zero-field energies and their multiplicities

The two neutral assignments have independent energy contributions. Each
pair of assignments occurs exactly |G|² times. The formula aggregates all
accidental coincidences between real energies.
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

theorem weighted_labels (b J : 𝒱 → ℝ) :
    SpectralLabels (weighted G b J) synthesis (energy b J) :=
  ⟨synthesis_unitary, weighted_synthesis b J⟩

theorem uniform_labels (b J : ℝ) :
    SpectralLabels (twoFieldMatrix G L 0 b J 0) synthesis
      (energy (fun _ ↦ b) (fun _ ↦ J)) :=
  ⟨synthesis_unitary, zeroField_synthesis b J⟩

omit [DecidableEq G] in
theorem energy_eq (b J : 𝒱 → ℝ) {z w : 𝒲} (he : ∀ e ∈ (controls L)ᶜ, z e = w e) :
    energy b J z = energy b J w := by
  obtain ⟨hm, he⟩ := (fields_eq_iff z w).2 he
  rw [energy, hm, he, energy]

open scoped Classical in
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
theorem multiplicity_sum (b J : 𝒱 → ℝ) (e : ℝ) :
    (Module.finrank ℂ (groundSpace (weighted G b J) e) : ℂ) =
      ∑ z : 𝒲, if energy b J z = e then (1 : ℂ) else 0 := by
  rw [(weighted_labels b J).multiplicity, Nat.card_eq_fintype_card, ← sum_filter, sum_const,
    nsmul_eq_mul, mul_one, Fintype.card_subtype]

open scoped Classical in
theorem multiplicity_neutral (b J : 𝒱 → ℝ) (e : ℝ) :
    (Module.finrank ℂ (groundSpace (weighted G b J) e) : ℂ) =
      (Fintype.card G : ℂ) ^ 2 * ∑ s : Neutral 𝒱 G, ∑ q : Neutral 𝒱 (Dual G),
        if cost b s.val + cost J q.val = e then (1 : ℂ) else 0 := by
  rw [multiplicity_sum]
  exact sum_labels b J fun x ↦ if x = e then 1 else 0

theorem trace_weighted (b J : 𝒱 → ℝ) (t : ℂ) :
    (NormedSpace.exp (t • weighted G b J)).trace =
      ∑ z : 𝒲, Complex.exp (t * energy b J z) :=
  (weighted_labels b J).trace_exp t

end LGT.AbelianFields.FourierTree

end
