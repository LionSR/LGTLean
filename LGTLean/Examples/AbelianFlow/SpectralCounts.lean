/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Multiplicity
import LGTLean.Examples.AbelianFlow.CountAlgorithm

/-!
# Dimensions of energy windows on the original link Hilbert space

The same counting formula works for a single eigenvalue, a cumulative
count and the rank of an arbitrary spectral interval. It counts states
before any gauge projection.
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

theorem spectral_count (b J : ℝ) (S : Set ℝ) [DecidablePred (· ∈ S)] :
    Module.finrank ℂ
      (spectralSubspace (toEuclideanLin (twoFieldMatrix G L 0 b J 0)) S) =
      ∑ k ∈ range (L ^ 2 + 1), ∑ l ∈ range (L ^ 2 + 1),
        if k * b + l * J ∈ S then ways (Fintype.card G) (L ^ 2) k *
          ways (Fintype.card G) (L ^ 2) l else 0 := by
  classical
  rw [(uniform_labels b J).spectral_dimension, Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply Nat.cast_injective (R := ℂ)
  have h := sum_counts (G := G) (L := L) b J (fun a ↦ if a ∈ S then 1 else 0)
  simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_mul,
    ways_cast Fintype.card_pos, mul_ite, mul_one, mul_zero, ← sum_filter, sum_const,
    nsmul_eq_mul] using h

/-- **Certified running count.** Any lower set of energies works, including
strict and nonstrict cuts and either sign of the couplings. -/
theorem cumulative_finrank (b J : ℝ) (S : Set ℝ) [DecidablePred (· ∈ S)]
    (hS : IsLowerSet S) :
    cumulative (Fintype.card G) (L ^ 2) b J (· ∈ S) =
      Module.finrank ℂ (spectralSubspace (toEuclideanLin (twoFieldMatrix G L 0 b J 0)) S) := by
  rw [cumulative_eq (sum_ways Fintype.card_pos (pow_pos (NeZero.pos L) 2)) _ _ _
    (fun _ _ h ↦ hS h),
    spectral_count]

/-- **Certified energy multiplicity.** The abstract real-input version is
convenient for mathematical statements. -/
theorem levelCount_finrank (b J e : ℝ) :
    levelCount (Fintype.card G) (L ^ 2) b J e =
      Module.finrank ℂ (groundSpace (twoFieldMatrix G L 0 b J 0) e) := by
  rw [levelCount_eq (sum_ways Fintype.card_pos (pow_pos (NeZero.pos L) 2)), multiplicity]

end LGT.AbelianFields.FourierTree

end
