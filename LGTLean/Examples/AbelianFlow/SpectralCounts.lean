/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Multiplicity
import LGTLean.Examples.AbelianFlow.CountAlgorithm

/-!
# The number of eigenvalues at zero field in a set of energies

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. For the Hamiltonian at zero fields, `twoFieldMatrix G L 0 b J 0` with real couplings of any
sign, let `E(S)` be the span of the eigenvectors with eigenvalue in a set `S` of real numbers
(`spectralSubspace`). With `q = |G|` and `n = L ^ 2`,

    dim E(S) = ∑ {(k, l) | k b + l J ∈ S}, ways q n k · ways q n l,    0 ≤ k, l ≤ n,

where `ways q n k = (n choose k) ((q - 1) ^ k + (-1) ^ k (q - 1))`. If `S` contains with every
number all smaller ones, this is the result of the algorithm `cumulative`. The dimension of a single
eigenspace is the result of `levelCount`.

## Main results

* `LGT.AbelianFields.FourierTree.spectral_count`: the formula for any set of energies.
* `LGT.AbelianFields.FourierTree.cumulative_finrank`,
  `LGT.AbelianFields.FourierTree.levelCount_finrank`: correctness of the algorithms.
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

/-- For every set `S` of real numbers, the span of the eigenvectors of `twoFieldMatrix G L 0 b J 0`
with eigenvalue in `S` has the dimension `∑ ways |G| (L ^ 2) k · ways |G| (L ^ 2) l`, the sum over
the pairs `k, l ≤ L ^ 2` with `k b + l J ∈ S`. -/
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

/-- **The cumulative count is a dimension.** If `S` contains with every number all smaller ones,
then `cumulative |G| (L ^ 2) b J (· ∈ S)` is the dimension of the span of the eigenvectors of
`twoFieldMatrix G L 0 b J 0` with eigenvalue in `S`. -/
theorem cumulative_finrank (b J : ℝ) (S : Set ℝ) [DecidablePred (· ∈ S)]
    (hS : IsLowerSet S) :
    cumulative (Fintype.card G) (L ^ 2) b J (· ∈ S) =
      Module.finrank ℂ (spectralSubspace (toEuclideanLin (twoFieldMatrix G L 0 b J 0)) S) := by
  rw [cumulative_eq (sum_ways Fintype.card_pos (pow_pos (NeZero.pos L) 2)) _ _ _
    (fun _ _ h ↦ hS h),
    spectral_count]

/-- **The level count is a multiplicity.** For real `b`, `J`, `e`, `levelCount |G| (L ^ 2) b J e` is
the dimension of the eigenspace of `twoFieldMatrix G L 0 b J 0` at `e`. -/
theorem levelCount_finrank (b J e : ℝ) :
    levelCount (Fintype.card G) (L ^ 2) b J e =
      Module.finrank ℂ (groundSpace (twoFieldMatrix G L 0 b J 0) e) := by
  rw [levelCount_eq (sum_ways Fintype.card_pos (pow_pos (NeZero.pos L) 2)), multiplicity]

end LGT.AbelianFields.FourierTree

end
