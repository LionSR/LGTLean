/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.SpectralCounts

/-!
# Exact evaluation of the multiplicities for integer and rational couplings

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. The Hamiltonian at zero fields is `twoFieldMatrix G L 0 b J 0` with real couplings. The
algorithms `levelCount` and `cumulative` compute the dimensions of its eigenspaces, and of the sums
of the eigenspaces below a given energy, by additions, multiplications and comparisons in an ordered
ring `A`. Here we state their correctness for inputs in `A`, with a ring homomorphism `f : A → ℝ`
that maps them to the couplings of the Hamiltonian. For `A = ℤ` and `A = ℚ` the algorithms can be
executed. Each cumulative count takes at most `2 (L ^ 2 + 1)` steps, on integers whose length grows
with `L`.

## Main results

* `LGT.AbelianFields.FourierTree.levelCount_int`, `LGT.AbelianFields.FourierTree.levelCount_rat`:
  the dimension of an eigenspace.
* `LGT.AbelianFields.FourierTree.cumulative_rat`,
  `LGT.AbelianFields.FourierTree.cumulative_strict_rat`: the number of eigenvalues at most `e`, and
  less than `e`.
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

variable {A : Type} [Ring A] [LinearOrder A] [IsStrictOrderedRing A]

/-- Let `f : A → ℝ` be an injective homomorphism from an ordered ring. For `b, J, e ∈ A`, the level
count is the dimension of the eigenspace at `f e` of the Hamiltonian with the couplings `f b`,
`f J`. -/
theorem counted_level (f : A →+* ℝ) (hf : Function.Injective f) (b J e : A) :
    levelCount (Fintype.card G) (L ^ 2) b J e =
      Module.finrank ℂ (groundSpace (twoFieldMatrix G L 0 (f b) (f J) 0) (f e)) := by
  rw [levelCount_eq (sum_ways Fintype.card_pos (pow_pos (NeZero.pos L) 2)), multiplicity]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
  have h : k * b + l * J = e ↔ k * f b + l * f J = f e := by
    rw [← hf.eq_iff, map_add, map_mul, map_mul, map_natCast, map_natCast]
  simp only [h]

/-- Let `f : A → ℝ` be a homomorphism from an ordered ring, and let `p` be a property of elements of
`A` that is inherited by smaller elements and is equivalent to `f a ∈ S`. Then the cumulative count
for `p` is the dimension of the span of the eigenvectors with eigenvalue in `S`, for the couplings
`f b`, `f J`. -/
theorem counted_cut (f : A →+* ℝ) (b J : A) (p : A → Prop) [DecidablePred p]
    (hp : ∀ x y, x ≤ y → p y → p x) (S : Set ℝ)
    (he : ∀ a, p a ↔ f a ∈ S) :
    cumulative (Fintype.card G) (L ^ 2) b J p =
      Module.finrank ℂ
        (spectralSubspace (toEuclideanLin (twoFieldMatrix G L 0 (f b) (f J) 0)) S) := by
  classical
  rw [cumulative_eq (sum_ways Fintype.card_pos (pow_pos (NeZero.pos L) 2)) _ _ _ hp,
    spectral_count]
  simp only [he, map_add, map_mul, map_natCast]

/-- For integers `b`, `J`, `e`, the level count, computed in `ℤ`, is the dimension of the eigenspace
of `twoFieldMatrix G L 0 b J 0` at `e`. -/
theorem levelCount_int (b J e : ℤ) :
    levelCount (Fintype.card G) (L ^ 2) b J e =
      Module.finrank ℂ (groundSpace (twoFieldMatrix G L 0 b J 0) e) :=
  counted_level (Int.castRingHom ℝ) Int.cast_injective b J e

/-- For rational `b`, `J`, `e`, the level count, computed in `ℚ`, is the dimension of the eigenspace
of `twoFieldMatrix G L 0 b J 0` at `e`. -/
theorem levelCount_rat (b J e : ℚ) :
    levelCount (Fintype.card G) (L ^ 2) b J e =
      Module.finrank ℂ (groundSpace (twoFieldMatrix G L 0 b J 0) e) :=
  counted_level (Rat.castHom ℝ) Rat.cast_injective b J e

/-- For rational `b`, `J`, `e`, the cumulative count for `· ≤ e` is the number of eigenvalues of
`twoFieldMatrix G L 0 b J 0` at most `e`, with multiplicity. -/
theorem cumulative_rat (b J e : ℚ) :
    cumulative (Fintype.card G) (L ^ 2) b J (· ≤ e) =
      Module.finrank ℂ
        (spectralSubspace (toEuclideanLin (twoFieldMatrix G L 0 b J 0)) (Set.Iic e)) :=
  counted_cut (Rat.castHom ℝ) b J _ (fun _ _ h h' ↦ h.trans h') (Set.Iic (e : ℝ))
    (fun a ↦ by change a ≤ e ↔ (a : ℝ) ≤ e; exact Rat.cast_le.symm)

/-- For rational `b`, `J`, `e`, the cumulative count for `· < e` is the number of eigenvalues of
`twoFieldMatrix G L 0 b J 0` less than `e`, with multiplicity. -/
theorem cumulative_strict_rat (b J e : ℚ) :
    cumulative (Fintype.card G) (L ^ 2) b J (· < e) =
      Module.finrank ℂ
        (spectralSubspace (toEuclideanLin (twoFieldMatrix G L 0 b J 0)) (Set.Iio e)) :=
  counted_cut (Rat.castHom ℝ) b J _ (fun _ _ h h' ↦ h.trans_lt h') (Set.Iio (e : ℝ))
    (fun a ↦ by change a < e ↔ (a : ℝ) < e; exact Rat.cast_lt.symm)

end LGT.AbelianFields.FourierTree

end
