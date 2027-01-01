/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.SpectralCounts

/-!
# Executable rank and multiplicity certificates

The code uses exact ordered ring arithmetic. These statements relate
evaluations with integer or rational input directly to dimensions in
the original real-coupling Hamiltonian. Each sweep is tail recursive
with at most 2(L² + 1) steps. Integer bit lengths grow with volume.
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

theorem counted_level (f : A →+* ℝ) (hf : Function.Injective f) (b J e : A) :
    levelCount (Fintype.card G) (L ^ 2) b J e =
      Module.finrank ℂ (groundSpace (twoFieldMatrix G L 0 (f b) (f J) 0) (f e)) := by
  rw [levelCount_eq (sum_ways Fintype.card_pos (pow_pos (NeZero.pos L) 2)), multiplicity]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
  have h : k * b + l * J = e ↔ k * f b + l * f J = f e := by
    rw [← hf.eq_iff, map_add, map_mul, map_mul, map_natCast, map_natCast]
  simp only [h]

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

/-- **Exact single-level algorithm**, using two sweeps with integer inputs. -/
theorem levelCount_int (b J e : ℤ) :
    levelCount (Fintype.card G) (L ^ 2) b J e =
      Module.finrank ℂ (groundSpace (twoFieldMatrix G L 0 b J 0) e) :=
  counted_level (Int.castRingHom ℝ) Int.cast_injective b J e

/-- **Exact single-level algorithm**, using two sweeps with rational inputs. -/
theorem levelCount_rat (b J e : ℚ) :
    levelCount (Fintype.card G) (L ^ 2) b J e =
      Module.finrank ℂ (groundSpace (twoFieldMatrix G L 0 b J 0) e) :=
  counted_level (Rat.castHom ℝ) Rat.cast_injective b J e

/-- **Exact rank up to a cutoff**, using one sweep. -/
theorem cumulative_rat (b J e : ℚ) :
    cumulative (Fintype.card G) (L ^ 2) b J (· ≤ e) =
      Module.finrank ℂ
        (spectralSubspace (toEuclideanLin (twoFieldMatrix G L 0 b J 0)) (Set.Iic e)) :=
  counted_cut (Rat.castHom ℝ) b J _ (fun _ _ h h' ↦ h.trans h') (Set.Iic (e : ℝ))
    (fun a ↦ by change a ≤ e ↔ (a : ℝ) ≤ e; exact Rat.cast_le.symm)

/-- **Exact rank strictly below a cutoff**, including negative or zero weights. -/
theorem cumulative_strict_rat (b J e : ℚ) :
    cumulative (Fintype.card G) (L ^ 2) b J (· < e) =
      Module.finrank ℂ
        (spectralSubspace (toEuclideanLin (twoFieldMatrix G L 0 b J 0)) (Set.Iio e)) :=
  counted_cut (Rat.castHom ℝ) b J _ (fun _ _ h h' ↦ h.trans_lt h') (Set.Iio (e : ℝ))
    (fun a ↦ by change a < e ↔ (a : ℝ) < e; exact Rat.cast_lt.symm)

end LGT.AbelianFields.FourierTree

end
