/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Amplitude
import LGTLean.Examples.IsingBoundary.TorusForm
import LGTLean.Examples.IsingEvenGap

/-!
# The periodic Ising matrix in the two bases

The constant subtracted in LGT.Ising.periodicMatrix is included
explicitly. This identity uses the matrix of the library, for arbitrary
real couplings and all positive side lengths, including the two tori
with loops or parallel bonds.
-/

open LGT.GroupElement (sgn)
open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (signEquiv pairCharge)
open Z2 (flipSpin flipAll)

variable {L : ℕ} [NeZero L]

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝔼" => (Fin 2 → ZMod L) × Fin 2
local notation "𝕊" => (Fin 2 → ZMod L) → ZMod 2
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)

private theorem chi_flip (u : 𝕊) (x : 𝕍) (U : 𝕌) :
    chi u (signEquiv ∘ flipSpin x U) =
      (if u x = 0 then 1 else -1) * chi u (signEquiv ∘ U) := by
  let c (U : 𝕌) (y : 𝕍) := if u y = 0 then 1 else sgn (U y)
  change (∏ y, c (flipSpin x U) y) = (if u x = 0 then 1 else -1) * ∏ y, c U y
  have he : c (flipSpin x U) x = (if u x = 0 then 1 else -1) * c U x := by
    unfold c
    rw [flipSpin, Function.update_self, signR_ofAdd_mul]
    split_ifs <;> ring
  rw [← mul_prod_erase _ (c (flipSpin x U)) (mem_univ x),
    ← mul_prod_erase _ (c U) (mem_univ x), he, mul_assoc]
  congr 2
  refine prod_congr rfl fun y hy ↦ ?_
  unfold c
  rw [flipSpin, Function.update_of_ne (mem_erase.mp hy).1]

theorem amplitude_flip (u : 𝕊) (x : 𝕍) (f : 𝕌 → ℝ) :
    amplitude (fun U ↦ f (flipSpin x U)) u =
      (if u x = 0 then 1 else -1) * amplitude f u := by
  rw [amplitude_apply, ← sum_flipSpin x]
  simp only [flipSpin_flipSpin, chi_flip, amplitude_apply, mul_sum, mul_assoc]

theorem amplitude_pair (u : 𝕊) (x y : 𝕍) (f : 𝕌 → ℝ) :
    amplitude (fun U ↦ sgn (U x) * sgn (U y) * f U) u =
      amplitude f (u + pairCharge x y) := by
  simp only [amplitude_apply, pairCharge, chi_add, chi_single, mul_assoc]
  rfl

/-- The constant term removed from the unshifted spin Hamiltonian. -/
def squareOffset (L : ℕ) [NeZero L] (a b : ℝ) : ℝ :=
  (∑ _ : (Fin 2 → ZMod L) × Fin 2, a) + ∑ _ : Fin 2 → ZMod L, b

private theorem periodic_add (a b : ℝ) (f : 𝕌 → ℝ) (U : 𝕌) :
    (periodicMatrix L a b *ᵥ f) U + squareOffset L a b * f U =
    (∑ e : 𝔼, a * (sgn (U (tsrc L 2 e)) * sgn (U (tdst L 2 e)) * f U)) +
    ∑ x, b * f (flipSpin x U) := by
  have hs : sgnR 1 = 1 := by simp [sgnR]
  rw [periodicMatrix, twistedMatrix_mulVec_real, isingPotential, squareOffset]
  simp only [hs, one_mul, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const,
    card_univ, nsmul_eq_mul]
  change -(b * ((Fintype.card (𝕍) : ℝ) * f U - ∑ x, f (flipSpin x U))) +
      -(a * ((Fintype.card (𝔼) : ℝ) * 1 -
        ∑ e, sgn (U (tsrc L 2 e)) * sgn (U (tdst L 2 e)))) * f U + _ = _
  ring

theorem amplitude_intertwine (a b : ℝ) (f : 𝕌 → ℝ) :
    squareAction L a b (amplitude f) =
      amplitude (periodicMatrix L a b *ᵥ f) + squareOffset L a b • amplitude f := by
  rw [← map_smul, ← map_add]
  have he : periodicMatrix L a b *ᵥ f + squareOffset L a b • f =
      (∑ e : 𝔼, a • fun U ↦ sgn (U (tsrc L 2 e)) * sgn (U (tdst L 2 e)) * f U) +
      ∑ x : 𝕍, b • fun U ↦ f (flipSpin x U) := by
    funext U
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, periodic_add]
  rw [he, map_add, map_sum, map_sum]
  funext u
  rw [squareAction, momentAction_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply, sum_mul]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, amplitude_pair, amplitude_flip, mul_assoc b]

end LGT.Ising.Boundary
