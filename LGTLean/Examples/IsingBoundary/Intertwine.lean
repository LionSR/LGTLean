/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Amplitude
import LGTLean.Examples.IsingBoundary.TorusForm
import LGTLean.Examples.IsingEvenGap

/-!
# The periodic Ising matrix in the basis of spin products

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue.

The Fourier transform of a real function `f` of the spins is `amplitude f u = ∑_U chi u U * f U`,
for subsets `u` of `V` (functions `V → ZMod 2`), where `chi u U = ∏_{u x = 1} Z_x(U)`. Under it
multiplication by `Z_x Z_y` becomes translation by the pair `pairCharge x y = δ_x + δ_y`, and `X_x`
becomes multiplication by `(−1)^{u x}`. `squareAction L a b` is the transform of `M + C`, where `C`
is the constant `squareOffset L a b = 2L²a + L²b`: `(squareAction h) u = a ∑_{⟨x,y⟩} h (u + δ_x +
δ_y) + b (∑_x (−1)^{u x}) h u`.

Then `squareAction L a b (amplitude f) = amplitude (M f) + squareOffset L a b * amplitude f` for all
real `a`, `b` and all `L ≥ 1`, including the squares of width one and two, which have loops or
parallel bonds.

## Main definitions

* `LGT.Ising.Boundary.squareOffset`: the constant `2L²a + L²b`.

## Main results

* `LGT.Ising.Boundary.amplitude_flip`, `LGT.Ising.Boundary.amplitude_pair`: the transforms of a spin
  flip and of a product of two spins.
* `LGT.Ising.Boundary.amplitude_intertwine`: the identity above.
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

/-- Flipping the spin at `x` in the argument multiplies the amplitude at `u` by `(−1)^{u x}`. -/
theorem amplitude_flip (u : 𝕊) (x : 𝕍) (f : 𝕌 → ℝ) :
    amplitude (fun U ↦ f (flipSpin x U)) u =
      (if u x = 0 then 1 else -1) * amplitude f u := by
  rw [amplitude_apply, ← sum_flipSpin x]
  simp only [flipSpin_flipSpin, chi_flip, amplitude_apply, mul_sum, mul_assoc]

/-- Multiplication by `Z_x Z_y` translates the amplitude by the pair `{x, y}`. -/
theorem amplitude_pair (u : 𝕊) (x y : 𝕍) (f : 𝕌 → ℝ) :
    amplitude (fun U ↦ sgn (U x) * sgn (U y) * f U) u =
      amplitude f (u + pairCharge x y) := by
  simp only [amplitude_apply, pairCharge, chi_add, chi_single, mul_assoc]
  rfl

/-- The constant `2L² a + L² b`, by which `a ∑ Z_x Z_y + b ∑ X_x` differs from the matrix `M = −H`.
-/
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

/-- The transform `amplitude` intertwines `M + squareOffset L a b` with `squareAction L a b`. -/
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
