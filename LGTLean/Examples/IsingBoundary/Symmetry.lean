/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.EvenGap

/-!
# Lattice symmetries of the ground state amplitudes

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
becomes multiplication by `(−1)^{u x}`. `boundaryAmplitude f u = amplitude f u / amplitude f 0` is
the transform normalized to `1` at the empty set. If `f` is a ground state this is the correlation
of the spins in `u` at a free end of the imaginary-time evolution, with `f` at the other end.

For `b > 0` the largest eigenvalue of `M` is simple. A permutation of the sites that preserves the
bond energy maps the ground state to a multiple of itself, and since the normalization divides by
the sum `amplitude f 0` of the components, the normalized amplitudes are invariant. In particular
the amplitude at a pair of sites on a common row or column depends on their distance only.

## Main results

* `LGT.Ising.Boundary.boundary_pair_symm`: invariance of the amplitudes at pairs.
* `LGT.Ising.Boundary.boundary_pair_axis`: reduction of axial pairs to the pairs `{0, j e₁}`.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (signEquiv pairCharge)
open Z2 (flipSpin)

variable {L : ℕ} [NeZero L] {a b : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

omit [NeZero L] in
private theorem flip_comp (π : Equiv.Perm (𝕍)) (x : 𝕍) (U : 𝕌) :
    flipSpin (π x) U ∘ π = flipSpin x (U ∘ π) := by
  funext y
  by_cases hy : y = x
  · subst y
    simp [flipSpin]
  simp [flipSpin, Function.update_of_ne hy, Function.update_of_ne (π.injective.ne hy)]

private theorem periodic_comp (π : Equiv.Perm (𝕍))
    (hπ : ∀ U : 𝕌, isingPotential (fun _ ↦ 1) a (U ∘ π) = isingPotential (fun _ ↦ 1) a U)
    (b : ℝ) (f : 𝕌 → ℝ) (U : 𝕌) :
    (periodicMatrix L a b *ᵥ fun V ↦ f (V ∘ π)) U = (periodicMatrix L a b *ᵥ f) (U ∘ π) := by
  rw [periodicMatrix, twistedMatrix_mulVec_real, twistedMatrix_mulVec_real, hπ]
  rw [← Equiv.sum_comp π (fun x ↦ f (U ∘ π) - f (flipSpin x U ∘ π))]
  simp only [flip_comp]

/-- Let `a, b > 0` and let `π` be a permutation of the sites that preserves the bond energy of every
configuration. Then the normalized amplitudes of the ground state at the pairs `{π x, π y}` and
`{x, y}` are equal. -/
theorem boundary_pair_symm (ha : 0 < a) (hb : 0 < b)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (π : Equiv.Perm (𝕍))
    (hπ : ∀ U : 𝕌, isingPotential (fun _ ↦ 1) a (U ∘ π) = isingPotential (fun _ ↦ 1) a U)
    (x y : 𝕍) :
    boundaryAmplitude ((𝕄).eigenfunction i) (pairCharge (π x) (π y)) =
    boundaryAmplitude ((𝕄).eigenfunction i) (pairCharge x y) := by
  let v := (𝕄).eigenfunction i
  let P : Equiv.Perm (𝕌) := π.symm.arrowCongr (Equiv.refl _)
  let f (U : 𝕌) := v (U ∘ π)
  have he : periodicMatrix L a b *ᵥ f = (𝕄).eigenvalues i • f := by
    funext U
    rw [periodic_comp π hπ b v U]
    exact congrFun ((𝕄).mulVec_eigenfunction i) (U ∘ π)
  have hc : (𝕄).eigenvalues i * ∑ U, f U ^ 2 ≤ ∑ U, f U * (periodicMatrix L a b *ᵥ f) U := by
    rw [he, mul_sum]
    exact le_of_eq (sum_congr rfl fun U _ ↦ by rw [Pi.smul_apply, smul_eq_mul]; ring)
  let c := (𝕄).realCoefficient f i
  have hf : f = c • v :=
    funext ((𝕄).eq_of_le_energy (twistedMatrix_top (fun _ ↦ 1) a hb hi).1 hc)
  have h₀ : amplitude f 0 = amplitude v 0 := by
    rw [amplitude_zero, amplitude_zero]
    exact Equiv.sum_comp P v
  rw [hf, map_smul, Pi.smul_apply, smul_eq_mul] at h₀
  have h₁ := (ground_moment ha hb hi).1
  have hc' : c = 1 := mul_right_cancel₀ h₁ (h₀.trans (one_mul _).symm)
  rw [hc', one_smul] at hf
  unfold boundaryAmplitude
  congr 1
  rw [amplitude_apply, amplitude_apply]
  refine Eq.trans ?_ (Equiv.sum_comp P _)
  refine sum_congr rfl fun U _ ↦ ?_
  simp only [pairCharge, chi_add, chi_single]
  exact congrArg (fun z ↦ ((signEquiv (U (π x)) : ℤ) : ℝ) *
    ((signEquiv (U (π y)) : ℤ) : ℝ) * z) (congrFun hf.symm U)

/-- For `a, b > 0`, the normalized amplitude of the ground state at the pair `{x, x + j e_μ}` is the
one at `{0, j e₁}`, for every site `x`, each direction `μ` and every `j`. -/
theorem boundary_pair_axis (ha : 0 < a) (hb : 0 < b)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (x : 𝕍) (μ : Fin 2) (j : ZMod L) :
    boundaryAmplitude ((𝕄).eigenfunction i) (pairCharge x (x + Pi.single μ j)) =
    boundaryAmplitude ((𝕄).eigenfunction i) (pairCharge 0 (Pi.single 0 j)) := by
  have ht := boundary_pair_symm ha hb hi (Equiv.addRight x) (isingPotential_add a x)
    0 (Pi.single μ j)
  simp only [Equiv.coe_addRight, zero_add] at ht
  rw [add_comm] at ht
  rw [ht]
  fin_cases μ
  · rfl
  have hs := boundary_pair_symm ha hb hi swapAxes (isingPotential_swapAxes a)
    0 (Pi.single 0 j)
  have he : swapAxes (Pi.single 0 j) = Pi.single 1 j := by
    ext k
    fin_cases k <;> simp [swapAxes_apply]
  rw [he, show swapAxes (l := L) 0 = 0 by rfl] at hs
  exact hs

end LGT.Ising.Boundary
