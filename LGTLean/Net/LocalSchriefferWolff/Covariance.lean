/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.Iteration

/-!
# Covariance of the local Schrieffer–Wolff recursion

Let `φ : A → A'` be a continuous homomorphism of Banach algebras that carries the maps `𝒟`, `𝒮` of
a local splitting of `A` to those of a local splitting of `A'`. Then it carries every term of the
recursion for `H` to that of the recursion for `φ(H)`
(`ManyBody.LocalSplitting.map_diagPot`, `ManyBody.LocalSplitting.map_offDiagPot`,
`ManyBody.LocalSplitting.map_rotationOn`).

In particular, if `φ` and `ψ` are two such homomorphisms and `φ(H_Z) = ψ(H_Z)` for all `Z`, then
`φ` and `ψ` agree on every term of the effective Hamiltonian
(`ManyBody.LocalSplitting.map_diagPot_eq_of_map_eq`): every symmetry of the perturbation that is
compatible with the splitting is a symmetry of the effective Hamiltonian, *term by term*. For a
drive with `H(t + τ) = β(H(t))` one takes the translation by `τ` and `β` for the two homomorphisms.

The set of sites is arbitrary, the bounds of the splittings are not used, and the two nets may
differ.

This file mentions no gauge theory and belongs in QICLean.
-/

open Finset

namespace ManyBody

open Potential

variable {V : Type*} [DecidableEq V] {A A' : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [NormedRing A'] [NormedAlgebra ℂ A'] (φ : A →ₐ[ℂ] A')

namespace Potential

variable (Q Φ : Finset V → A)

theorem map_adPot (Z : Finset V) :
    φ (adPot Q Φ Z) = adPot (fun Z ↦ φ (Q Z)) (fun Z ↦ φ (Φ Z)) Z := by
  simp only [adPot, map_sum, Ring.lie_def, map_sub, map_mul]

theorem map_iterate_adPot (m : ℕ) (Z : Finset V) : φ ((adPot Q)^[m] Φ Z) =
    (adPot fun Z ↦ φ (Q Z))^[m] (fun Z ↦ φ (Φ Z)) Z := by
  induction m generalizing Z with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_adPot]
    simp only [ih]

/-- A continuous homomorphism carries a series of nested commutators of potentials to that of the
images. -/
theorem map_adSeries [CompleteSpace A] [CompleteSpace A'] (hφ : Continuous φ) {a : ℕ → ℝ}
    (ha : ∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹) (Z : Finset V) :
    φ (adSeries a Q Φ Z) = adSeries a (fun Z ↦ φ (Q Z)) (fun Z ↦ φ (Φ Z)) Z := by
  have h1 := (hasSum_adSeries_apply ha Q Φ Z).map φ hφ
  refine h1.unique ((hasSum_adSeries_apply ha _ _ Z).congr_fun fun m ↦ ?_)
  rw [Function.comp_apply, ← Complex.coe_smul, map_smul, map_iterate_adPot, Complex.coe_smul]

end Potential

namespace LocalSplitting

variable [CompleteSpace A] [CompleteSpace A'] {φ} {𝔄 : LocalNet ℂ V A} {𝔄' : LocalNet ℂ V A'}
  {c M c' M' : ℝ} {C : LocalSplitting 𝔄 c M} {C' : LocalSplitting 𝔄' c' M'}
  (hφ : Continuous φ) (hd : ∀ Z X, φ (C.diag Z X) = C'.diag Z (φ X))
  (hp : ∀ Z X, φ (C.prim Z X) = C'.prim Z (φ X)) (lam : ℝ) (H : Finset V → A) (n : ℕ)
include hφ hd hp

omit hd in
theorem map_newTerms (D Ψ : Finset V → A) (Z : Finset V) : φ (C.newTerms lam D Ψ Z) =
    C'.newTerms lam (fun Z ↦ φ (D Z)) (fun Z ↦ φ (Ψ Z)) Z := by
  have hg : (fun Z ↦ φ (C.gen lam Ψ Z)) = C'.gen lam fun Z ↦ φ (Ψ Z) := funext fun Z ↦ by
    rw [gen, gen, ← Complex.coe_smul, map_smul, hp, Complex.coe_smul]
  rw [newTerms, newTerms, Pi.add_apply, Pi.add_apply, Pi.sub_apply, Pi.sub_apply, map_add, map_sub,
    conjPot, conjPot, map_adSeries φ _ _ hφ abs_inv_factorial_le,
    map_adSeries φ _ _ hφ abs_gapCoeff_le, hg]

theorem map_pairPot :
    (∀ Z, φ (C.diagPot lam H n Z) = C'.diagPot lam (fun Z ↦ φ (H Z)) n Z) ∧
      ∀ Z, φ (C.offDiagPot lam H n Z) = C'.offDiagPot lam (fun Z ↦ φ (H Z)) n Z := by
  induction n with
  | zero => exact ⟨fun Z ↦ hd Z _, fun Z ↦ by rw [offDiagPot_zero, offDiagPot_zero, map_sub, hd]⟩
  | succ n ih =>
    have hW : ∀ Z, φ (C.newTerms lam (C.diagPot lam H n) (C.offDiagPot lam H n) Z) =
        C'.newTerms lam (C'.diagPot lam (fun Z ↦ φ (H Z)) n)
          (C'.offDiagPot lam (fun Z ↦ φ (H Z)) n) Z := fun Z ↦ by
      rw [map_newTerms hφ hp]
      simp only [ih.1, ih.2]
    exact ⟨fun Z ↦ by rw [diagPot_succ, diagPot_succ, Pi.add_apply, Pi.add_apply, map_add, ih.1, hd,
        hW], fun Z ↦ by simp only [offDiagPot_succ, map_sub, hd, hW]⟩

/-- **The effective Hamiltonian is covariant**, term by term. -/
theorem map_diagPot (Z : Finset V) :
    φ (C.diagPot lam H n Z) = C'.diagPot lam (fun Z ↦ φ (H Z)) n Z :=
  (map_pairPot hφ hd hp lam H n).1 Z

/-- **The remainder is covariant**, term by term. -/
theorem map_offDiagPot (Z : Finset V) :
    φ (C.offDiagPot lam H n Z) = C'.offDiagPot lam (fun Z ↦ φ (H Z)) n Z :=
  (map_pairPot hφ hd hp lam H n).2 Z

/-- **The transformation is covariant**, in every finite region. -/
theorem map_rotationOn (Λ : Finset V) :
    φ (C.rotationOn lam H Λ n) = C'.rotationOn lam (fun Z ↦ φ (H Z)) Λ n := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  let _ : NormedAlgebra ℚ A' := NormedAlgebra.restrictScalars ℚ ℂ A'
  induction n with
  | zero => exact map_one φ
  | succ n ih =>
    have h : φ (totalOn Λ (C.genPot lam H n)) =
        totalOn Λ (C'.genPot lam (fun Z ↦ φ (H Z)) n) := by
      rw [totalOn, map_sum]
      refine sum_congr rfl fun Z _ ↦ ?_
      rw [genPot, genPot, gen, gen, ← Complex.coe_smul, map_smul, hp,
        map_offDiagPot hφ hd hp, Complex.coe_smul]
    rw [rotationOn, rotationOn, map_mul, ih, NormedSpace.map_exp φ hφ, h]

/-- **Symmetries of the effective Hamiltonian**: two homomorphisms that are compatible with the
splittings and agree on the terms of `H` agree on the terms of the effective Hamiltonian. -/
theorem map_diagPot_eq_of_map_eq {ψ : A →ₐ[ℂ] A'} (hψ : Continuous ψ)
    (hd' : ∀ Z X, ψ (C.diag Z X) = C'.diag Z (ψ X)) (hp' : ∀ Z X, ψ (C.prim Z X) = C'.prim Z (ψ X))
    {H : Finset V → A} (h : ∀ Z, φ (H Z) = ψ (H Z)) (Z : Finset V) :
    φ (C.diagPot lam H n Z) = ψ (C.diagPot lam H n Z) := by
  rw [map_diagPot hφ hd hp, map_diagPot hψ hd' hp']
  simp only [h]

/-- Two homomorphisms that are compatible with the splittings and agree on the terms of `H` agree
on the terms of the remainder. -/
theorem map_offDiagPot_eq_of_map_eq {ψ : A →ₐ[ℂ] A'} (hψ : Continuous ψ)
    (hd' : ∀ Z X, ψ (C.diag Z X) = C'.diag Z (ψ X)) (hp' : ∀ Z X, ψ (C.prim Z X) = C'.prim Z (ψ X))
    {H : Finset V → A} (h : ∀ Z, φ (H Z) = ψ (H Z)) (Z : Finset V) :
    φ (C.offDiagPot lam H n Z) = ψ (C.offDiagPot lam H n Z) := by
  rw [map_offDiagPot hφ hd hp, map_offDiagPot hψ hd' hp']
  simp only [h]

/-- Two homomorphisms that are compatible with the splittings and agree on the terms of `H` agree
on the transformation. -/
theorem map_rotationOn_eq_of_map_eq {ψ : A →ₐ[ℂ] A'} (hψ : Continuous ψ)
    (hd' : ∀ Z X, ψ (C.diag Z X) = C'.diag Z (ψ X)) (hp' : ∀ Z X, ψ (C.prim Z X) = C'.prim Z (ψ X))
    {H : Finset V → A} (h : ∀ Z, φ (H Z) = ψ (H Z)) (Λ : Finset V) :
    φ (C.rotationOn lam H Λ n) = ψ (C.rotationOn lam H Λ n) := by
  rw [map_rotationOn hφ hd hp, map_rotationOn hψ hd' hp']
  simp only [h]

end LocalSplitting

end ManyBody
