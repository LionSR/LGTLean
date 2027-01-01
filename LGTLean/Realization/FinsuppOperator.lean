/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# Diagonal and shift operators on finitely supported wave functions

For a basis type `X` that may be infinite, the finitely supported functions `X →₀ 𝕜` are the
wave functions that are finite combinations of basis states. Two kinds of operators on them
suffice for the link space of an abelian gauge group in the flux basis: diagonal operators,
which multiply the basis state `|x⟩` by `f x`, and shifts, which send `|x⟩` to `|σ x⟩`.

This is the setting in which a link of a `U(1)` gauge theory, with integer flux, is treated
without analysis: every operator is a linear map of `X →₀ 𝕜`, and identities between operators
are checked on basis states.

## Main definitions

* `LGT.diagEnd` — the diagonal operator of a function on the basis.
* `LGT.diagHom` — diagonal operators as a homomorphism from functions.
* `LGT.shiftEnd` — the operator moving basis states along a map of the basis.

## Main results

* `LGT.diagEnd_mul_shiftEnd` — `f ∘ shift = shift ∘ (f ∘ σ)`.
* `LGT.diagEnd_add_one`, `LGT.diagEnd_const_mul` — `f + 1` and `u f` as diagonal operators.
-/

noncomputable section

namespace LGT

variable {𝕜 X : Type*} [CommSemiring 𝕜]

/-- The diagonal operator of a function `f` on the basis: `|x⟩ ↦ f(x) |x⟩`. -/
def diagEnd (f : X → 𝕜) : Module.End 𝕜 (X →₀ 𝕜) where
  toFun ψ := f • ψ
  map_add' ψ φ := smul_add f ψ φ
  map_smul' c ψ := by
    ext x
    simp [Finsupp.coe_pointwise_smul, mul_left_comm]

theorem diagEnd_apply (f : X → 𝕜) (ψ : X →₀ 𝕜) (x : X) : diagEnd f ψ x = f x * ψ x := by
  simp [diagEnd, Finsupp.coe_pointwise_smul]

@[simp]
theorem diagEnd_single (f : X → 𝕜) (x : X) (c : 𝕜) :
    diagEnd f (Finsupp.single x c) = Finsupp.single x (f x * c) := by
  classical
  ext y
  rw [diagEnd_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

variable (𝕜 X) in
/-- Diagonal operators, as a homomorphism from the functions on the basis. -/
def diagHom : (X → 𝕜) →* Module.End 𝕜 (X →₀ 𝕜) where
  toFun := diagEnd
  map_one' := Finsupp.lhom_ext fun x c ↦ by
    simp only [diagEnd_single, Pi.one_apply, one_mul, one_apply_eq_self]
  map_mul' f g := Finsupp.lhom_ext fun x c ↦ by
    simp only [mul_apply_eq_comp, diagEnd_single, Pi.mul_apply, mul_assoc]

@[simp]
theorem diagHom_apply (f : X → 𝕜) : diagHom 𝕜 X f = diagEnd f :=
  rfl

theorem diagEnd_mul (f g : X → 𝕜) : diagEnd f * diagEnd g = diagEnd (f * g) :=
  ((diagHom 𝕜 X).map_mul f g).symm

@[simp]
theorem diagEnd_one : diagEnd (1 : X → 𝕜) = 1 :=
  (diagHom 𝕜 X).map_one

/-- `f + 1` as a diagonal operator is the diagonal operator of `f` plus the identity. -/
theorem diagEnd_add_one (f : X → 𝕜) : diagEnd (fun x ↦ f x + 1) = diagEnd f + 1 :=
  Finsupp.lhom_ext fun x c ↦ by
    simp [add_mul, Finsupp.single_add]

/-- A scalar multiple of a function gives the scalar multiple of its diagonal operator. -/
theorem diagEnd_const_mul (u : 𝕜) (f : X → 𝕜) : diagEnd (fun x ↦ u * f x) = u • diagEnd f :=
  Finsupp.lhom_ext fun x c ↦ by
    rw [LinearMap.smul_apply, diagEnd_single, diagEnd_single, Finsupp.smul_single, smul_eq_mul,
      mul_assoc]

variable (𝕜) in
/-- The operator moving basis states along a map `σ` of the basis: `|x⟩ ↦ |σ x⟩`. -/
def shiftEnd (σ : X → X) : Module.End 𝕜 (X →₀ 𝕜) :=
  Finsupp.lmapDomain 𝕜 𝕜 σ

@[simp]
theorem shiftEnd_single (σ : X → X) (x : X) (c : 𝕜) :
    shiftEnd 𝕜 σ (Finsupp.single x c) = Finsupp.single (σ x) c := by
  simp [shiftEnd, Finsupp.lmapDomain_apply]

theorem shiftEnd_mul (σ τ : X → X) : shiftEnd 𝕜 σ * shiftEnd 𝕜 τ = shiftEnd 𝕜 (σ ∘ τ) :=
  Finsupp.lhom_ext fun x c ↦ by
    simp only [mul_apply_eq_comp, shiftEnd_single, Function.comp_apply]

@[simp]
theorem shiftEnd_id : shiftEnd 𝕜 (id : X → X) = 1 :=
  Finsupp.lhom_ext fun x c ↦ by simp only [shiftEnd_single, id, one_apply_eq_self]

/-- A diagonal operator after a shift is the shift after the diagonal operator of the function
read at the shifted basis state. -/
theorem diagEnd_mul_shiftEnd (f : X → 𝕜) (σ : X → X) :
    diagEnd f * shiftEnd 𝕜 σ = shiftEnd 𝕜 σ * diagEnd (f ∘ σ) :=
  Finsupp.lhom_ext fun x c ↦ by
    simp only [mul_apply_eq_comp, shiftEnd_single, diagEnd_single, Function.comp_apply]

/-- **The parity** `(-1)^{|s|}` of a set of occupied modes, the string element of the Jordan–Wigner
transformation. -/
abbrev parityOp (n : Type*) : Module.End ℂ (Finset n →₀ ℂ) :=
  diagEnd fun s ↦ (-1 : ℂ) ^ s.card

end LGT

end
