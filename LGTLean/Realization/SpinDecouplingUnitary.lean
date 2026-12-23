/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AdjointPair
import LGTLean.Realization.SpinDecoupling
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# The transformations that decouple two spins are unitary

Let two spins `1/2` in a system with an action of `SU(2)` (`LGT.TwoSpins`) act on a space with an
orthonormal basis, the matrices of the spins with their adjoints and the rotations `U(g)` and the
square root `N` of `U(-1)` by isometries. Then the operators `P_a` are self-adjoint, and the
transformations `V₁`, `V₂` and `V₂ V₁` preserve the inner product
(`LGT.TwoSpins.basisInner_V₁`, `LGT.TwoSpins.basisInner_V₂`,
`LGT.TwoSpins.basisInner_decoupling`).

Source: arXiv:1805.05190v2, Section "Decoupling the static charges", lines 347–444, where `V₁` and
`V₂` are called unitary.
-/

open Matrix Complex SpinCover ManyBody

noncomputable section

namespace LGT

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

/-- An isometry with a right inverse has it as its adjoint. -/
theorem isAdjointPair_of_isometry {A A' : Module.End ℂ M}
    (hA : ∀ u v, basisInner b (A u) (A v) = basisInner b u v) (h : A * A' = 1) :
    IsAdjointPair b A A' := fun u v ↦ by
  rw [← hA u, ← Module.End.mul_apply, h, Module.End.one_apply]

/-- **The transformation `(1 + J)/√2` is unitary** for an anti-self-adjoint `J` with `J² = -1`. -/
theorem basisInner_halfTurn {J : Module.End ℂ M} (hJ : J * J = -1) (h : IsAdjointPair b J (-J))
    (u v : M) : basisInner b ((halfTurn J hJ : Module.End ℂ M) u)
      ((halfTurn J hJ : Module.End ℂ M) v) = basisInner b u v := by
  have h1 : star ((Real.sqrt 2 : ℂ))⁻¹ = ((Real.sqrt 2 : ℂ))⁻¹ := by
    rw [star_inv₀, RCLike.star_def, Complex.conj_ofReal]
  have h2 : IsAdjointPair b (halfTurn J hJ : Module.End ℂ M)
      ((halfTurn J hJ)⁻¹ : (Module.End ℂ M)ˣ) := fun x y ↦ by
    change basisInner b (((Real.sqrt 2 : ℂ))⁻¹ • (x + J x)) y =
      basisInner b x (((Real.sqrt 2 : ℂ))⁻¹ • (y - J y))
    rw [map_smulₛₗ, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, h, map_sub,
      LinearMap.neg_apply, map_neg, starRingEnd_apply, h1, sub_eq_add_neg]
  rw [h2, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]

theorem isHermitian_pauli (a : Fin 3) : Matrix.IsHermitian (pauli a) := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli]

namespace TwoSpins

variable (S : TwoSpins (Module.End ℂ M))
  (hU : ∀ g u v, basisInner b (S.U g u) (S.U g v) = basisInner b u v)
  (hN : ∀ u v, basisInner b (S.N u) (S.N v) = basisInner b u v)
  (h₁ : ∀ a, IsAdjointPair b (S.σ₁ a) (S.σ₁ aᴴ)) (h₂ : ∀ a, IsAdjointPair b (S.σ₂ a) (S.σ₂ aᴴ))

include hU hN h₁ h₂

/-- **The operators `P_a` are self-adjoint.** -/
theorem isAdjointPair_parity (a : Fin 3) : IsAdjointPair b (S.parity a) (S.parity a) := by
  have hσ : ∀ (σ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Module.End ℂ M)
      (_ : ∀ a, IsAdjointPair b (σ a) (σ aᴴ)) (g : specialUnitaryGroup (Fin 2) ℂ) (u v : M),
      basisInner b (σ g u) (σ g v) = basisInner b u v := fun σ hσ g u v ↦ by
    rw [hσ, ← Module.End.mul_apply, ← map_mul, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 g.2).1, map_one,
      Module.End.one_apply]
  refine isAdjointPair_of_isometry (fun u v ↦ ?_) (S.parity_mul_self a)
  rw [parity, rest]
  simp only [Module.End.mul_apply]
  rw [hN, hσ _ h₁, hσ _ h₂, hU]

omit hU hN h₁ h₂ in
private theorem isAdjointPair_neg_I_smul {B : Module.End ℂ M} (h : IsAdjointPair b B B) :
    IsAdjointPair b (-I • B) (-(-I • B)) := fun u v ↦ by
  rw [LinearMap.smul_apply, map_smulₛₗ, LinearMap.smul_apply, h, LinearMap.neg_apply,
    LinearMap.smul_apply, ← neg_smul, map_smul]
  simp

/-- **The transformation `V₁` is unitary.** Source: arXiv:1805.05190v2, lines 370–373. -/
theorem basisInner_V₁ (u v : M) :
    basisInner b ((S.V₁ : Module.End ℂ M) u) ((S.V₁ : Module.End ℂ M) v) = basisInner b u v := by
  refine basisInner_halfTurn _ (isAdjointPair_neg_I_smul ?_) u v
  have h1 := h₁ (pauli 1)
  have h2 := h₂ (pauli 2)
  rw [(isHermitian_pauli _).eq] at h1 h2
  have h := (h1.mul h2).mul (S.isAdjointPair_parity hU hN h₁ h₂ 2)
  rwa [(S.commute_σ _ _).symm.eq,
    ((S.commute_parity_σ₁ 2 _).mul_right (S.commute_parity_σ₂ 2 _)).eq] at h

/-- **The transformation `V₂` is unitary.** Source: arXiv:1805.05190v2, lines 408–411. -/
theorem basisInner_V₂ (u v : M) :
    basisInner b ((S.V₂ : Module.End ℂ M) u) ((S.V₂ : Module.End ℂ M) v) = basisInner b u v := by
  refine basisInner_halfTurn _ (isAdjointPair_neg_I_smul ?_) u v
  have h1 := h₂ (pauli 1)
  rw [(isHermitian_pauli _).eq] at h1
  have h := h1.mul (S.isAdjointPair_parity hU hN h₁ h₂ 0)
  rwa [(S.commute_parity_σ₂ 0 _).eq] at h

/-- **The transformation `V₂ V₁` that decouples the two spins is unitary.** -/
theorem basisInner_decoupling (u v : M) :
    basisInner b ((S.decoupling : Module.End ℂ M) u) ((S.decoupling : Module.End ℂ M) v) =
      basisInner b u v :=
  (S.basisInner_V₂ hU hN h₁ h₂ _ _).trans (S.basisInner_V₁ hU hN h₁ h₂ u v)

end TwoSpins

end LGT

end
