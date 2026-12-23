/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Matter
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Static charges

A static charge in a representation `Q : G →* Matrix k k ℂ` is a matter site whose space is
`ℂ^k`, on which the gauge group acts by `Q`, with vanishing multiplets: no matter operator of the
Hamiltonian moves the charge. Gauss's law at a vertex carrying it requires the flux at the vertex
to combine with `Q` into an invariant. This is the external charge of the strong-coupling
analysis of Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1131–1157 (static charges in a
representation `r` at the ends of a flux tube).

It is used for the charges of `S₃` (`LGTLean/Examples/S3Screening.lean`) and the adjoint charges
of `SU(2)` (`LGTLean/Examples/SU2AdjointScreening.lean`).

## Main definitions

* `LGT.Matter.static` — a static charge in a representation `Q`.
* `LGT.Matter.withStatic` — matter together with a static charge at the same vertex.

## Main results

* `LGT.Matter.static_charge_apply` — the gauge group acts by the representation matrices.
* `LGT.Matter.rTensor_mem_invariants_withStatic` — the invariant operators of the matter remain
  invariant in the presence of a static charge.
-/

open Matrix
open scoped TensorProduct

namespace LGT

/-- **A static charge**: the matter space `ℂ^k` on which the gauge group acts by a representation
`Q`, with vanishing multiplets, so that no matter operator moves the charge. Source:
arXiv:1503.02312v2, lines 1131–1135 (static charges in the representation `r`). -/
def Matter.static {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    (Dj : G →* Matrix n n ℂ) {k : Type*} [Fintype k] [DecidableEq k] (Q : G →* Matrix k k ℂ) :
    Matter Dj (Module.End ℂ (k → ℂ)) where
  charge := ((Matrix.toLinAlgEquiv' : Matrix k k ℂ ≃ₐ[ℂ] Module.End ℂ (k → ℂ)).toRingEquiv
    |>.toMonoidHom.comp Q).toHomUnits
  ψ := 0
  ψdag := 0
  charge_ψdag g := by
    ext a
    simp
  charge_ψ g := by
    ext a
    simp

/-- A static charge acts on `ℂ^k` by its representation matrix. -/
theorem Matter.static_charge_apply {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    (Dj : G →* Matrix n n ℂ) {k : Type*} [Fintype k] [DecidableEq k] (Q : G →* Matrix k k ℂ)
    (g : G) (w : k → ℂ) :
    ((Matter.static Dj Q).charge g : Module.End ℂ (k → ℂ)) w = Matrix.mulVec (Q g) w :=
  rfl

/-! ### Matter together with a static charge -/

namespace Matter

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜} {F W : Type*} [AddCommGroup F] [Module 𝕜 F] [AddCommGroup W]
  [Module 𝕜 W]

/-- **Matter with a static charge** `R`: the space `F ⊗ W` with the action `Θ_g ⊗ R(g)`, the matter
operators acting on the first factor. Source: arXiv:1805.05190, lines 180–190 and 347–350, for
charges of spin `1/2`. -/
def withStatic (m : Matter D (Module.End 𝕜 F)) (R : G →* Module.End 𝕜 W) :
    Matter D (Module.End 𝕜 (F ⊗[𝕜] W)) where
  charge := MonoidHom.toHomUnits
    { toFun g := TensorProduct.map (m.charge g : Module.End 𝕜 F) (R g)
      map_one' := by
        rw [map_one, map_one, Units.val_one]
        exact TensorProduct.map_one
      map_mul' g h := by
        rw [map_mul, map_mul, Units.val_mul]
        exact TensorProduct.map_mul _ _ _ _ }
  ψ a := (m.ψ a).rTensor W
  ψdag a := (m.ψdag a).rTensor W
  charge_ψdag g := by
    funext a
    refine conjAlgEquiv_eq_of_mul_eq (𝕜 := 𝕜) ?_
    have h : (m.charge g : Module.End 𝕜 F) * m.ψdag a =
        (m.ψdag ᵥ* liftMatrix _ (D g)) a * m.charge g := by
      rw [← m.charge_ψdag g, Function.comp_apply, conjAlgEquiv_apply, Units.inv_mul_cancel_right]
    rw [MonoidHom.coe_toHomUnits]
    refine TensorProduct.ext' fun x w ↦ ?_
    have h' := LinearMap.congr_fun h x
    simp only [vecMul, dotProduct, liftMatrix_apply, LinearMap.sum_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply, map_smul] at h' ⊢
    simp [h', TensorProduct.sum_tmul, TensorProduct.smul_tmul']
  charge_ψ g := by
    funext a
    refine conjAlgEquiv_eq_of_mul_eq (𝕜 := 𝕜) ?_
    have h : (m.charge g : Module.End 𝕜 F) * m.ψ a =
        (liftMatrix _ (D g⁻¹) *ᵥ m.ψ) a * m.charge g := by
      rw [← m.charge_ψ g, Function.comp_apply, conjAlgEquiv_apply, Units.inv_mul_cancel_right]
    rw [MonoidHom.coe_toHomUnits]
    refine TensorProduct.ext' fun x w ↦ ?_
    have h' := LinearMap.congr_fun h x
    simp only [mulVec, dotProduct, liftMatrix_apply, LinearMap.sum_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply] at h' ⊢
    simp [h', TensorProduct.sum_tmul, TensorProduct.smul_tmul']

variable (m : Matter D (Module.End 𝕜 F)) (R : G →* Module.End 𝕜 W)

theorem coe_charge_withStatic (g : G) :
    ((m.withStatic R).charge g : Module.End 𝕜 (F ⊗[𝕜] W)) =
      TensorProduct.map (m.charge g : Module.End 𝕜 F) (R g) :=
  rfl

/-- An invariant operator of the matter is invariant in the presence of the static charge. -/
theorem rTensor_mem_invariants_withStatic {K : Module.End 𝕜 F} (hK : K ∈ m.invariants) :
    K.rTensor W ∈ (m.withStatic R).invariants := by
  refine (mem_invariants_iff _).2 fun g ↦ ?_
  have h := (m.mem_invariants_iff.1 hK g).eq
  refine TensorProduct.ext' fun x w ↦ ?_
  have h' := LinearMap.congr_fun h x
  simp only [Module.End.mul_apply] at h' ⊢
  simp [coe_charge_withStatic, h']

end Matter

end LGT
