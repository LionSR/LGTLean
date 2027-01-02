/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SymmetricThermal

/-!
# Invariant vectors of a tensor product and operators on a direct sum

Let `X` and `Y` be sets, `U` and `V` unitary operators on `ℓ²(X)` and `ℓ²(Y)`, and let an index set
`Z` be identified with `Y × X`. A vector `Φ ∈ ℓ²(Z)` is the kernel of an operator from `ℓ²(Y)` to
`ℓ²(X)`; let `C_Φ` be this operator as an operator on `ℓ²(X ⊕ Y) = ℓ²(X) ⊕ ℓ²(Y)` that vanishes on
the first summand (`LGT.kernelOp`). Let `V̄ f = conj (V (conj f))` (`LGT.conjOp`). Then `Φ` is
invariant under `V ⊗ U` **if and only if `C_Φ` commutes with `U ⊕ V̄`** (`LGT.partSymmetry U V`). So
the vectors that are invariant under a set of such products are described by operators on
`ℓ²(X ⊕ Y)` with a symmetry. In Lean, `ManyBody.ampliation e U` is the operator `1 ⊗ U` on `ℓ²(Z)`.

## Main results

* `LGT.kernelOp_ampliation`: `C_{(V ⊗ U) Φ} = (U ⊕ V̄) C_Φ (U ⊕ V̄)*`, for all bounded `U` and `V`.
* `LGT.commute_partSymmetry_iff`: the equivalence above.
-/

open ManyBody
open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace LGT

section Conj

variable {X Y Z : Type*}

/-- **The complex conjugate `V̄ f = conj (V (conj f))` of a bounded operator `V` on `ℓ²(Y)`.** -/
def conjOp (V : ℓ²(Y, ℂ) →L[ℂ] ℓ²(Y, ℂ)) : ℓ²(Y, ℂ) →L[ℂ] ℓ²(Y, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ star (V (star f))
      map_add' := fun f g ↦ by rw [star_add, map_add, star_add]
      map_smul' := fun c f ↦ by rw [star_smul, map_smul, star_smul, star_star]; rfl } ‖V‖
    fun f ↦ by
      change ‖star (V (star f))‖ ≤ _
      rw [norm_star]
      exact (V.le_opNorm _).trans_eq (by rw [norm_star])

theorem conjOp_apply (V : ℓ²(Y, ℂ) →L[ℂ] ℓ²(Y, ℂ)) (f : ℓ²(Y, ℂ)) :
    conjOp V f = star (V (star f)) := rfl

theorem conjOp_mul (V W : ℓ²(Y, ℂ) →L[ℂ] ℓ²(Y, ℂ)) : conjOp V * conjOp W = conjOp (V * W) := by
  ext1 f
  rw [mul_apply_eq_comp, conjOp_apply, conjOp_apply, star_star]
  rfl

theorem conjOp_one : conjOp (1 : ℓ²(Y, ℂ) →L[ℂ] ℓ²(Y, ℂ)) = 1 := by
  ext1 f
  exact star_star f

theorem star_conjOp (V : ℓ²(Y, ℂ) →L[ℂ] ℓ²(Y, ℂ)) : star (conjOp V) = conjOp (star V) := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, conjOp_apply,
    conjOp_apply]
  conv_lhs => rw [← star_star f, inner_star_star]
  conv_rhs => rw [← star_star g, inner_star_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

/-- **The operator `U ⊕ V̄` on `ℓ²(X ⊕ Y)`**, where `V̄` is the complex conjugate of `V`. -/
def partSymmetry (U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (V : ℓ²(Y, ℂ) →L[ℂ] ℓ²(Y, ℂ)) :
    ℓ²(X ⊕ Y, ℂ) →L[ℂ] ℓ²(X ⊕ Y, ℂ) :=
  inlL2.toContinuousLinearMap ∘L U ∘L fstL2 + inrL2.toContinuousLinearMap ∘L conjOp V ∘L sndL2

variable (U U' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (V V' : ℓ²(Y, ℂ) →L[ℂ] ℓ²(Y, ℂ))

theorem partSymmetry_apply_inl (f : ℓ²(X ⊕ Y, ℂ)) (x : X) :
    partSymmetry U V f (.inl x) = U (fstL2 f) x := by
  change inlL2 (U (fstL2 f)) (.inl x) + inrL2 (conjOp V (sndL2 f)) (.inl x) = _
  rw [inlL2_apply_inl, inrL2_apply_inl, add_zero]

theorem partSymmetry_apply_inr (f : ℓ²(X ⊕ Y, ℂ)) (y : Y) :
    partSymmetry U V f (.inr y) = conjOp V (sndL2 f) y := by
  change inlL2 (U (fstL2 f)) (.inr y) + inrL2 (conjOp V (sndL2 f)) (.inr y) = _
  rw [inlL2_apply_inr, inrL2_apply_inr, zero_add]

theorem fstL2_partSymmetry (f : ℓ²(X ⊕ Y, ℂ)) : fstL2 (partSymmetry U V f) = U (fstL2 f) := by
  ext x
  rw [fstL2_apply, partSymmetry_apply_inl]

theorem sndL2_partSymmetry (f : ℓ²(X ⊕ Y, ℂ)) :
    sndL2 (partSymmetry U V f) = conjOp V (sndL2 f) := by
  ext y
  rw [sndL2_apply, partSymmetry_apply_inr]

theorem partSymmetry_mul :
    partSymmetry U V * partSymmetry U' V' = partSymmetry (U * U') (V * V') := by
  ext f (x | y)
  · rw [mul_apply_eq_comp, partSymmetry_apply_inl, partSymmetry_apply_inl, fstL2_partSymmetry]
    rfl
  · rw [mul_apply_eq_comp, partSymmetry_apply_inr, partSymmetry_apply_inr, sndL2_partSymmetry,
      ← conjOp_mul]
    rfl

theorem partSymmetry_one : partSymmetry (1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))
    (1 : ℓ²(Y, ℂ) →L[ℂ] ℓ²(Y, ℂ)) = 1 := by
  ext f (x | y)
  · rw [partSymmetry_apply_inl]
    exact fstL2_apply f x
  · rw [partSymmetry_apply_inr, conjOp_one]
    exact sndL2_apply f y

theorem star_partSymmetry : star (partSymmetry U V) = partSymmetry (star U) (star V) := by
  have h1 : ContinuousLinearMap.adjoint (fstL2 (X := X) (Y := Y)) =
      inlL2.toContinuousLinearMap := ContinuousLinearMap.adjoint_adjoint _
  have h2 : ContinuousLinearMap.adjoint (sndL2 (X := X) (Y := Y)) =
      inrL2.toContinuousLinearMap := ContinuousLinearMap.adjoint_adjoint _
  have h3 : ContinuousLinearMap.adjoint (conjOp V) = conjOp (star V) := star_conjOp V
  rw [ContinuousLinearMap.star_eq_adjoint, partSymmetry, map_add]
  simp only [ContinuousLinearMap.adjoint_comp, h1, h2, h3]
  rfl

variable (e : Z ≃ Y × X)

/-- The vector `Φ` is determined by its operator `C_Φ`. -/
theorem kernelOp_injective : Function.Injective (kernelOp e) := fun Φ Φ' h ↦ by
  refine ext_sliceL2 e fun y ↦ ?_
  have h1 := DFunLike.congr_fun h (ketL2 (.inr y))
  rw [kernelOp_ketL2, kernelOp_ketL2] at h1
  exact (inlL2 (X := X) (Y := Y)).injective h1

/-- The operator of the vector `(V ⊗ U) Φ` is `(U ⊕ V̄) C_Φ (U* ⊕ conj V*)`. -/
theorem kernelOp_ampliation (Φ : ℓ²(Z, ℂ)) :
    kernelOp e (ampliation e U (ampliation (e.trans (Equiv.prodComm Y X)) V Φ)) =
      partSymmetry U V * kernelOp e Φ * partSymmetry (star U) (star V) := by
  set e' := e.trans (Equiv.prodComm Y X)
  have h0 : ∀ (S : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (T : ℓ²(Z, ℂ)) f x,
      kernelOp e (ampliation e S T) f (.inl x) = S (fstL2 (kernelOp e T f)) x := by
    intro S T f x
    have h1 : kernelOp e (ampliation e S T) = partSymmetry S 0 * kernelOp e T := by
      refine ext_ketL2 fun z ↦ ?_
      rcases z with x | y
      · rw [mul_apply_eq_comp, kernelOp_ketL2_inl, kernelOp_ketL2_inl, map_zero]
      · rw [mul_apply_eq_comp, kernelOp_ketL2, kernelOp_ketL2, sliceL2_ampliation]
        ext (x | y')
        · rw [partSymmetry_apply_inl, inlL2_apply_inl]
          rw [show fstL2 (inlL2 (Y := Y) (sliceL2 e y T)) = sliceL2 e y T from
            adjoint_isometry_apply_self (inlL2 (X := X) (Y := Y)) _]
        · rw [partSymmetry_apply_inr, inlL2_apply_inr]
          exact (star_zero ℂ).symm
    rw [h1, mul_apply_eq_comp, partSymmetry_apply_inl]
  have h2 : ∀ f x, kernelOp e (ampliation e' V Φ) f (.inl x) =
      kernelOp e Φ (partSymmetry (star U) (star V) f) (.inl x) := fun f x ↦ by
    rw [kernelOp_apply_inl, kernelOp_apply_inl, sliceL2_ampliation, sndL2_partSymmetry,
      ← star_conjOp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      conjOp_apply, star_star]
  ext f (x | y)
  · have h4 : fstL2 (kernelOp e (ampliation e' V Φ) f) =
        fstL2 (kernelOp e Φ (partSymmetry (star U) (star V) f)) :=
      lp.ext (funext fun x' ↦ by rw [fstL2_apply, fstL2_apply, h2])
    rw [h0, mul_apply_eq_comp, mul_apply_eq_comp, partSymmetry_apply_inl, h4]
  · rw [kernelOp_apply_inr, mul_apply_eq_comp, mul_apply_eq_comp, partSymmetry_apply_inr]
    have h3 : sndL2 (kernelOp e Φ (partSymmetry (star U) (star V) f)) = 0 := by
      ext y'
      rw [sndL2_apply, kernelOp_apply_inr]
      rfl
    rw [h3, map_zero]
    rfl

variable {U V} in
/-- **For unitary `U` and `V`, the vector `Φ` is invariant under `V ⊗ U` if and only if its operator
`C_Φ` commutes with `U ⊕ V̄`.** -/
theorem commute_partSymmetry_iff (hU : U ∈ unitary (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)))
    (hV : V ∈ unitary (ℓ²(Y, ℂ) →L[ℂ] ℓ²(Y, ℂ))) (Φ : ℓ²(Z, ℂ)) :
    Commute (partSymmetry U V) (kernelOp e Φ) ↔
      ampliation e U (ampliation (e.trans (Equiv.prodComm Y X)) V Φ) = Φ := by
  have h1 : partSymmetry U V * partSymmetry (star U) (star V) = 1 := by
    rw [partSymmetry_mul, Unitary.mul_star_self_of_mem hU, Unitary.mul_star_self_of_mem hV,
      partSymmetry_one]
  have h2 : partSymmetry (star U) (star V) * partSymmetry U V = 1 := by
    rw [partSymmetry_mul, Unitary.star_mul_self_of_mem hU, Unitary.star_mul_self_of_mem hV,
      partSymmetry_one]
  rw [← (kernelOp_injective e).eq_iff, kernelOp_ampliation]
  refine ⟨fun h ↦ by rw [h.eq, mul_assoc, h1, mul_one], fun h ↦ ?_⟩
  have h3 := congrArg (· * partSymmetry U V) h
  simp only [mul_assoc, h2, mul_one] at h3
  exact h3

end Conj

end LGT

end
