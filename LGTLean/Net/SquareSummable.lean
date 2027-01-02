/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BasisInner
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The Hilbert space completion of a space with a basis

A vector space with a basis `b` indexed by `X`, of any size, maps to the Hilbert space `ℓ²(X, ℂ)`
of square-summable functions by the coefficients (`LGT.toL2`): injectively, with dense range, and
isometrically for the inner product `ManyBody.basisInner b` in which `b` is orthonormal.

This file mentions no gauge theory and belongs in QICLean, together with
`LGTLean/Net/BasisInner.lean`.

## Main definitions

* `LGT.toL2` — the vector of `ℓ²(X, ℂ)` with the coefficients of a vector in a basis.

## Main results

* `LGT.inner_toL2`, `LGT.toL2_injective`, `LGT.denseRange_toL2`.
-/

open Function
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

/-- A finitely supported function is square summable. -/
theorem memℓp_two_of_finite {X : Type*} {f : X → ℂ} (h : (support f).Finite) :
    Memℓp f 2 :=
  (memℓp_zero h).of_exponent_ge (by simp)

/-! ### Norms of square-summable functions -/

namespace FluxTail

variable {X : Type*}

/-- The square of the norm of `ψ ∈ ℓ²(X)` is the sum of `‖ψ x‖²`. -/
theorem hasSum_norm_sq (ψ : ℓ²(X, ℂ)) : HasSum (fun x ↦ ‖ψ x‖ ^ 2) (‖ψ‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) ψ
  simpa using h

theorem summable_norm_sq (ψ : ℓ²(X, ℂ)) : Summable fun x ↦ ‖ψ x‖ ^ 2 :=
  (hasSum_norm_sq ψ).summable

theorem tsum_norm_sq (ψ : ℓ²(X, ℂ)) : ∑' x, ‖ψ x‖ ^ 2 = ‖ψ‖ ^ 2 :=
  (hasSum_norm_sq ψ).tsum_eq

/-- A function is square summable when the squares of its values are summable. -/
theorem memℓp_two_iff {f : X → ℂ} : Memℓp f 2 ↔ Summable fun x ↦ ‖f x‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp

end FluxTail

end LGT

namespace ManyBody

variable {κ : Type*}

/-- The comparison of norms from a comparison of the values at every index. -/
theorem norm_le_norm_of_apply_le {x y : ℓ²(κ, ℂ)} (h : ∀ k, ‖x k‖ ≤ ‖y k‖) : ‖x‖ ≤ ‖y‖ := by
  refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) fun s ↦ ?_
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (lp.sum_rpow_le_norm_rpow (by norm_num) y s)
  have := h k
  gcongr

end ManyBody

namespace LGT

/-! ### Vectors given by finitely many coefficients -/

section ToL2

variable {X M : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis X ℂ M)

/-- **The square-summable function of the coefficients** of a vector in a basis `b` of any size. -/
def toL2 : M →ₗ[ℂ] ℓ²(X, ℂ) where
  toFun u := ⟨fun x ↦ b.repr u x, memℓp_two_of_finite (by
    rw [Finsupp.fun_support_eq]
    exact Finset.finite_toSet _)⟩
  map_add' u v := lp.ext (funext fun x ↦ by
    simp only [map_add, Finsupp.add_apply, lp.coeFn_add]
    rfl)
  map_smul' c u := lp.ext (funext fun x ↦ by simp)

@[simp]
theorem toL2_apply (u : M) (x : X) : toL2 b u x = b.repr u x :=
  rfl

theorem toL2_injective : Injective (toL2 b) := fun _ _ h ↦
  b.repr.injective (Finsupp.ext fun x ↦ congrFun (congrArg (fun ψ : ℓ²(X, ℂ) ↦ ⇑ψ) h) x)

/-- **The coefficients preserve the inner product** in which the basis is orthonormal. -/
theorem inner_toL2 (u v : M) : ⟪toL2 b u, toL2 b v⟫_ℂ = ManyBody.basisInner b u v := by
  rw [lp.inner_eq_tsum, ManyBody.basisInner_eq_sum b subset_rfl, tsum_eq_sum]
  · exact Finset.sum_congr rfl fun x _ ↦ by simp [mul_comm]
  · intro x hx
    rw [Finsupp.notMem_support_iff] at hx
    simp [hx]

/-- **The vectors with finitely many coefficients are dense** in `ℓ²(X, ℂ)`: the Hilbert space is
the completion of the space with the basis `b`. -/
theorem denseRange_toL2 : DenseRange (toL2 b) := by
  classical
  have h : (⊤ : Submodule ℂ ℓ²(X, ℂ)) ≤ (LinearMap.range (toL2 b)).topologicalClosure := by
    rw [← (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ ℓ²(X, ℂ))).dense_span]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨x, rfl⟩
    refine ⟨b x, ?_⟩
    rw [← HilbertBasis.repr_symm_single]
    refine lp.ext (funext fun y ↦ ?_)
    rw [toL2_apply, b.repr_self, Finsupp.single_apply]
    exact (if_congr eq_comm rfl rfl).trans (Pi.single_apply x (1 : ℂ) y).symm
  exact fun ψ ↦ h (Submodule.mem_top (x := ψ))

end ToL2

end LGT

end
