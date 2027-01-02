/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SquareSummable
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Weighted permutations on square-summable functions

For a permutation `σ` of a set `X` and a bounded function `c` the operator
`(A ψ)(x) = c(x) ψ(σ x)` is bounded on `ℓ²(X)` (`LGT.FluxTail.hopOp`), and its adjoint is of the
same form. Translations of the electric flux, functions of the flux and the hops and plaquettes of
an abelian gauge theory in the flux basis are of this form. This file mentions no gauge theory.

## Main definitions

* `LGT.FluxTail.hopOp` — the weighted permutation.

## Main results

* `LGT.FluxTail.norm_hopOp_le`, `LGT.FluxTail.adjoint_hopOp`.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace FluxTail

variable {X : Type*}

/-- A bounded function times a square-summable function read along a permutation is
square-summable. -/
theorem memℓp_mul_comp {ψ : X → ℂ} (hψ : Memℓp ψ 2) {c : X → ℂ} {C : ℝ}
    (hc : ∀ x, ‖c x‖ ≤ C) (σ : Equiv.Perm X) : Memℓp (fun x ↦ c x * ψ (σ x)) 2 := by
  rw [memℓp_two_iff] at hψ ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_)
    (((σ.summable_iff (f := fun x ↦ ‖ψ x‖ ^ 2)).2 hψ).mul_left (C ^ 2))
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc x) 2) (by positivity)

/-- The weighted permutation `(A ψ)(x) = c(x) ψ(σ x)` on `ℓ²(X)`, `|c| ≤ C`. -/
def hopOp (c : X → ℂ) {C : ℝ} (hc : ∀ x, ‖c x‖ ≤ C) (σ : Equiv.Perm X) :
    ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨fun x ↦ c x * ψ (σ x), memℓp_mul_comp (lp.memℓp ψ) hc σ⟩
      map_add' := fun ψ χ ↦ lp.ext <| funext fun x ↦ mul_add (c x) (ψ (σ x)) (χ (σ x))
      map_smul' := fun a ψ ↦ lp.ext <| funext fun x ↦ mul_left_comm (c x) a (ψ (σ x)) }
    |C| fun ψ ↦ by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [← tsum_norm_sq, mul_pow, ← tsum_norm_sq, ← σ.tsum_eq (fun x ↦ ‖ψ x‖ ^ 2),
        ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun x ↦ ?_) (summable_norm_sq _)
        (((σ.summable_iff (f := fun x ↦ ‖ψ x‖ ^ 2)).2 (summable_norm_sq ψ)).mul_left _)
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) ((hc x).trans (le_abs_self C)) 2) (by positivity)

@[simp]
theorem hopOp_apply (c : X → ℂ) {C : ℝ} (hc : ∀ x, ‖c x‖ ≤ C) (σ : Equiv.Perm X) (ψ : ℓ²(X, ℂ))
    (x : X) : hopOp c hc σ ψ x = c x * ψ (σ x) :=
  rfl

theorem norm_hopOp_le (c : X → ℂ) {C : ℝ} (hc : ∀ x, ‖c x‖ ≤ C) (σ : Equiv.Perm X) :
    ‖hopOp c hc σ‖ ≤ |C| :=
  LinearMap.mkContinuous_norm_le _ (abs_nonneg C) _

/-- The adjoint of a weighted permutation. -/
theorem adjoint_hopOp (c : X → ℂ) {C : ℝ} (hc : ∀ x, ‖c x‖ ≤ C) (σ : Equiv.Perm X) :
    ContinuousLinearMap.adjoint (hopOp c hc σ) =
      hopOp (fun x ↦ conj (c (σ.symm x))) (C := C) (fun x ↦ by simpa using hc _) σ.symm := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ψ χ ↦ ?_
  have h1 : inner ℂ (hopOp (fun x ↦ conj (c (σ.symm x))) (C := C) (fun x ↦ by simpa using hc _)
      σ.symm ψ) χ = ∑' x, χ x * conj (conj (c (σ.symm x)) * ψ (σ.symm x)) :=
    lp.inner_eq_tsum _ _
  have h2 : inner ℂ ψ (hopOp c hc σ χ) = ∑' x, c x * χ (σ x) * conj (ψ x) :=
    lp.inner_eq_tsum _ _
  rw [h1, h2, ← σ.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  simp only [Equiv.symm_apply_apply, map_mul, Complex.conj_conj]
  ring

end FluxTail

end LGT
