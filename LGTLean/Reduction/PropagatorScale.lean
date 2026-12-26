/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.HeisenbergPicture

/-!
# The unit of energy of the dynamics

The dynamics of `r H` at the time `t` is that of `H` at the time `r t`
(`LGT.propagator_smul`, `LGT.heisenberg_smul`), for `H = d + V` with an arbitrary function `d` and
a bounded self-adjoint operator `V`. The statements mention no gauge theory; the file moves to
QICLean with `LGTLean/Reduction/Propagator.lean`.
-/

open scoped lp

noncomputable section

namespace LGT

open FluxTail UniformTrotter Propagator

variable {X : Type*} {d d' : X → ℝ} {V V' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

theorem phase_const_mul (r t : ℝ) (ψ : ℓ²(X, ℂ)) :
    phase (fun x ↦ r * d x) t ψ = phase d (r * t) ψ :=
  lp.ext (funext fun x ↦ by rw [phase_apply, phase_apply]; congr 4; ring)

/-- **The dynamics of `r H` at the time `t`** is that of `H` at the time `r t`. -/
theorem propagator_smul {r : ℝ} (hd : ∀ x, d' x = r * d x) (hVV : V' = (r : ℂ) • V)
    (hV : IsSelfAdjoint V) (hV' : IsSelfAdjoint V') (t : ℝ) (ψ : ℓ²(X, ℂ)) :
    propagator d' hV' t ψ = propagator d hV (r * t) ψ := by
  obtain rfl : d' = fun x ↦ r * d x := funext hd
  subst hVV
  have h : ∀ t, HasDerivAt (fun t ↦ solution d V ψ (r * t))
      (field (fun x ↦ r * d x) ((r : ℂ) • V) t (solution d V ψ (r * t))) t := fun t ↦ by
    have h1 := (hasDerivAt_solution d V ψ (r * t)).scomp t ((hasDerivAt_id t).const_mul r)
    refine h1.congr_deriv ?_
    rw [field_apply, field_apply, phase_const_mul, phase_const_mul, smul_apply, map_smul, mul_one,
      mul_neg, Complex.coe_smul, smul_comm]
    rfl
  have h1 := congrFun (eq_solution h) t
  simp only [mul_zero, solution_zero] at h1
  rw [propagator_apply, propagator_apply, ← h1, phase_const_mul]

/-- The Heisenberg picture of `r H` at the time `t`. -/
theorem heisenberg_smul {r : ℝ} (hd : ∀ x, d' x = r * d x) (hVV : V' = (r : ℂ) • V)
    (hV : IsSelfAdjoint V) (hV' : IsSelfAdjoint V') (t : ℝ) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    heisenberg d' hV' t A = heisenberg d hV (r * t) A :=
  ContinuousLinearMap.ext fun ψ ↦ by
    rw [heisenberg_apply_apply, heisenberg_apply_apply, propagator_smul hd hVV hV hV',
      propagator_smul hd hVV hV hV', mul_neg]

end LGT

end
