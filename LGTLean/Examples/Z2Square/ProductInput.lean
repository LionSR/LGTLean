/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.CommutingLayers

/-!
# Product states with unnormalized factors

A product state of the links of the `L × L` torus is a state whose wave function is
`g ↦ Π_e ω_e(g_e)` with unit vectors `ω_e ∈ ℂ²` (`LGT.Z2.IsProductState`). We show that it
suffices to know that the whole product has norm one: the factors can then be normalized. More
generally a vector of norm one that arises from a product vector by a matrix on each link and
multiplication with a scalar is a product state.

## Main results

* `LGT.Z2.product_of_unit_norm`, `LGT.Z2.product_of_onsite`.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT.Z2

open GroupElement AbelianDuality AbelianFields

variable {L : ℕ} [NeZero L] {κ b J h C c g M : ℝ} {t d n s : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ
local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → ℤˣ)
local notation "𝓜" => Matrix (TorusLink L L → ℤˣ) (TorusLink L L → ℤˣ) ℂ

/-- A state of norm one whose wave function is a product `Π_e p_e(g_e)` is a product state of unit
vectors. -/
theorem product_of_unit_norm {Ω : 𝓗} (p : ℰ → ℤˣ → ℂ)
    (hp : linkFun Ω = fun y ↦ ∏ e, p e (y e)) (hΩ : ‖(WithLp.toLp 2 (linkFun Ω) : 𝓚)‖ = 1) :
    IsProductState Ω := by
  let w (e : ℰ) : EuclideanSpace ℂ ℤˣ := WithLp.toLp 2 (p e)
  have h1 : ∏ e, ‖w e‖ = 1 := by
    rw [← QuantumCircuit.norm_toLp_productVector]
    rw [hp] at hΩ
    exact hΩ
  have h2 (e : ℰ) : ‖w e‖ ≠ 0 := by
    intro h
    exact one_ne_zero (h1.symm.trans (prod_eq_zero (mem_univ e) h))
  let u (e : ℰ) := (‖w e‖ : ℂ)⁻¹ • w e
  have hu (e : ℰ) : ‖u e‖ = 1 := by
    unfold u
    rw [ norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg
      (norm_nonneg _), inv_mul_cancel₀ (h2 e)]
  refine ⟨fun e a ↦ u e a, fun e ↦ ?_, fun y ↦ ?_⟩
  · have he := congrArg (· ^ 2) (hu e)
    rwa [EuclideanSpace.norm_sq_eq, show (univ : Finset ℤˣ) = {1, -1} from rfl,
      sum_pair (by decide : (1 : ℤˣ) ≠ -1), one_pow] at he
  · simp only [u, PiLp.smul_apply, smul_eq_mul, prod_mul_distrib, prod_inv_distrib,
      ← Complex.ofReal_prod, h1, Complex.ofReal_one, inv_one, one_mul]
    exact congrFun hp y

/-- A state of norm one whose wave function is a scalar times the image of a product
`Π_e p_e(g_e)` under a product of `2 × 2` matrices on the links is a product state of unit
vectors. -/
theorem product_of_onsite {Ω : 𝓗} {u : ℰ → Matrix ℤˣ ℤˣ ℂ} {μ : ℂ}
    (p : ℰ → ℤˣ → ℂ)
    (hp : linkFun Ω = μ • (piKronecker u *ᵥ fun y ↦ ∏ e, p e (y e)))
    (hΩ : ‖(WithLp.toLp 2 (linkFun Ω) : 𝓚)‖ = 1) : IsProductState Ω := by
  let o : ℰ := ((0, 0), false)
  refine product_of_unit_norm (fun e a ↦ (if o = e then μ else 1) * (u e *ᵥ p e) a) ?_ hΩ
  rw [hp, piKronecker_mulVec_prod]
  funext y
  rw [prod_mul_distrib]
  simp

end LGT.Z2

end
