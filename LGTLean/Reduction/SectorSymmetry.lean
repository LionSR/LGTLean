/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.SectorPerturbation

/-!
# The ground state of a sector under a symmetry

`LGT.LocalCutoff.IsSectorGroundState.symmetry`: a unitary operator `W` that preserves the sector and
the energies `d`, with `W V' = V W`, maps the ground state for the interaction `V'` to that for `V`,
with the same energy and the same gap.
-/

open ManyBody LGT.FluxTail
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

variable {X : Type*} {P V V' W : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {d : X → ℝ} {ψ : ℓ²(X, ℂ)} {E m : ℝ}

theorem vectorFunctional_conj (W T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (ψ : ℓ²(X, ℂ)) :
    vectorFunctional ψ (W * T * star W) = vectorFunctional (star W ψ) T := by
  rw [vectorFunctional_apply, vectorFunctional_apply]
  change ⟪ψ, W (T (star W ψ))⟫_ℂ = _
  have h1 := ContinuousLinearMap.adjoint_inner_left W (T (star W ψ)) ψ
  rw [← ContinuousLinearMap.star_eq_adjoint] at h1
  exact h1.symm

theorem IsSectorGroundState.symmetry (h : IsSectorGroundState P d V' ψ E m)
    (hW : W ∈ unitary (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) (hP : Commute P W)
    (hd : ∀ φ z : ℓ²(X, ℂ), (∀ x, z x = d x * φ x) → ∀ x, W z x = d x * W φ x)
    (hd' : ∀ φ z : ℓ²(X, ℂ), (∀ x, z x = d x * φ x) → ∀ x, star W z x = d x * star W φ x)
    (hV : W * V' = V * W) : IsSectorGroundState P d V (W ψ) E m := by
  obtain ⟨hW1, hW2⟩ := Unitary.mem_iff.1 hW
  have hw1 : ∀ φ, star W (W φ) = φ := fun φ ↦ DFunLike.congr_fun hW1 φ
  have hw2 : ∀ φ, W (star W φ) = φ := fun φ ↦ DFunLike.congr_fun hW2 φ
  have hv : ∀ φ, W (V' φ) = V (W φ) := fun φ ↦ DFunLike.congr_fun hV φ
  have hv' : ∀ φ, star W (V φ) = V' (star W φ) := fun φ ↦ by
    rw [← hw1 (V' _), hv, hw2]
  have hin : ∀ a b : ℓ²(X, ℂ), ⟪a, star W b⟫_ℂ = ⟪W a, b⟫_ℂ := fun a b ↦ by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_inner_right W a b
  have hin' : ∀ a b : ℓ²(X, ℂ), ⟪star W a, star W b⟫_ℂ = ⟪a, b⟫_ℂ := fun a b ↦ by rw [hin, hw2]
  have hp : ∀ φ, P (W φ) = W (P φ) := fun φ ↦ DFunLike.congr_fun hP.eq φ
  have hp' : ∀ φ, P (star W φ) = star W (P φ) := fun φ ↦ by
    rw [← hw1 (P (star W φ)), ← hp, hw2]
  refine ⟨by rw [hp, h.apply_eq], ?_, fun x ↦ ?_, fun w z hw hψw hz ↦ ?_⟩
  · rw [← h.norm_eq_one]
    exact ContinuousLinearMap.norm_map_of_mem_unitary hW ψ
  · have h1 := hd ψ ((E : ℂ) • ψ - V' ψ) (fun x ↦ by
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← h.eigen,
        add_sub_cancel_right]) x
    rw [map_sub, map_smul, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      hv] at h1
    rw [← h1, sub_add_cancel]
  · have h1 := h.gap (star W w) (star W z) (by rw [hp', hw])
      (by rw [hin]; exact hψw) fun x ↦ by
        have h2 := hd' w (z - V w) (fun x ↦ by
          rw [lp.coeFn_sub, Pi.sub_apply, hz, add_sub_cancel_right]) x
        rw [map_sub, lp.coeFn_sub, Pi.sub_apply, hv'] at h2
        rw [← h2, sub_add_cancel]
    have h2 : ‖star W w‖ = ‖w‖ :=
      ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.star_mem hW) w
    rw [h2, hin'] at h1
    exact h1

end FluxTail

end LGT

end
