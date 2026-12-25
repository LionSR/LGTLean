/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GroundStateTransform

/-!
# A gapped ground state under an isometry into another space

Let `H = d + T` on `ℓ²(X)` and `H' = d' + T'` on `ℓ²(X')`, with `d`, `d'` functions, and let `J` be
a bounded map from `ℓ²(X)` to `ℓ²(X')` with `H' J = J H` that is isometric on a subspace `K` and
maps it onto a subspace `K'`. Then a ground state of `H` with a gap on `K` is mapped to one of `H'`
with the same gap on `K'` (`LGT.FluxTail.IsGappedGroundStateOn.map_isometry`). In
`LGTLean/Reduction/GroundStateTransform.lean` the two spaces are the same.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

variable {X X' : Type*} {d : X → ℝ} {d' : X' → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
  {T' : ℓ²(X', ℂ) →L[ℂ] ℓ²(X', ℂ)} {J : ℓ²(X, ℂ) →L[ℂ] ℓ²(X', ℂ)} {R : ℓ²(X', ℂ) → ℓ²(X, ℂ)}
  {Ω : ℓ²(X, ℂ)} {E₀ Δ : ℝ} {K : Submodule ℂ ℓ²(X, ℂ)} {K' : Submodule ℂ ℓ²(X', ℂ)}

/-- The restriction to a set of configurations is self-adjoint. -/
theorem inner_cut_left (S : Set X) (ψ φ : ℓ²(X, ℂ)) :
    ⟪cut S ψ, φ⟫_ℂ = ⟪ψ, cut S φ⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ S
  · rw [cut_apply_of_mem hx, cut_apply_of_mem hx]
  · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx, inner_zero_left, inner_zero_right]

/-- The diagonal energy of a finitely supported function as an inner product. -/
theorem inner_eq_tsum_mul_norm_sq {ψ η : ℓ²(X, ℂ)} (h : ∀ x, η x = d x * ψ x) :
    ⟪ψ, η⟫_ℂ = ((∑' x, d x * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [lp.inner_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun x ↦ ?_
  rw [h, RCLike.inner_apply]
  push_cast
  rw [← Complex.mul_conj']
  ring

/-- **A gapped ground state under an isometry of subspaces** that intertwines the Hamiltonians. `R`
is the inverse on `K'`. -/
theorem IsGappedGroundStateOn.map_isometry (h : IsGappedGroundStateOn K d T Ω E₀ Δ)
    (hJ : ∀ x ∈ K, ∀ ψ, ⟪J x, J ψ⟫_ℂ = ⟪x, ψ⟫_ℂ) (hJK : ∀ x ∈ K, J x ∈ K')
    (hRK : ∀ y ∈ K', R y ∈ K ∧ J (R y) = y)
    (hRs : ∀ y : ℓ²(X', ℂ), (Function.support y).Finite → (Function.support (R y)).Finite)
    (hd : ∀ ψ η : ℓ²(X, ℂ), (∀ x, η x = d x * ψ x) → ∀ x, J η x = d' x * J ψ x)
    (hT : ∀ ψ, T' (J ψ) = J (T ψ)) : IsGappedGroundStateOn K' d' T' (J Ω) E₀ Δ where
  mem := hJK Ω h.mem
  norm_eq_one := by
    have h1 := hJ Ω h.mem Ω
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖J Ω‖ ^ 2 = ‖Ω‖ ^ 2 := by exact_mod_cast h1
    rw [(pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2, h.norm_eq_one]
  eigen x := by
    have h1 := hd Ω ((E₀ : ℂ) • Ω - T Ω) (fun x ↦ by
      change (E₀ : ℂ) * Ω x - T Ω x = _
      linear_combination -h.eigen x) x
    rw [← h1, map_sub, map_smul, hT]
    change (E₀ : ℂ) * J Ω x - J (T Ω) x + J (T Ω) x = _
    ring
  gap y hy hy' h0 := by
    obtain ⟨hR, hJR⟩ := hRK y hy
    set x := R y with hx
    have hxs := hRs y hy'
    let η : ℓ²(X, ℂ) := ⟨fun a ↦ (d a : ℂ) * x a, memℓp_two_of_finite (hxs.subset fun a ha h ↦
      ha (show (d a : ℂ) * x a = 0 by rw [show x a = 0 from h, mul_zero]))⟩
    have h1 := h.gap x hR hxs (by rw [← hJ Ω h.mem, hJR, h0])
    have h2 : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      have h3 := hJ x hR x
      rw [hJR, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h3
      exact_mod_cast h3
    have h3 : ∑' a, d' a * ‖y a‖ ^ 2 = ∑' a, d a * ‖x a‖ ^ 2 := by
      have h4 := hJ x hR η
      rw [inner_eq_tsum_mul_norm_sq (d := d) fun a ↦ rfl,
        inner_eq_tsum_mul_norm_sq (hd x η fun a ↦ rfl), hJR] at h4
      exact_mod_cast h4
    have h4 : ⟪y, T' y⟫_ℂ = ⟪x, T x⟫_ℂ := by
      rw [← hJ x hR, ← hT, hJR]
    rw [h2, h3, h4]
    exact h1

end FluxTail

end LGT

end
