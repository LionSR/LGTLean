/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.DerivationSplitting
import LGTLean.Net.LocalSchriefferWolff.KernelSecondOrder
import LGTLean.Net.SchriefferWolff.DiagonalOperator

/-!
# A level of an unbounded leading term

Let `N` be an operator with a domain, `P` a bounded projection onto an eigenspace `N = q` and `R`
the inverse of `N - q` on its complement (`ManyBody.IsReducedResolventOf`, the analogue of
`ManyBody.IsReducedResolvent` for an operator with a domain). If bounded operators `X`, `𝒟(X)`,
`𝒮(X)` satisfy `[N, 𝒮(X)] = X - 𝒟(X)` and `[N, 𝒟(X)] = 0` on the domain of `N`, then `P` commutes
with `𝒟(X)` and
```
P 𝒟(X) P = P X P,   P 𝒮(X) (1 - P) = P (𝒟(X) - X) R,   (1 - P) 𝒮(X) P = R (X - 𝒟(X)) P.
```
So `P`, `R` are a level of every local splitting for the derivation `[N, ·]`
(`ManyBody.LocalDerivationSplitting.isLevel`), and the second order of the local Schrieffer–Wolff
transformation on it is `- λ⁻¹ P H R H P`. For the multiplication by a real function `ω` on
`ℓ²(κ, ℂ)` the projection is the one onto the set `ω = c`
(`ManyBody.isReducedResolventOf_diagonalOperator`).

The file states no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.IsReducedResolventOf`.

## Main results

* `ManyBody.LocalDerivationSplitting.isLevel`.
* `ManyBody.isReducedResolventOf_diagonalOperator`.
-/

open Finset
open scoped InnerProductSpace lp

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **The reduced resolvent of an operator with a domain**: `P` is a projection onto vectors with
`N x = q x`, it commutes with `N`, and `R` is the inverse of `N - q` on the complement. -/
structure IsReducedResolventOf (T : E →ₗ.[ℂ] E) (P : E →L[ℂ] E) (q : ℂ) (R : E →L[ℂ] E) :
    Prop where
  /-- `P` is a projection. -/
  isIdempotentElem : IsIdempotentElem P
  /-- `P R = 0`. -/
  proj_mul_res : P * R = 0
  /-- `R P = 0`. -/
  res_mul_proj : R * P = 0
  /-- `N P = q P`. -/
  proj_mem : ∀ x, (P x, q • P x) ∈ T.graph
  /-- `P N = q P`. -/
  proj_apply : ∀ ⦃x y⦄, (x, y) ∈ T.graph → P y = q • P x
  /-- `(N - q) R = 1 - P`. -/
  res_mem : ∀ x, (R x, x - P x + q • R x) ∈ T.graph
  /-- `R (N - q) = 1 - P`. -/
  res_apply : ∀ ⦃x y⦄, (x, y) ∈ T.graph → R y = x - P x + q • R x

namespace IsReducedResolventOf

variable {T : E →ₗ.[ℂ] E} {P R S X Y : E →L[ℂ] E} {q : ℂ} (h : IsReducedResolventOf T P q R)
  (hd : Dense (T.domain : Set E))
include h hd

/-- `P [N, S] P = 0`. -/
theorem proj_mul_mul_proj (hS : (S, Y) ∈ (operatorDerivation T).graph) : P * Y * P = 0 := by
  rw [mem_graph_operatorDerivation hd] at hS
  ext x
  have h1 := h.proj_apply (hS _ _ (h.proj_mem x))
  rw [map_add, map_smul, map_smul, add_eq_left] at h1
  exact h1

/-- `P S (1 - P) = - P [N, S] R`. -/
theorem proj_mul_mul_compl (hS : (S, Y) ∈ (operatorDerivation T).graph) :
    P * S * (1 - P) = -(P * Y * R) := by
  rw [mem_graph_operatorDerivation hd] at hS
  ext x
  have h1 := h.proj_apply (hS _ _ (h.res_mem x))
  rw [map_add, map_add, map_smul, map_add, map_smul, add_right_comm, add_eq_right] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- `(1 - P) S P = R [N, S] P`. -/
theorem compl_mul_mul_proj (hS : (S, Y) ∈ (operatorDerivation T).graph) :
    (1 - P) * S * P = R * Y * P := by
  rw [mem_graph_operatorDerivation hd] at hS
  ext x
  have h1 := h.res_apply (hS _ _ (h.proj_mem x))
  rw [map_add, map_smul, map_smul, add_comm, add_left_inj] at h1
  exact h1.symm

/-- An operator that commutes with `N` commutes with `P`. -/
theorem commute_proj (hS : (S, 0) ∈ (operatorDerivation T).graph) : Commute P S := by
  have h1 := h.proj_mul_mul_compl hd hS
  have h2 := h.compl_mul_mul_proj hd hS
  rw [mul_zero, zero_mul, neg_zero, mul_sub, mul_one, sub_eq_zero] at h1
  rw [mul_zero, zero_mul, mul_assoc, sub_mul, one_mul, sub_eq_zero, ← mul_assoc] at h2
  exact h1.trans h2.symm

end IsReducedResolventOf

/-- **A level of an unbounded leading term is a level of every local solution of the commutator
equation.** -/
theorem LocalDerivationSplitting.isLevel {V : Type*} {𝔄 : LocalNet ℂ V (E →L[ℂ] E)}
    {T : Finset V → E →ₗ.[ℂ] E} {c M : ℝ}
    (C : LocalDerivationSplitting 𝔄 (fun Λ ↦ operatorDerivation (T Λ)) c M) {Λ : Finset V}
    (hd : Dense ((T Λ).domain : Set E)) {P R : E →L[ℂ] E} {q : ℂ}
    (h : IsReducedResolventOf (T Λ) P q R) : C.IsLevel Λ P R where
  isIdempotentElem := h.isIdempotentElem
  proj_mul_res := h.proj_mul_res
  res_mul_proj := h.res_mul_proj
  commute_diag _ hZ _ hX := h.commute_proj hd (C.diag_mem_graph hZ hX)
  proj_mul_diag_mul_proj _ hZ _ hX := by
    have h1 := h.proj_mul_mul_proj hd (C.prim_mem_graph hZ hX)
    rw [mul_sub, sub_mul, sub_eq_zero] at h1
    exact h1.symm
  proj_mul_prim_mul _ hZ _ hX := by
    rw [h.proj_mul_mul_compl hd (C.prim_mem_graph hZ hX), ← neg_mul, ← mul_neg, neg_sub]
  prim_mul_proj_mul _ hZ _ hX := h.compl_mul_mul_proj hd (C.prim_mem_graph hZ hX)

/-- **A level of a real function** `ω` on `ℓ²(κ, ℂ)`: the projection onto the set `ω = c`, if the
other values of `ω` have distance at least `Δ > 0` from `c`. -/
theorem isReducedResolventOf_diagonalOperator {κ : Type*} {ω : κ → ℝ} {c Δ : ℝ} (hΔ : 0 < Δ)
    (h : ∀ k, ω k ≠ c → Δ ≤ |ω k - c|) :
    IsReducedResolventOf (diagonalOperator ω) (cutoffSpace fun k ↦ ω k = c).starProjection c
      (levelResolvent ω c Δ hΔ h) where
  isIdempotentElem := (isStarProjection_starProjection).isIdempotentElem
  proj_mul_res := by
    ext x k
    change (cutoffSpace fun k ↦ ω k = c).starProjection (levelResolvent ω c Δ hΔ h x) k = 0
    rw [(levelResolvent_spec hΔ h x).1]
    rfl
  res_mul_proj := by
    ext x k
    change levelResolvent ω c Δ hΔ h ((cutoffSpace fun k ↦ ω k = c).starProjection x) k = 0
    rw [levelResolvent_apply, starProjection_cutoffSpace_apply]
    split_ifs with hk
    · rw [hk, sub_self, inv_zero, Complex.ofReal_zero, zero_mul]
    · rw [mul_zero]
  proj_mem x := mem_graph_diagonalOperator.mpr fun k ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, starProjection_cutoffSpace_apply, smul_eq_mul]
    split_ifs with hk
    · rw [hk]
    · rw [mul_zero, mul_zero]
  proj_apply x y hxy := lp.ext (funext fun k ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, starProjection_cutoffSpace_apply,
      starProjection_cutoffSpace_apply, mem_graph_diagonalOperator.mp hxy, smul_eq_mul]
    split_ifs with hk
    · rw [hk]
    · rw [mul_zero])
  res_mem x := (levelResolvent_spec hΔ h x).2
  res_apply x y hxy := lp.ext (funext fun k ↦ by
    change _ = x k - (cutoffSpace fun k ↦ ω k = c).starProjection x k +
      (c : ℂ) * levelResolvent ω c Δ hΔ h x k
    rw [levelResolvent_apply, levelResolvent_apply, mem_graph_diagonalOperator.mp hxy,
      starProjection_cutoffSpace_apply]
    split_ifs with hk
    · simp [hk]
    · have h1 : (ω k : ℂ) - c ≠ 0 := by
        rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
        exact sub_ne_zero.mpr hk
      push_cast
      field_simp
      ring)

end ManyBody
