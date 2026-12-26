/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BasisL2
import LGTLean.Net.MinMaxProjection
import LGTLean.Net.SchriefferWolff.DiagonalOperator
import LGTLean.Net.SchriefferWolff.LowestEnergy

/-!
# The lowest energy on finite combinations of a basis

Let `H = ω + Σ_a T_a` act on the finite combinations of a basis, with a real diagonal part `ω`,
bounded or not, and bounded symmetric terms. If `H` is bounded below, the infimum of its energies on
the finite combinations is the lowest energy of the self-adjoint operator `ω + Σ_a T_a` on the
Hilbert space (`ManyBody.IsDiagonalAddTerms.lowestEnergy_eq`): a vector of the domain is the limit
of its finite parts in the norm of the graph.

This file mentions no gauge theory and belongs in QICLean.
-/

open Finset Filter
open scoped InnerProductSpace Topology ENNReal lp

noncomputable section

namespace ManyBody

open LGT

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

namespace IsDiagonalAddTerms

variable {τ : Type*} [Fintype τ] {H : Module.End ℂ M} {ω : κ → ℝ} {T : τ → Module.End ℂ M}
  {C : τ → ℝ} (hH : IsDiagonalAddTerms b H ω T C)

include hH

/-- A lower bound of the energies of the finite combinations is one on the domain. -/
theorem mul_sq_norm_le_of_graph {m : ℝ}
    (hm : ∀ x, m * ‖toL2 b x‖ ^ 2 ≤ (⟪toL2 b x, toL2 b (H x)⟫_ℂ).re) {x y : ℓ²(κ, ℂ)}
    (hxy : (x, y) ∈
      ((extendL2 b (∑ a, T a) : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)) +ᵥ diagonalOperator ω).graph) :
    m * ‖x‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re := by
  classical
  rw [LinearPMap.mem_graph_vadd_iff, ContinuousLinearMap.coe_coe,
    mem_graph_diagonalOperator] at hxy
  set V := extendL2 b (∑ a, T a) with hV
  let u : Finset κ → M := fun s ↦ ∑ k ∈ s, x k • b k
  have hsingle : ∀ (k : κ) (c : ℂ), c • toL2 b (b k) = (lp.single 2 k c : ℓ²(κ, ℂ)) := fun k c ↦ by
    rw [toL2_basis, ← lp.single_smul, smul_eq_mul, mul_one]
  have h1 : Tendsto (fun s ↦ toL2 b (u s)) atTop (𝓝 x) := by
    have h := lp.hasSum_single (p := 2) (by simp) x
    refine h.congr fun s ↦ ?_
    simp only [u, map_sum, map_smul, hsingle]
  have h2 : Tendsto (fun s ↦ toL2 b (H (u s)) - V (toL2 b (u s))) atTop (𝓝 (y - V x)) := by
    have h := lp.hasSum_single (p := 2) (by simp) (y - V x)
    refine h.congr fun s ↦ ?_
    rw [hV, extendL2_toL2 (hH.isL2Bounded_sum univ), ← map_sub, ← LinearMap.sub_apply]
    simp only [u, map_sum, map_smul]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.sub_apply, hH.apply_basis', add_sub_cancel_right, map_smul, smul_smul, hsingle,
      hxy k, mul_comm]
  have h3 : Tendsto (fun s ↦ toL2 b (H (u s))) atTop (𝓝 y) := by
    have h := h2.add ((V.continuous.tendsto x).comp h1)
    simpa using h
  have h4 := ((Complex.continuous_re.tendsto _).comp (h1.inner h3))
  exact le_of_tendsto_of_tendsto' ((h1.norm.pow 2).const_mul m) h4 fun s ↦ hm (u s)

/-- **The infimum of the energies of the finite combinations is the lowest energy** of the
self-adjoint operator on the Hilbert space. -/
theorem lowestEnergy_eq [Nonempty κ] {m : ℝ}
    (hm : ∀ x, m * (basisInner b x x).re ≤ (basisInner b x (H x)).re) :
    lowestEnergy ((extendL2 b (∑ a, T a) : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)) +ᵥ diagonalOperator ω) =
      minMaxValueOn b H ⊤ 0 := by
  have hbdd : BddBelow (minMaxBoundsOn b H ⊤ 0) :=
    ⟨m, fun e he ↦ le_of_mem_minMaxBoundsOn (fun x _ ↦ hm x) he⟩
  have h0 : ∀ x, minMaxValueOn b H ⊤ 0 * ‖toL2 b x‖ ^ 2 ≤ (⟪toL2 b x, toL2 b (H x)⟫_ℂ).re := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hpos := re_basisInner_self_pos (b := b) hx
    rw [inner_toL2, ← re_basisInner_self]
    have h1 : minMaxValueOn b H ⊤ 0 ≤ (basisInner b x (H x)).re / (basisInner b x x).re :=
      csInf_le hbdd (mem_minMaxBoundsOn_zero_of_le (Submodule.mem_top (x := x)) hx
        (by rw [div_mul_cancel₀ _ hpos.ne']))
    rwa [le_div_iff₀ hpos] at h1
  have hlow := fun x y ↦ hH.mul_sq_norm_le_of_graph (x := x) (y := y) h0
  obtain ⟨k⟩ := ‹Nonempty κ›
  refine le_antisymm (le_csInf ⟨_, mem_minMaxBoundsOn_zero_of_le (Submodule.mem_top (x := b k))
    (b.ne_zero k) (e := (basisInner b (b k) (H (b k))).re / (basisInner b (b k) (b k)).re) ?_⟩
    fun e he ↦ ?_) (le_csInf ⟨_, _, _, hH.toL2_mem_graph (b k), ?_, rfl⟩ ?_)
  · rw [div_mul_cancel₀ _ (re_basisInner_self_pos (b.ne_zero k)).ne']
  · refine le_of_mem_minMaxBoundsOn (fun x _ ↦ ?_) he
    have h2 := lowestEnergy_mul_le hlow (hH.toL2_mem_graph x)
    rwa [inner_toL2, ← re_basisInner_self] at h2
  · classical
    rw [toL2_basis, lp.norm_single (by simp), norm_one]
  · rintro _ ⟨x, y, hxy, hx, rfl⟩
    have h3 := hlow x y hxy
    rwa [hx, one_pow, mul_one] at h3

end IsDiagonalAddTerms

end ManyBody

end
