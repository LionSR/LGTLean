/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GroundVectorLimit
import LGTLean.Net.MinMaxEigenvalues

/-!
# Existence of ground vectors: a diagonal operator plus bounded terms

Let `H` act on a space with a basis as a real diagonal operator `ω` plus finitely many symmetric
terms bounded in the `ℓ²` norm (`ManyBody.IsDiagonalAddTerms`), and let finitely many `ω k` lie
below every level. Then the closure of `H` has a ground vector
(`ManyBody.IsDiagonalAddTerms.exists_isGroundVector`), because its resolvent is compact.

This file mentions no gauge theory and belongs in QICLean.
-/

open scoped InnerProductSpace lp
open LGT

noncomputable section

namespace ManyBody

namespace IsDiagonalAddTerms

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M} {τ : Type*}
  [Fintype τ] {H : Module.End ℂ M} {ω : κ → ℝ} {T : τ → Module.End ℂ M} {c : τ → ℝ}

/-- **A diagonal operator with a discrete spectrum plus bounded symmetric terms has a ground
vector.** -/
theorem exists_isGroundVector [Nonempty κ] (h : IsDiagonalAddTerms b H ω T c)
    (hfin : ∀ e, {k | ω k ≤ e}.Finite) : ∃ E₀ Ω, IsGroundVector b H E₀ Ω := by
  set L : Submodule ℂ M := ⊤
  set J : L →ₗ[ℂ] ℓ²(κ, ℂ) := (toL2 b).domRestrict L with hJdef
  have hJ : ∀ x y : L, ⟪J x, J y⟫_ℂ = basisInner b (x : M) y := fun x y ↦ inner_toL2 b _ _
  have hdense : DenseRange J := by
    refine (denseRange_toL2 b).mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x, trivial⟩, rfl⟩
  have hH : ∀ x ∈ L, H x ∈ L := fun _ _ ↦ trivial
  have hD : ∀ k, (H - ∑ a, T a) (b k) = (ω k : ℂ) • b k := fun k ↦ by
    rw [LinearMap.sub_apply, h.apply_basis, LinearMap.sum_apply, add_sub_cancel_right]
  have hbd : IsL2Bounded b (∑ a, T a) (∑ a, c a) :=
    IsL2Bounded.sum Finset.univ fun a _ ↦ h.bounded a
  have hsym : IsAdjoint b (∑ a, T a) (∑ a, T a) := .sum _ fun a _ x y ↦ h.symm a x y
  obtain ⟨s, R, hR⟩ : ∃ s R, IsCompactResolvent J (H.restrict hH) s R := by
    obtain ⟨s, R, hR⟩ := exists_isCompactResolvent_restrict (b := b) hJ hdense hD hfin hsym
      (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) fun x ↦ hbd x
    refine ⟨s, R, ?_⟩
    convert hR using 2
    exact (sub_add_cancel _ _).symm
  have hinj := injective_of_inner_eq_basisInner hJ
  -- the Rayleigh quotients of the vectors
  have key : ∀ x : L, x ≠ 0 → (⟪J x, J (H.restrict hH x)⟫_ℂ).re / ‖J x‖ ^ 2 ∈
      ritzBounds J (H.restrict hH) 0 := fun x hx ↦ by
    refine ⟨Submodule.span ℂ {x}, by rw [finrank_span_singleton hx], fun y hy ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have h1 : ‖J x‖ ≠ 0 := norm_ne_zero_iff.2 ((map_ne_zero_iff J hinj).2 hx)
    rw [map_smul, map_smul, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul, norm_smul, mul_pow]
    refine le_of_eq ?_
    field_simp
  obtain ⟨k⟩ := ‹Nonempty κ›
  have hne : (ritzBounds J (H.restrict hH) 0).Nonempty :=
    ⟨_, key ⟨b k, trivial⟩ fun h0 ↦ b.ne_zero k (congrArg Subtype.val h0)⟩
  obtain ⟨v, hv, -⟩ := hR.exists_hilbertBasis_ritzValue hinj
  refine ⟨ritzValue J (H.restrict hH) 0, v ⟨0, hne⟩, v.orthonormal.1 _, ?_, fun x ↦ ?_⟩
  · have h1 := hv ⟨0, hne⟩
    rw [← hR.isClosable.graph_closure_eq_closure_graph, hR.graph_operatorOn, ← SetLike.mem_coe,
      Submodule.topologicalClosure_coe] at h1
    refine closure_mono ?_ h1
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    have h1 := csInf_le (hR.bddBelow_ritzBounds hinj 0)
      (key ⟨x, trivial⟩ fun h0 ↦ hx (congrArg Subtype.val h0))
    have h2 : 0 < ‖toL2 b x‖ ^ 2 := by
      have := norm_pos_iff.2 ((map_ne_zero_iff J hinj).2
        (show (⟨x, trivial⟩ : L) ≠ 0 from fun h0 ↦ hx (congrArg Subtype.val h0)))
      exact pow_pos this 2
    rw [← inner_toL2]
    exact (le_div_iff₀ h2).1 h1

end IsDiagonalAddTerms

end ManyBody

end
