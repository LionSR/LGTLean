/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EdgeSymmetryFactors
import LGTLean.Reduction.PositionParityThermal

/-!
# The range of the encoding with an auxiliary `ℤ₂` field

Let `J = W J₀` be the encoding of a system in one with an auxiliary field on the edges of a graph
(`LGT.PositionParity.encode`), and let the sector be the space of all functions, so that `J` is an
isometry. The projection `J J†` onto its range is **not local**: it contains the fluxes of the
auxiliary field through all closed paths. It commutes with every operator that maps the range into
itself together with its adjoint (`LGT.commute_range_of_maps`), and it does not change the states of
the sites (`LGT.PositionParity.encode_range_apply_ne_zero`). No condition on the closed paths of the
graph is needed for this.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.YangMills.MatterSites ContinuousLinearMap
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

section Isometry

variable {E₀ E : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [CompleteSpace E₀]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {J : E₀ →L[ℂ] E}

theorem adjoint_comp_self_of_inner (hJ : ∀ x y, ⟪J x, J y⟫_ℂ = ⟪x, y⟫_ℂ) : adjoint J ∘L J = 1 :=
  ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ by
    rw [comp_apply, adjoint_inner_right, hJ]
    rfl

variable (hJ : adjoint J ∘L J = 1)

include hJ

theorem range_apply_self (x : E₀) : (J ∘L adjoint J) (J x) = J x := by
  have h1 : adjoint J (J x) = x := DFunLike.congr_fun hJ x
  rw [comp_apply, h1]

theorem isStarProjection_range : IsStarProjection (J ∘L adjoint J) where
  isIdempotentElem := ContinuousLinearMap.ext fun x ↦ range_apply_self hJ (adjoint J x)
  isSelfAdjoint := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_comp, adjoint_adjoint]

/-- **An operator that maps the range into itself, together with its adjoint, commutes with the
projection onto the range.** -/
theorem commute_range_of_maps {X : E →L[ℂ] E} (h : ∀ x, ∃ y, X (J x) = J y)
    (h' : ∀ x, ∃ y, star X (J x) = J y) : Commute (J ∘L adjoint J) X := by
  set Q := J ∘L adjoint J with hQ
  have hQs : star Q = Q := (isStarProjection_range hJ).isSelfAdjoint
  have key : ∀ {Y : E →L[ℂ] E}, (∀ x, ∃ y, Y (J x) = J y) → Q * (Y * Q) = Y * Q := fun {Y} hY ↦
    ContinuousLinearMap.ext fun x ↦ by
      obtain ⟨y, hy⟩ := hY (adjoint J x)
      change Q (Y (J (adjoint J x))) = Y (J (adjoint J x))
      rw [hy]
      exact range_apply_self hJ y
  have h1 := key h
  have h2 := congrArg star (key h')
  simp only [star_mul, star_star, hQs] at h2
  rw [Commute, SemiconjBy, ← h2, mul_assoc, h1]

end Isometry

namespace PositionParity

variable {S α P F : Type*} [Fintype F] [DecidableEq F] [LinearOrder P] [Fintype P]
  {Γ : Lattice P F} {w : P → (S → α) → ℂ} {o : α}

open Classical in
theorem encode_addEdges (ψ : ConfigL2 S α) (ε : F → Bool) (k : S → α) :
    encode Γ w o ψ (addEdges o ε k) = edgeSign Γ ε *
      ((((√(closedCard Γ))⁻¹ : ℝ) : ℂ) * if IsSolution Γ w ε k then ψ k else 0) := by
  rw [encode_apply, dress_apply, edgeBits_addEdges, lift_addEdges]

theorem exists_of_encode_ne_zero {ψ : ConfigL2 S α} {K : S ⊕ F → α × Bool}
    (h : encode Γ w o ψ K ≠ 0) :
    ∃ ε k, K = addEdges o ε k ∧ IsSolution Γ w ε k ∧ ψ k ≠ 0 := by
  classical
  by_cases hK : IsIdle o K
  · refine ⟨_, _, hK.eq_addEdges, ?_⟩
    rw [hK.eq_addEdges, encode_addEdges] at h
    have h1 := ite_ne_right_iff.1 (right_ne_zero_of_mul (right_ne_zero_of_mul h))
    exact h1
  · rw [encode_apply, dress_apply, lift_of_not_isIdle _ hK, mul_zero] at h
    exact absurd rfl h

/-- **The projection onto the range does not change the states of the sites.** -/
theorem encode_range_apply_ne_zero {x y : S ⊕ F → α × Bool}
    (h : (encode Γ w o ∘L adjoint (encode Γ w o)) (ketL2 y) x ≠ 0) :
    ∃ ε ε' k, x = addEdges o ε k ∧ y = addEdges o ε' k := by
  obtain ⟨ε, k, hx, -, hk⟩ := exists_of_encode_ne_zero h
  have h1 : adjoint (encode Γ w o) (ketL2 y) k = star (encode Γ w o (ketL2 k) y) := by
    rw [← inner_ketL2, adjoint_inner_right, ← inner_conj_symm, inner_ketL2]
    rfl
  have h0 : encode Γ w o (ketL2 k) y ≠ 0 := fun h0 ↦ hk (h1.trans (by rw [h0, star_zero]))
  obtain ⟨ε', k', hy, -, hk'⟩ := exists_of_encode_ne_zero h0
  have h2 : k' = k := by
    by_contra h3
    rw [ketL2_apply] at hk'
    simp [h3] at hk'
  exact ⟨ε, ε', k, hx, h2 ▸ hy⟩

/-- The encoded functions are idle at every site and edge. -/
theorem extendL2_idleEnd_encode [Fintype S] (y : S ⊕ F) (ψ : ConfigL2 S α) :
    extendL2 (configBasisL2 (S ⊕ F) (α × Bool)) (idleEnd o y) (encode Γ w o ψ) =
      encode Γ w o ψ := by
  refine (extendL2_diagonalEnd_eq_iff (fun K ↦ idleSignAt_mul_self o y (K y)) _).2 fun K hK ↦ ?_
  by_contra h0
  obtain ⟨ε, k, rfl, -, -⟩ := exists_of_encode_ne_zero h0
  exact hK (isIdle_iff.1 (isIdle_addEdges o ε k) y)

/-- The encoded functions obey the Gauss laws. -/
theorem extendL2_gaussEnd_encode (hw : ∀ x k, w x k * w x k = 1) (x : P) (ψ : ConfigL2 S α) :
    extendL2 (configBasisL2 (S ⊕ F) (α × Bool)) (gaussEnd Γ w x) (encode Γ w o ψ) =
      encode Γ w o ψ := by
  refine (extendL2_diagonalEnd_eq_iff (gaussSign_mul_self hw x) _).2 fun K hK ↦ ?_
  by_contra h0
  obtain ⟨ε, k, rfl, hk, -⟩ := exists_of_encode_ne_zero h0
  refine hK ?_
  rw [gaussSign, edgeBits_addEdges, hk x]
  exact hw x k

end PositionParity

end LGT

end
