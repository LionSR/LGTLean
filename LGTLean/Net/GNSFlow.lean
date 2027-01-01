/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LaplaceResolvent
import LGTLean.Net.GNSHamiltonian

/-!
# The unitary group of an invariant state

Let `ω` be a positive functional on a C*-algebra `A` and `τ_t` a one-parameter group of linear maps
of `A` with `ω(τ_t(X)* τ_t(Y)) = ω(X* Y)`, such as a group of automorphisms that leaves `ω`
invariant. No continuity of `t ↦ τ_t(X)` in the norm is assumed, only

  `ω(X* τ_t(X)) → ω(X* X)` for `t → 0`

for a set of `X` whose vectors `X Ω` are dense in the Hilbert space of the Gelfand–Naimark–Segal
construction (`ManyBody.IsStateFlow`). Then

  `V t X Ω = τ_{-t}(X) Ω`

is a strongly continuous unitary group `V t = e^{-itH}` (`ManyBody.IsStateFlow.unitaryFlow`), and

* `V t` implements `τ`: `V(-t) X V(t) = τ_t(X)` in the representation, if the `τ_t` are
  multiplicative (`ManyBody.IsStateFlow.apply_gns_apply`);
* its self-adjoint generator `H` satisfies `H O Ω = C Ω`, if
  `ω(Y* τ_t(O)) - ω(Y* O) = i ∫_0^t ω(Y* τ_s(C)) ds` for all `Y`
  (`ManyBody.IsStateFlow.mem_generator_graph`), that is, if `C = [H, O]`. If this holds for the
  pairs of a symmetric relation, `H` is a self-adjoint extension of the symmetric operator of
  `ManyBody.gnsHamiltonian` (`ManyBody.IsStateFlow.gnsHamiltonian_le`).

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter MeasureTheory Topology UniformSpace
open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace ManyBody

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **A group of maps that preserves the inner product of a functional**, continuous on a dense set
of vectors. -/
structure IsStateFlow (ω : A →ₚ[ℂ] ℂ) (τ : ℝ → A →ₗ[ℂ] A) : Prop where
  /-- At time zero nothing happens. -/
  zero : ∀ X, τ 0 X = X
  /-- The group law. -/
  add : ∀ s t X, τ (s + t) X = τ s (τ t X)
  /-- The inner product is preserved. -/
  inner : ∀ t X Y, ω (star (τ t X) * τ t Y) = ω (star X * Y)
  /-- Continuity on a dense set of vectors. -/
  continuousAt : Dense (gnsVector ω ''
    {X | Tendsto (fun t ↦ ω (star X * τ t X)) (𝓝 0) (𝓝 (ω (star X * X)))})

namespace IsStateFlow

variable {ω : A →ₚ[ℂ] ℂ} {τ : ℝ → A →ₗ[ℂ] A} (h : IsStateFlow ω τ)
include h

theorem norm_gnsVector_apply (t : ℝ) (X : A) : ‖gnsVector ω (τ t X)‖ = ‖gnsVector ω X‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_gnsVector,
    inner_gnsVector, h.inner]

/-- The isometry `X Ω ↦ τ_t(X) Ω`. -/
def isometry (t : ℝ) : ω.GNS →ₗᵢ[ℂ] ω.GNS where
  toLinearMap := ((gnsVector ω ∘ₗ τ t).extendOfNorm (gnsVector ω)).toLinearMap
  norm_map' x := by
    refine (denseRange_gnsVector ω).induction_on (p := fun x ↦
      ‖(gnsVector ω ∘ₗ τ t).extendOfNorm (gnsVector ω) x‖ = ‖x‖) x
      (isClosed_eq (by fun_prop) (by fun_prop)) fun X ↦ ?_
    rw [LinearMap.extendOfNorm_eq (denseRange_gnsVector ω)
      ⟨1, fun Y ↦ ((h.norm_gnsVector_apply t Y).trans (one_mul _).symm).le⟩]
    exact h.norm_gnsVector_apply t X

theorem isometry_gnsVector (t : ℝ) (X : A) :
    h.isometry t (gnsVector ω X) = gnsVector ω (τ t X) :=
  LinearMap.extendOfNorm_eq (f := gnsVector ω ∘ₗ τ t) (denseRange_gnsVector ω)
    ⟨1, fun Y ↦ ((h.norm_gnsVector_apply t Y).trans (one_mul _).symm).le⟩ X

theorem isometry_zero (x : ω.GNS) : h.isometry 0 x = x := by
  refine (denseRange_gnsVector ω).induction_on (p := fun x ↦ h.isometry 0 x = x) x
    (isClosed_eq (h.isometry 0).continuous continuous_id) fun X ↦ ?_
  rw [isometry_gnsVector, h.zero]

theorem isometry_add (s t : ℝ) (x : ω.GNS) :
    h.isometry (s + t) x = h.isometry s (h.isometry t x) := by
  refine (denseRange_gnsVector ω).induction_on
    (p := fun x ↦ h.isometry (s + t) x = h.isometry s (h.isometry t x)) x
    (isClosed_eq (h.isometry _).continuous
      ((h.isometry s).continuous.comp (h.isometry t).continuous)) fun X ↦ ?_
  rw [isometry_gnsVector, isometry_gnsVector, isometry_gnsVector, h.add]

private theorem tendsto_isometry {X : A}
    (hX : Tendsto (fun t ↦ ω (star X * τ t X)) (𝓝 0) (𝓝 (ω (star X * X)))) :
    Tendsto (fun t ↦ ‖h.isometry t (gnsVector ω X) - gnsVector ω X‖) (𝓝 0) (𝓝 0) := by
  have h1 : ∀ t, ‖h.isometry t (gnsVector ω X) - gnsVector ω X‖ ^ 2 =
      2 * ((ω (star X * X)).re - (ω (star X * τ t X)).re) := fun t ↦ by
    have h2 : (ω (star X * X)).re = ‖gnsVector ω X‖ ^ 2 := by
      rw [← inner_gnsVector]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    have h3 := inner_re_symm (𝕜 := ℂ) (gnsVector ω (τ t X)) (gnsVector ω X)
    rw [inner_gnsVector, inner_gnsVector] at h3
    rw [@norm_sub_sq ℂ, isometry_gnsVector, h.norm_gnsVector_apply, inner_gnsVector, h3, h2]
    change _ - 2 * (ω (star X * τ t X)).re + _ = _
    ring
  have h2 : Tendsto (fun t ↦ ‖h.isometry t (gnsVector ω X) - gnsVector ω X‖ ^ 2) (𝓝 0) (𝓝 0) := by
    simp only [h1]
    simpa using (((Complex.continuous_re.tendsto _).comp hX).const_sub
      (ω (star X * X)).re).const_mul 2
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h2

private theorem continuous_isometry (x : ω.GNS) : Continuous fun t ↦ h.isometry t x := by
  refine UnitaryFlow.continuous_of_mem_closure ?_ (h.continuousAt x)
  rintro _ ⟨X, hX, rfl⟩
  refine continuous_iff_continuousAt.2 fun s ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : Tendsto (fun t : ℝ ↦ t - s) (𝓝 s) (𝓝 0) := by
    simpa using (continuous_sub_right s).tendsto s
  refine ((h.tendsto_isometry hX).comp h1).congr fun t ↦ ?_
  rw [Function.comp_apply, ← (h.isometry s).norm_map, map_sub, ← h.isometry_add,
    add_sub_cancel]

/-- **The unitary group of an invariant state**, `V t X Ω = τ_{-t}(X) Ω`. -/
def unitaryFlow : UnitaryFlow ω.GNS where
  toFun t := h.isometry (-t)
  map_zero' x := by rw [neg_zero, h.isometry_zero]
  map_add' s t x := by rw [neg_add, h.isometry_add]
  continuous' x := (h.continuous_isometry x).comp continuous_neg

theorem unitaryFlow_gnsVector (t : ℝ) (X : A) :
    h.unitaryFlow t (gnsVector ω X) = gnsVector ω (τ (-t) X) :=
  h.isometry_gnsVector (-t) X

/-- **The unitary group implements the maps `τ_t`** if they are multiplicative:
`V(-t) X V(t) = τ_t(X)` in the representation. -/
theorem unitaryFlow_gnsStarAlgHom_apply (hτ : ∀ t X Y, τ t (X * Y) = τ t X * τ t Y) (t : ℝ) (X : A)
    (x : ω.GNS) :
    h.unitaryFlow (-t) (ω.gnsStarAlgHom X (h.unitaryFlow t x)) = ω.gnsStarAlgHom (τ t X) x := by
  refine (denseRange_gnsVector ω).induction_on (p := fun x ↦
    h.unitaryFlow (-t) (ω.gnsStarAlgHom X (h.unitaryFlow t x)) = ω.gnsStarAlgHom (τ t X) x) x
    (isClosed_eq ?_ (ContinuousLinearMap.continuous _)) fun Y ↦ ?_
  · exact (h.unitaryFlow (-t)).continuous.comp
      ((ω.gnsStarAlgHom X).continuous.comp (h.unitaryFlow t).continuous)
  · rw [unitaryFlow_gnsVector, gnsStarAlgHom_gnsVector, unitaryFlow_gnsVector,
      gnsStarAlgHom_gnsVector, neg_neg, hτ, ← h.add, add_neg_cancel, h.zero]

/-- **The generator acts by the commutator**: `H O Ω = C Ω`, if
`ω(Y* τ_t(O)) - ω(Y* O) = i ∫_0^t ω(Y* τ_s(C)) ds` for all `Y` and `t`. -/
theorem mem_generator_graph {O C : A} (hOC : ∀ Y t, ω (star Y * τ t O) - ω (star Y * O) =
    Complex.I * ∫ s in (0 : ℝ)..t, ω (star Y * τ s C)) :
    (gnsVector ω O, gnsVector ω C) ∈ h.unitaryFlow.generator.graph := by
  rw [UnitaryFlow.mem_graph_generator, UnitaryFlow.mem_generatorGraph_iff_integral]
  intro t
  refine (denseRange_gnsVector ω).eq_of_inner_right ℂ fun Y ↦ ?_
  have h1 := (innerSL ℂ (gnsVector ω Y)).intervalIntegral_comp_comm
    ((h.unitaryFlow.continuous (-Complex.I • gnsVector ω C)).intervalIntegrable
      (μ := volume) 0 t)
  simp only [innerSL_apply_apply] at h1
  rw [← h1, inner_sub_right, unitaryFlow_gnsVector, inner_gnsVector, inner_gnsVector, hOC]
  simp only [map_smul, inner_smul_right, unitaryFlow_gnsVector, inner_gnsVector]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_neg fun s ↦ ω (star Y * τ s C), neg_zero,
    intervalIntegral.integral_symm (-t) 0]
  ring

/-- **The generator is a self-adjoint extension of the Hamiltonian** `O Ω ↦ C Ω` of a symmetric
relation. -/
theorem gnsHamiltonian_le {δ : Submodule ℂ (A × A)} (hδ : IsSymmetricRelation ω δ)
    (hOC : ∀ p ∈ δ, ∀ Y t, ω (star Y * τ t p.1) - ω (star Y * p.1) =
      Complex.I * ∫ s in (0 : ℝ)..t, ω (star Y * τ s p.2)) :
    gnsHamiltonian ω δ ≤ h.unitaryFlow.generator := by
  refine LinearPMap.le_of_le_graph ?_
  rw [hδ.graph_eq]
  rintro _ ⟨p, hp, rfl⟩
  exact h.mem_generator_graph (hOC p hp)

end IsStateFlow

end ManyBody

end
