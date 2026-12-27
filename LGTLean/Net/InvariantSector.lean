/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.VacuumLimit

/-!
# Sectors of a limit of vacua

Let `V t = e^{-itH}` be a strongly continuous unitary group and `K` a closed subspace that every
`V t` preserves. The restriction of `V` to `K` is a strongly continuous unitary group
(`ManyBody.UnitaryFlow.restrict`), and its generator is the restriction of `H`: the pairs
`(x, H x)` with `x` and `H x` in `K` (`ManyBody.UnitaryFlow.mem_generator_graph_restrict`).

Let `ω` be a limit of vacua `Ω_i` with their dynamics (`ManyBody.IsVacuumLimit`), and let `K` be a
closed subspace of the Hilbert space of `ω` that is preserved by the dynamics, contains the vacuum
and is spanned by vectors `X Ω`, `X ∈ S`. If the finite systems have a gap `Δ` on vectors `x_i` with
`‖x_i - X Ω_i‖ → 0`, the restriction of `H` to `K` has `0` as a simple eigenvalue and the rest of
its spectrum in `[Δ, ∞)` (`ManyBody.IsVacuumLimit.isGappedOperator_restrict`). The gap on `K` may
be larger than that of `H`.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter MeasureTheory Set Topology
open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace ManyBody

namespace UnitaryFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {V : UnitaryFlow E}
  {K : Submodule ℂ E}

/-- The closure of a preserved subspace is preserved. -/
theorem Preserves.topologicalClosure (h : V.Preserves K) : V.Preserves K.topologicalClosure :=
  fun t _ hx ↦ map_mem_closure (V t).continuous hx fun y hy ↦ h t y hy

/-- **The restriction of a unitary group to a preserved subspace.** -/
def restrict (h : V.Preserves K) : UnitaryFlow K where
  toFun t :=
    { toLinearMap := (V t).toLinearMap.restrict (h t)
      norm_map' := fun x ↦ (V t).norm_map x }
  map_zero' x := Subtype.ext (V.map_zero x)
  map_add' s t x := Subtype.ext (V.map_add s t x)
  continuous' x := (V.continuous x).subtype_mk _

@[simp]
theorem coe_restrict_apply (h : V.Preserves K) (t : ℝ) (x : K) :
    (V.restrict h t x : E) = V t x := rfl

/-- **The generator of the restriction is the restriction of the generator.** -/
theorem mem_generator_graph_restrict (h : V.Preserves K) {x y : K} :
    (x, y) ∈ (V.restrict h).generator.graph ↔ ((x : E), (y : E)) ∈ V.generator.graph := by
  refine ⟨fun hxy ↦ mem_generator_graph_map (J := K.subtypeₗᵢ) (fun _ _ ↦ rfl) hxy, fun hxy ↦ ?_⟩
  rw [mem_graph_generator, mem_generatorGraph, hasDerivAt_iff_tendsto_slope] at hxy ⊢
  exact Topology.IsInducing.subtypeVal.tendsto_nhds_iff.2 hxy

theorem gapIntegral_restrict (h : V.Preserves K) (Δ : ℝ) (x : K) :
    (V.restrict h).gapIntegral Δ x = V.gapIntegral Δ (x : E) :=
  (gapIntegral_map (J := K.subtypeₗᵢ) (fun _ _ ↦ rfl) Δ x).symm

/-- The gap integral depends continuously on the vector, uniformly in the unitary group. -/
theorem norm_gapIntegral_sub_le [CompleteSpace E] (W : UnitaryFlow E) (Δ : ℝ) (x y : E) :
    ‖W.gapIntegral Δ x - W.gapIntegral Δ y‖ ≤ (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have hz : 0 < (1 - Complex.I * (Δ : ℂ)).re := by simp
  have h1 : ∀ z, ‖W.laplace (1 - Complex.I * Δ) z‖ ≤ ‖z‖ := fun z ↦ by
    simpa using norm_laplace_le (V := W) hz z
  have h2 : W.gapIntegral Δ x - W.gapIntegral Δ y =
      ⟪x, W.laplace (1 - Complex.I * Δ) (x - y)⟫_ℂ +
        ⟪x - y, W.laplace (1 - Complex.I * Δ) y⟫_ℂ := by
    rw [gapIntegral_eq, gapIntegral_eq, laplace_sub hz, inner_sub_right, inner_sub_left]
    ring
  rw [h2]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h1 _) (norm_nonneg _)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h1 _) (norm_nonneg _)))).trans_eq
    (by ring))

/-- **A bounded operator that maps the graph of the generator of `V` into that of `W` intertwines
the unitary groups.** -/
theorem map_flow_of_mem_graph [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {W : UnitaryFlow F} {A : E →L[ℂ] F}
    (hA : ∀ x y, (x, y) ∈ V.generator.graph → (A x, A y) ∈ W.generator.graph) (t : ℝ) (x : E) :
    A (V t x) = W t (A x) := by
  refine closure_minimal (t := {x | A (V t x) = W t (A x)}) (fun x hx ↦ ?_)
    (isClosed_eq (A.continuous.comp (V t).continuous) ((W t).continuous.comp A.continuous))
    (V.dense_domain_generator x)
  have hx' := V.mem_graph_generator.1 (V.generator.mem_graph ⟨x, hx⟩)
  dsimp only at hx'
  set y := V.generator ⟨x, hx⟩
  have hA' : ∀ x y, (x, y) ∈ V.generatorGraph → (A x, A y) ∈ W.generatorGraph := fun x y h ↦ by
    have h1 := W.mem_graph_generator.1 (hA x (Complex.I • y) (V.mem_graph_generator.2 (by
      rwa [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul])))
    rwa [map_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h1
  have h1 : ∀ s, HasDerivAt (fun s ↦ W (-1 * s) (A (V s x))) 0 s := fun s ↦ by
    have h2 := V.apply_mem_generatorGraph hx' s
    have h3 := hasDerivAt_apply_comp (V := W)
      ((A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_of_apply_mem h2))
      (hA' _ _ h2) (-1)
    simpa using h3
  have h2 := is_const_of_deriv_eq_zero (fun s ↦ (h1 s).differentiableAt) (fun s ↦ (h1 s).deriv) t 0
  simp only [neg_one_mul, neg_zero, UnitaryFlow.map_zero] at h2
  change A (V t x) = W t (A x)
  rw [← W.apply_neg_apply t (A (V t x)), h2]

/-- A bounded operator that maps the graph of the generator into itself commutes with the unitary
group. -/
theorem apply_comm_of_mem_graph [CompleteSpace E] {A : E →L[ℂ] E}
    (hA : ∀ x y, (x, y) ∈ V.generator.graph → (A x, A y) ∈ V.generator.graph) (t : ℝ) (x : E) :
    A (V t x) = V t (A x) :=
  map_flow_of_mem_graph hA t x

end UnitaryFlow

namespace IsVacuumLimit

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {I : Type*}
  {l : Filter I} [l.NeBot] [l.IsCountablyGenerated] {π : A →⋆ₐ[ℂ] (E →L[ℂ] E)} {ω : A →ₚ[ℂ] ℂ}
  {τ : ℝ → A →⋆ₐ[ℂ] A} {Ω : I → E} {N : I → UnitaryFlow E} (h : IsVacuumLimit l π ω τ Ω N)
  {δ : Submodule ℂ (A × A)} (hδ : IsSymmetricRelation ω δ)
  (hOC : ∀ p ∈ δ, ∀ᶠ i in l, (π p.1 (Ω i), π p.2 (Ω i)) ∈ (N i).generator.graph)

/-- **The gap integral of the limit from approximate vectors**: if `‖y_i - X Ω_i‖ → 0` and the
parts of the `y_i` orthogonal to `Ω_i` satisfy the condition of
`ManyBody.UnitaryFlow.im_nonpos_of_gap`, then so does the part of `X Ω` orthogonal to the vacuum. -/
theorem im_gapIntegral_nonpos (h1 : (1, 0) ∈ δ) {Δ : ℝ} {X : A} {y : I → E}
    (hy : Tendsto (fun i ↦ y i - π X (Ω i)) l (𝓝 0))
    (hy' : ∀ᶠ i in l, ((N i).gapIntegral Δ (y i - ⟪Ω i, y i⟫_ℂ • Ω i)).im ≤ 0) :
    ((h.isStateFlow hδ hOC).unitaryFlow.gapIntegral Δ
      (gnsVector ω X - ⟪gnsVector ω 1, gnsVector ω X⟫_ℂ • gnsVector ω 1)).im ≤ 0 := by
  have h2 := h.tendsto_gapIntegral hδ hOC h1 Δ X
  have h3 : Tendsto (fun i ↦ (N i).gapIntegral Δ (y i - ⟪Ω i, y i⟫_ℂ • Ω i) -
      (N i).gapIntegral Δ (π X (Ω i) - ⟪Ω i, π X (Ω i)⟫_ℂ • Ω i)) l (𝓝 0) := by
    have h4 : ∀ i (z : E), ‖z - ⟪Ω i, z⟫_ℂ • Ω i‖ ≤ 2 * ‖z‖ := fun i z ↦ by
      refine (norm_sub_le _ _).trans ?_
      have h5 := norm_inner_le_norm (𝕜 := ℂ) (Ω i) z
      rw [h.norm_eq_one, one_mul] at h5
      rw [norm_smul, h.norm_eq_one, mul_one]
      linarith
    have h5 : ∀ i, ‖π X (Ω i)‖ ≤ ‖π X‖ := fun i ↦ by
      have h6 := (π X).le_opNorm (Ω i)
      rwa [h.norm_eq_one, mul_one] at h6
    have h6 : Tendsto (fun i ↦ (2 * (‖y i - π X (Ω i)‖ + ‖π X‖) + 2 * ‖π X‖) *
        (2 * ‖y i - π X (Ω i)‖)) l (𝓝 0) := by
      have h7 := hy.norm
      rw [norm_zero] at h7
      have h8 := (((h7.add_const ‖π X‖).const_mul 2).add_const (2 * ‖π X‖)).mul (h7.const_mul 2)
      simpa using h8
    refine squeeze_zero_norm (fun i ↦ ?_) h6
    refine ((N i).norm_gapIntegral_sub_le Δ _ _).trans ?_
    have h7 : y i - ⟪Ω i, y i⟫_ℂ • Ω i - (π X (Ω i) - ⟪Ω i, π X (Ω i)⟫_ℂ • Ω i) =
        (y i - π X (Ω i)) - ⟪Ω i, y i - π X (Ω i)⟫_ℂ • Ω i := by
      rw [inner_sub_right]
      module
    have h8 : ‖y i‖ ≤ ‖y i - π X (Ω i)‖ + ‖π X‖ :=
      (norm_le_norm_sub_add (y i) (π X (Ω i))).trans (add_le_add_right (h5 i) _)
    rw [h7]
    refine mul_le_mul (add_le_add ((h4 i _).trans (by linarith)) ((h4 i _).trans ?_))
      (h4 i _) (norm_nonneg _) (by positivity)
    linarith [h5 i]
  have h4 := h3.add h2
  simp only [sub_add_cancel, zero_add] at h4
  exact le_of_tendsto ((Complex.continuous_im.tendsto _).comp h4) hy'

/-- **The gap in a sector of the limit.** Let `K` be a closed subspace, preserved by the dynamics of
the limit, that contains the vacuum and is spanned by the vectors `X Ω`, `X ∈ S`. If for `X ∈ S`
there are vectors `x_i` with `‖x_i - X Ω_i‖ → 0` that satisfy the condition of
`ManyBody.UnitaryFlow.im_nonpos_of_gap` for a gap `Δ`, then the generator of the restriction to `K`
has `0` as a simple eigenvalue and the rest of its spectrum in `[Δ, ∞)`. -/
theorem isGappedOperator_restrict (h1 : (1, 0) ∈ δ) {Δ : ℝ} (hΔ : 0 < Δ) {K : Submodule ℂ ω.GNS}
    [CompleteSpace K] (hVK : (h.isStateFlow hδ hOC).unitaryFlow.Preserves K)
    (hK1 : gnsVector ω 1 ∈ K) {S : Set A} (hSK : ∀ X ∈ S, gnsVector ω X ∈ K)
    (hS : (K : Set ω.GNS) ⊆ closure (gnsVector ω '' S))
    (hgap : ∀ X ∈ S, ∃ x : I → E, Tendsto (fun i ↦ x i - π X (Ω i)) l (𝓝 0) ∧
      ∀ᶠ i in l, ((N i).gapIntegral Δ (x i - ⟪Ω i, x i⟫_ℂ • Ω i)).im ≤ 0) :
    IsGappedOperator (UnitaryFlow.restrict hVK).generator 0 Δ := by
  have hω := norm_gnsVector_one ω h.apply_one
  have h0 : (gnsVector ω 1, 0) ∈ (h.isStateFlow hδ hOC).unitaryFlow.generator.graph := by
    have h2 := (h.isStateFlow hδ hOC).mem_generator_graph (h.sub_eq_integral (hOC _ h1))
    rwa [map_zero] at h2
  set Ω' : K := ⟨gnsVector ω 1, hK1⟩ with hΩ'
  refine UnitaryFlow.isGappedOperator_generator (Ω := Ω') hω
    ((UnitaryFlow.mem_generator_graph_restrict hVK).2 h0) hΔ
    (S := {x | ∃ X ∈ S, gnsVector ω X = x}) (fun x ↦ ?_) ?_
  · refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    obtain ⟨_, ⟨X, hX, rfl⟩, h2⟩ := Metric.mem_closure_iff.1 (hS x.property) ε hε
    exact ⟨⟨_, hSK X hX⟩, ⟨X, hX, rfl⟩, h2⟩
  rintro x ⟨X, hX, hXx⟩
  rw [UnitaryFlow.gapIntegral_restrict]
  change (UnitaryFlow.gapIntegral _ Δ ((x : ω.GNS) - ⟪gnsVector ω 1, (x : ω.GNS)⟫_ℂ •
    gnsVector ω 1)).im ≤ 0
  rw [← hXx]
  obtain ⟨y, hy, hy'⟩ := hgap X hX
  exact h.im_gapIntegral_nonpos hδ hOC h1 hy hy'

end IsVacuumLimit

/-! ### The sector of a space of observables -/

section Sector

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **The sector of a space `S` of observables**: the closed span of the vectors `X Ω`, `X ∈ S`, in
the Hilbert space of a state. -/
def gnsSector (ω : A →ₚ[ℂ] ℂ) (S : Submodule ℂ A) : Submodule ℂ ω.GNS :=
  (S.map (gnsVector ω)).topologicalClosure

variable {ω : A →ₚ[ℂ] ℂ} {S : Submodule ℂ A}

theorem gnsVector_mem_gnsSector {X : A} (hX : X ∈ S) : gnsVector ω X ∈ gnsSector ω S :=
  Submodule.le_topologicalClosure _ ⟨X, hX, rfl⟩

instance : CompleteSpace (gnsSector ω S) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The sector of a space of observables invariant under the dynamics is preserved. -/
theorem IsStateFlow.preserves_gnsSector {τ : ℝ → A →ₗ[ℂ] A} (h : IsStateFlow ω τ)
    (hS : ∀ t, ∀ X ∈ S, τ t X ∈ S) : h.unitaryFlow.Preserves (gnsSector ω S) :=
  UnitaryFlow.Preserves.topologicalClosure (by
    rintro t _ ⟨X, hX, rfl⟩
    rw [h.unitaryFlow_gnsVector]
    exact ⟨_, hS _ _ hX, rfl⟩)

/-- **The gap in the sector of a space of observables** that contains `1` and is invariant under the
dynamics of the limit. -/
theorem IsVacuumLimit.isGappedOperator_gnsSector {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {I : Type*} {l : Filter I} [l.NeBot]
    [l.IsCountablyGenerated] {π : A →⋆ₐ[ℂ] (E →L[ℂ] E)} {τ : ℝ → A →⋆ₐ[ℂ] A} {Ω : I → E}
    {N : I → UnitaryFlow E} (h : IsVacuumLimit l π ω τ Ω N) {δ : Submodule ℂ (A × A)}
    (hδ : IsSymmetricRelation ω δ)
    (hOC : ∀ p ∈ δ, ∀ᶠ i in l, (π p.1 (Ω i), π p.2 (Ω i)) ∈ (N i).generator.graph)
    (h1 : (1, 0) ∈ δ) {Δ : ℝ} (hΔ : 0 < Δ) (hS1 : 1 ∈ S)
    (hVK : (h.isStateFlow hδ hOC).unitaryFlow.Preserves (gnsSector ω S))
    (hgap : ∀ X ∈ S, ∃ x : I → E, Tendsto (fun i ↦ x i - π X (Ω i)) l (𝓝 0) ∧
      ∀ᶠ i in l, ((N i).gapIntegral Δ (x i - ⟪Ω i, x i⟫_ℂ • Ω i)).im ≤ 0) :
    IsGappedOperator (UnitaryFlow.restrict hVK).generator 0 Δ :=
  h.isGappedOperator_restrict hδ hOC h1 hΔ hVK (gnsVector_mem_gnsSector hS1)
    (S := (S : Set A)) (fun _ hX ↦ gnsVector_mem_gnsSector hX) subset_rfl hgap

end Sector

end ManyBody

end
