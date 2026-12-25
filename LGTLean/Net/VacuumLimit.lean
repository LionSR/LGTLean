/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GeneratorGap
import LGTLean.Net.GNSFlow
import LGTLean.Net.GroundFlow
import LGTLean.Net.OnSiteDynamics

/-!
# Limits of vacua and their Hamiltonians

Let `A` be a C*-algebra acting on a Hilbert space `E`, let `N_i` be unitary groups on `E`,
`N_i t = e^{-itK_i}`, and `Ω_i` unit vectors with `K_i Ω_i = 0`, such as the vacua of finite
systems of growing size with their normalized dynamics. We assume that in the limit
(`ManyBody.IsVacuumLimit`)

* `⟨Ω_i, X Ω_i⟩ → ω(X)` for `X ∈ A`, and
* `e^{itK_i} X e^{-itK_i} → τ_t(X)` in the norm for `X ∈ A` and every `t`,

where `τ` is a one-parameter group of automorphisms of `A`. Then

* `ω` is invariant, `ω(τ_t(X)) = ω(X)` (`ManyBody.IsVacuumLimit.apply_eq`);
* the correlation functions converge, `⟨Y Ω_i, N_i t X Ω_i⟩ → ω(Y* τ_{-t}(X))`
  (`ManyBody.IsVacuumLimit.tendsto_inner`);
* if `δ` is a symmetric relation in `ω` with `K_i O Ω_i = C Ω_i` eventually for `(O, C) ∈ δ`, then
  `τ` is implemented by a strongly continuous unitary group in the representation of `ω`
  (`ManyBody.IsVacuumLimit.isStateFlow`), and its self-adjoint generator extends the symmetric
  operator `O Ω ↦ C Ω` (`ManyBody.IsVacuumLimit.gnsHamiltonian_le`). No continuity of `τ_t(X)` in
  `t` is assumed;
* **a uniform gap survives**: if the `K_i` have the gap `Δ` above `Ω_i` on vectors `X Ω_i`, the
  generator has `0` as a simple eigenvalue and the rest of its spectrum in `[Δ, ∞)`
  (`ManyBody.IsVacuumLimit.isGappedOperator`).

The gap is passed to the limit through the correlation functions (`LGTLean.Net.GeneratorGap`). It
is a statement about the whole domain of the generator; no core is needed.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter MeasureTheory Set Topology
open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace ManyBody

variable {A : Type*} [CStarAlgebra A] [PartialOrder A]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {I : Type*}

/-- The correlation function of the part of `x` orthogonal to a fixed unit vector. -/
theorem UnitaryFlow.inner_sub_smul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (W : UnitaryFlow F) {v x : F} (hv : ‖v‖ = 1) (hW : ∀ t, W t v = v) (t : ℝ) :
    ⟪x - ⟪v, x⟫_ℂ • v, W t (x - ⟪v, x⟫_ℂ • v)⟫_ℂ = ⟪x, W t x⟫_ℂ - (‖⟪v, x⟫_ℂ‖ ^ 2 : ℝ) := by
  have h1 : ⟪v, W t x⟫_ℂ = ⟪v, x⟫_ℂ := by
    have h2 := W.inner_apply_left (-t) v x
    rwa [hW, neg_neg, eq_comm] at h2
  have h3 : ⟪v, v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]
    simp
  have h4 : ⟪v, x⟫_ℂ * ⟪x, v⟫_ℂ = ((‖⟪v, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm x v, Complex.mul_conj', Complex.ofReal_pow]
  rw [map_sub, map_smul, hW, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
    inner_smul_left, inner_smul_right, inner_smul_right, h1, h3, h4]
  ring

/-! ### Transport by an isometry -/

namespace UnitaryFlow

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {U : UnitaryFlow F}
  {W : UnitaryFlow E} {J : F →ₗᵢ[ℂ] E} (hJ : ∀ t x, J (U t x) = W t (J x))
include hJ

omit [CompleteSpace E] in
/-- An isometry that intertwines two unitary groups maps the generator into the generator. -/
theorem mem_generator_graph_map {x y : F} (h : (x, y) ∈ U.generator.graph) :
    (J x, J y) ∈ W.generator.graph := by
  rw [mem_graph_generator] at h ⊢
  have h1 := ((J.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt (x := U 0 x)).comp_hasDerivAt
    (0 : ℝ) (U.mem_generatorGraph.1 h)
  refine W.mem_generatorGraph.2 ?_
  convert h1 using 1
  · exact funext fun t ↦ (hJ t x).symm
  · exact (map_smul J _ _).symm

omit [CompleteSpace E] in
theorem gapIntegral_map (Δ : ℝ) (x : F) : W.gapIntegral Δ (J x) = U.gapIntegral Δ x := by
  simp only [gapIntegral, ← hJ, LinearIsometry.inner_map_map]

end UnitaryFlow

omit [CompleteSpace E] in
/-- A shift of the energy does not change the Heisenberg picture. -/
theorem UnitaryFlow.conj_rotate (W : UnitaryFlow E) (r t : ℝ) (X : E →L[ℂ] E) :
    (W.rotate r).conj t X = W.conj t X := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [conj_apply, conj_apply, rotate_apply, rotate_apply, map_smul, map_smul, smul_smul,
    ← Complex.exp_add]
  simp

/-! ### The limit -/

omit [CompleteSpace E] in
/-- The gap integral of the part of `x` orthogonal to a fixed unit vector. -/
theorem UnitaryFlow.gapIntegral_sub_smul (W : UnitaryFlow E) {v x : E} (hv : ‖v‖ = 1)
    (hW : ∀ t, W t v = v) (Δ : ℝ) : W.gapIntegral Δ (x - ⟪v, x⟫_ℂ • v) =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-((1 - Complex.I * Δ) * t)) *
        (⟪x, W t x⟫_ℂ - (‖⟪v, x⟫_ℂ‖ ^ 2 : ℝ)) := by
  simp only [UnitaryFlow.gapIntegral, W.inner_sub_smul hv hW]

/-- **A limit of vacua**: unitary groups `N_i` with fixed unit vectors `Ω_i`, whose expectation
values converge to those of `ω` and whose evolutions of the elements of `A` converge in the norm to
`τ`. -/
structure IsVacuumLimit (l : Filter I) (π : A →⋆ₐ[ℂ] (E →L[ℂ] E)) (ω : A →ₚ[ℂ] ℂ)
    (τ : ℝ → A →⋆ₐ[ℂ] A) (Ω : I → E) (N : I → UnitaryFlow E) : Prop where
  /-- The vacua are unit vectors. -/
  norm_eq_one : ∀ i, ‖Ω i‖ = 1
  /-- The vacua are fixed. -/
  fixed : ∀ i t, N i t (Ω i) = Ω i
  /-- The expectation values converge. -/
  tendsto_state : ∀ X, Tendsto (fun i ↦ ⟪Ω i, π X (Ω i)⟫_ℂ) l (𝓝 (ω X))
  /-- The evolutions converge. -/
  tendsto_flow : ∀ t X, Tendsto (fun i ↦ (N i).conj t (π X)) l (𝓝 (π (τ t X)))
  /-- At time zero nothing happens. -/
  zero : ∀ X, τ 0 X = X
  /-- The group law. -/
  add : ∀ s t X, τ (s + t) X = τ s (τ t X)

namespace IsVacuumLimit

variable {l : Filter I} {π : A →⋆ₐ[ℂ] (E →L[ℂ] E)} {ω : A →ₚ[ℂ] ℂ} {τ : ℝ → A →⋆ₐ[ℂ] A}
  {Ω : I → E} {N : I → UnitaryFlow E} (h : IsVacuumLimit l π ω τ Ω N)
include h

theorem norm_inner_le (i : I) (Z : E →L[ℂ] E) : ‖⟪Ω i, Z (Ω i)⟫_ℂ‖ ≤ ‖Z‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  have h1 := Z.le_opNorm (Ω i)
  rwa [h.norm_eq_one, one_mul, ← mul_one ‖Z‖, ← h.norm_eq_one i]

/-- The expectation values of a convergent family converge. -/
theorem tendsto_of_tendsto {Z : I → E →L[ℂ] E} {X : A} (hZ : Tendsto Z l (𝓝 (π X))) :
    Tendsto (fun i ↦ ⟪Ω i, Z i (Ω i)⟫_ℂ) l (𝓝 (ω X)) := by
  have h1 : Tendsto (fun i ↦ ⟪Ω i, (Z i - π X) (Ω i)⟫_ℂ) l (𝓝 0) :=
    squeeze_zero_norm (fun i ↦ h.norm_inner_le i _) (tendsto_iff_norm_sub_tendsto_zero.1 hZ)
  have h2 := h1.add (h.tendsto_state X)
  rw [zero_add] at h2
  refine h2.congr fun i ↦ ?_
  rw [← inner_add_right, sub_apply, sub_add_cancel]

/-- The correlation functions of the finite systems. -/
theorem inner_apply (i : I) (t : ℝ) (X Y : A) :
    ⟪π Y (Ω i), N i t (π X (Ω i))⟫_ℂ =
      ⟪Ω i, (π (star Y) * (N i).conj (-t) (π X)) (Ω i)⟫_ℂ := by
  rw [mul_apply_eq_comp, UnitaryFlow.conj_apply, neg_neg, h.fixed, map_star,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- **The correlation functions converge.** -/
theorem tendsto_inner (t : ℝ) (X Y : A) :
    Tendsto (fun i ↦ ⟪π Y (Ω i), N i t (π X (Ω i))⟫_ℂ) l (𝓝 (ω (star Y * τ (-t) X))) := by
  simp only [h.inner_apply]
  refine h.tendsto_of_tendsto ?_
  rw [map_mul]
  exact (h.tendsto_flow (-t) X).const_mul _

variable [l.NeBot]

/-- **The limit state is invariant.** -/
theorem apply_eq (t : ℝ) (X : A) : ω (τ t X) = ω X := by
  refine tendsto_nhds_unique (h.tendsto_of_tendsto (h.tendsto_flow t X))
    ((h.tendsto_state X).congr fun i ↦ ?_)
  rw [UnitaryFlow.conj_apply, h.fixed, ← (N i).inner_apply_left, h.fixed]

theorem apply_one : ω 1 = 1 := by
  refine tendsto_nhds_unique (h.tendsto_state 1) (tendsto_const_nhds.congr fun i ↦ ?_)
  rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, h.norm_eq_one]
  simp

variable [l.IsCountablyGenerated]

/-- **The equation of motion in the limit.** If `K_i O Ω_i = C Ω_i` eventually, then
`ω(Y* τ_t(O)) - ω(Y* O) = i ∫_0^t ω(Y* τ_s(C)) ds`. -/
theorem sub_eq_integral {O C : A} (hOC : ∀ᶠ i in l, (π O (Ω i), π C (Ω i)) ∈ (N i).generator.graph)
    (Y : A) (t : ℝ) : ω (star Y * τ t O) - ω (star Y * O) =
      Complex.I * ∫ s in (0 : ℝ)..t, ω (star Y * τ s C) := by
  have hlim : ∀ (X : A) (s : ℝ), Tendsto (fun i ↦ ⟪π Y (Ω i), N i (-s) (π X (Ω i))⟫_ℂ) l
      (𝓝 (ω (star Y * τ s X))) := fun X s ↦ by simpa using h.tendsto_inner (-s) X Y
  -- the integrals converge
  have h1 : Tendsto (fun i ↦ ∫ s in (0 : ℝ)..t, ⟪π Y (Ω i), N i (-s) (π C (Ω i))⟫_ℂ) l
      (𝓝 (∫ s in (0 : ℝ)..t, ω (star Y * τ s C))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ ‖π Y‖ * ‖π C‖) (Eventually.of_forall fun i ↦ ?_)
      (Eventually.of_forall fun i ↦ .of_forall fun s _ ↦ ?_) intervalIntegrable_const
      (.of_forall fun s _ ↦ hlim C s)
    · exact (continuous_const.inner (((N i).continuous (π C (Ω i))).comp
        continuous_neg)).aestronglyMeasurable
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [LinearIsometry.norm_map]
      have h2 := (π Y).le_opNorm (Ω i)
      have h3 := (π C).le_opNorm (Ω i)
      rw [h.norm_eq_one, mul_one] at h2 h3
      gcongr
  have h0 := hlim O 0
  rw [h.zero] at h0
  refine tendsto_nhds_unique ((hlim O t).sub h0) ((h1.const_mul Complex.I).congr' ?_)
  filter_upwards [hOC] with i hi
  rw [UnitaryFlow.mem_graph_generator, UnitaryFlow.mem_generatorGraph_iff_integral] at hi
  have h2 := (innerSL ℂ (π Y (Ω i))).intervalIntegral_comp_comm
    (((N i).continuous (-Complex.I • π C (Ω i))).intervalIntegrable (μ := volume) 0 (-t))
  simp only [innerSL_apply_apply] at h2
  rw [neg_zero, UnitaryFlow.map_zero, ← inner_sub_right, hi, ← h2]
  simp only [map_smul, inner_smul_right]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_neg fun s ↦ ⟪π Y (Ω i), N i s (π C (Ω i))⟫_ℂ, neg_zero,
    intervalIntegral.integral_symm (-t) 0]
  ring

variable [StarOrderedRing A] {δ : Submodule ℂ (A × A)} (hδ : IsSymmetricRelation ω δ)
  (hOC : ∀ p ∈ δ, ∀ᶠ i in l, (π p.1 (Ω i), π p.2 (Ω i)) ∈ (N i).generator.graph)
include hδ hOC

/-- **The dynamics is implemented by a strongly continuous unitary group** in the representation of
the limit state. -/
theorem isStateFlow : IsStateFlow ω fun t ↦ (τ t).toAlgHom.toLinearMap where
  zero := h.zero
  add := h.add
  inner t X Y := by
    change ω (star (τ t X) * τ t Y) = _
    rw [← map_star, ← map_mul, h.apply_eq]
  continuousAt := by
    refine hδ.dense.mono ?_
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨p.1, ?_, rfl⟩
    change Tendsto (fun t ↦ ω (star p.1 * τ t p.1)) (𝓝 0) (𝓝 (ω (star p.1 * p.1)))
    have h1 : ∀ s, ‖ω (star p.1 * τ s p.2)‖ ≤ ‖π p.1‖ * ‖π p.2‖ := fun s ↦ by
      refine le_of_tendsto (h.tendsto_inner (-s) p.2 p.1).norm (.of_forall fun i ↦ ?_) |>.trans_eq'
        (by rw [neg_neg])
      refine (norm_inner_le_norm _ _).trans ?_
      rw [LinearIsometry.norm_map]
      have h2 := (π p.1).le_opNorm (Ω i)
      have h3 := (π p.2).le_opNorm (Ω i)
      rw [h.norm_eq_one, mul_one] at h2 h3
      gcongr
    have h2 : Tendsto (fun t : ℝ ↦ ‖π p.1‖ * ‖π p.2‖ * |t|) (𝓝 0) (𝓝 0) := by
      have h3 : Continuous fun t : ℝ ↦ ‖π p.1‖ * ‖π p.2‖ * |t| := by fun_prop
      simpa using h3.tendsto 0
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) h2)
    rw [h.sub_eq_integral (hOC p hp) p.1 t, norm_mul, Complex.norm_I, one_mul]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      fun s _ ↦ h1 s

/-- **The generator extends the symmetric operator** `O Ω ↦ C Ω` for `(O, C) ∈ δ`. -/
theorem gnsHamiltonian_le :
    gnsHamiltonian ω δ ≤ (h.isStateFlow hδ hOC).unitaryFlow.generator :=
  (h.isStateFlow hδ hOC).gnsHamiltonian_le hδ fun p hp Y t ↦ h.sub_eq_integral (hOC p hp) Y t

/-- **The gap integrals converge**: for the part of `X Ω_i` orthogonal to `Ω_i`, they tend to the
one of the part of `X Ω` orthogonal to the vacuum. -/
theorem tendsto_gapIntegral (h1 : (1, 0) ∈ δ) (Δ : ℝ) (X : A) :
    Tendsto (fun i ↦ (N i).gapIntegral Δ (π X (Ω i) - ⟪Ω i, π X (Ω i)⟫_ℂ • Ω i)) l
      (𝓝 ((h.isStateFlow hδ hOC).unitaryFlow.gapIntegral Δ
        (gnsVector ω X - ⟪gnsVector ω 1, gnsVector ω X⟫_ℂ • gnsVector ω 1))) := by
  have hω := norm_gnsVector_one ω h.apply_one
  have h0 : (gnsVector ω 1, 0) ∈ (h.isStateFlow hδ hOC).unitaryFlow.generator.graph := by
    have h2 := (h.isStateFlow hδ hOC).mem_generator_graph (h.sub_eq_integral (hOC _ h1))
    rwa [map_zero] at h2
  set V := (h.isStateFlow hδ hOC).unitaryFlow with hV
  have hVt : ∀ t, ⟪gnsVector ω X, V t (gnsVector ω X)⟫_ℂ = ω (star X * τ (-t) X) := fun t ↦ by
    rw [hV, IsStateFlow.unitaryFlow_gnsVector, inner_gnsVector]
    rfl
  have hV1 : ⟪gnsVector ω 1, gnsVector ω X⟫_ℂ = ω X := by
    rw [inner_gnsVector, star_one, one_mul]
  rw [V.gapIntegral_sub_smul hω (UnitaryFlow.mem_generator_graph_zero_iff.1 h0), hV1]
  simp only [hVt]
  simp only [(N _).gapIntegral_sub_smul (h.norm_eq_one _) (h.fixed _)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ Real.exp (-t) * (‖π X‖ * ‖π X‖ + ‖π X‖ ^ 2)) (.of_forall fun i ↦ ?_)
    (.of_forall fun i ↦ .of_forall fun t ↦ ?_) ?_ (.of_forall fun t ↦ ?_)
  · refine Continuous.aestronglyMeasurable (.mul (by fun_prop)
      ((continuous_const.inner ((N i).continuous _)).sub continuous_const))
  · rw [norm_mul, Complex.norm_exp]
    have h2 : (-((1 - Complex.I * Δ) * t) : ℂ).re = -t := by simp
    rw [h2]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
      (Real.exp_nonneg _)
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [LinearIsometry.norm_map]
      have h3 := (π X).le_opNorm (Ω i)
      rw [h.norm_eq_one, mul_one] at h3
      gcongr
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h3 := h.norm_inner_le i (π X)
      gcongr
  · have h2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) := integrableOn_exp_neg_Ioi 0
    exact h2.mul_const _
  · refine ((h.tendsto_inner t X X).sub ?_).const_mul _
    exact (Complex.continuous_ofReal.tendsto _).comp ((h.tendsto_state X).norm.pow 2)

/-- **A uniform gap survives in the limit.** If for `X` in a set whose vectors `X Ω` are dense the
correlation functions of the vectors `y = X Ω_i - ⟨Ω_i, X Ω_i⟩ Ω_i` satisfy
`Im ∫_0^∞ e^{-t + iΔt} ⟨y, N_i t y⟩ dt ≤ 0` eventually, as they do if `K_i` has the gap `Δ` above
`Ω_i` (`ManyBody.UnitaryFlow.im_nonpos_of_gap`), then the generator of the limit has `0` as a simple
eigenvalue and the rest of its spectrum in `[Δ, ∞)`. -/
theorem isGappedOperator (h1 : (1, 0) ∈ δ) {Δ : ℝ} (hΔ : 0 < Δ) {S : Set A}
    (hS : Dense (gnsVector ω '' S))
    (hgap : ∀ X ∈ S, ∀ᶠ i in l,
      ((N i).gapIntegral Δ (π X (Ω i) - ⟪Ω i, π X (Ω i)⟫_ℂ • Ω i)).im ≤ 0) :
    IsGappedOperator (h.isStateFlow hδ hOC).unitaryFlow.generator 0 Δ := by
  have hω := norm_gnsVector_one ω h.apply_one
  have h0 : (gnsVector ω 1, 0) ∈ (h.isStateFlow hδ hOC).unitaryFlow.generator.graph := by
    have h2 := (h.isStateFlow hδ hOC).mem_generator_graph (h.sub_eq_integral (hOC _ h1))
    rwa [map_zero] at h2
  refine UnitaryFlow.isGappedOperator_generator hω h0 hΔ hS ?_
  rintro _ ⟨X, hX, rfl⟩
  exact le_of_tendsto ((Complex.continuous_im.tendsto _).comp (h.tendsto_gapIntegral hδ hOC h1 Δ X))
    (hgap X hX)

end IsVacuumLimit

end ManyBody

end
