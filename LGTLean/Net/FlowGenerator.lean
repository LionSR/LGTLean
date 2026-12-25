/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.KatoRellich
import LGTLean.Net.ProductFormula.GeneratorGraph
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The self-adjoint generator of a unitary group

Let `V t` be a strongly continuous unitary group on a Hilbert space (`ManyBody.UnitaryFlow`). There
is a self-adjoint operator `A` with `V t = e^{-itA}`: the operator with the graph
`{(x, y) | d/dt V t x = -i y at t = 0}` (`ManyBody.UnitaryFlow.generator`) is densely defined and
self-adjoint (`ManyBody.UnitaryFlow.isSelfAdjoint_generator`). This is the theorem of Stone.

*Proof.* For `Re z > 0` the vector `R_z y = ∫_0^∞ e^{-zt} V t y dt`
(`ManyBody.UnitaryFlow.laplace`) is in the domain of `A`, and `(z + iA) R_z y = y`
(`ManyBody.UnitaryFlow.laplace_mem_graph`). With the reversed group `V (-t)` it follows that `A + i`
and `A - i` are onto. As `A` is symmetric, it is self-adjoint.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

namespace UnitaryFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (V : UnitaryFlow E)

/-! ### The generator -/

/-- The pairs `(x, y)` with `d/dt V t x = -i y` at `t = 0`. -/
def hamiltonianGraph : Submodule ℂ (E × E) :=
  V.generatorGraph.comap (LinearMap.id.prodMap (-Complex.I • LinearMap.id))

variable {V} in
theorem mem_hamiltonianGraph {x y : E} :
    (x, y) ∈ V.hamiltonianGraph ↔ (x, -Complex.I • y) ∈ V.generatorGraph := Iff.rfl

/-- **The generator** `A` of the unitary group `V t = e^{-itA}`. -/
def generator : E →ₗ.[ℂ] E := V.hamiltonianGraph.toLinearPMap

variable {V}

theorem mem_generator_graph {x y : E} :
    (x, y) ∈ V.generator.graph ↔ (x, -Complex.I • y) ∈ V.generatorGraph := by
  rw [generator, Submodule.toLinearPMap_graph_eq]
  · rfl
  · rintro ⟨x, y⟩ hxy (rfl : x = 0)
    have h1 := snd_eq_of_mem (mem_hamiltonianGraph.1 hxy) V.generatorGraph.zero_mem
    exact (smul_eq_zero.1 h1).resolve_left (neg_ne_zero.2 Complex.I_ne_zero)

theorem mem_generator_graph' {x v : E} (h : (x, v) ∈ V.generatorGraph) :
    (x, Complex.I • v) ∈ V.generator.graph := by
  rw [mem_generator_graph, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  exact h

/-- **The generator is symmetric.** -/
theorem inner_comm_of_mem_graph {x y a b : E} (h : (x, y) ∈ V.generator.graph)
    (h' : (a, b) ∈ V.generator.graph) : ⟪b, x⟫_ℂ = ⟪a, y⟫_ℂ := by
  have h1 := (V.mem_generatorGraph.1 (mem_generator_graph.1 h'))
  have h2 := (V.mem_generatorGraph.1 (mem_generator_graph.1 h))
  have h3 := h1.inner ℂ h2
  simp only [LinearIsometry.inner_map_map, UnitaryFlow.map_zero] at h3
  have h4 := h3.unique (hasDerivAt_const (0 : ℝ) ⟪a, x⟫_ℂ)
  simp only [inner_smul_left, inner_smul_right, map_neg, Complex.conj_I] at h4
  have h5 : Complex.I * (⟪b, x⟫_ℂ - ⟪a, y⟫_ℂ) = 0 := by linear_combination h4
  exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left Complex.I_ne_zero)

theorem im_inner_eq_zero {x y : E} (h : (x, y) ∈ V.generator.graph) : (⟪x, y⟫_ℂ).im = 0 := by
  have h1 := congrArg Complex.im (inner_comm_of_mem_graph h h)
  rw [← inner_conj_symm, Complex.conj_im] at h1
  linarith

variable (V) in
/-- The group `V (-t)`. -/
def reverse : UnitaryFlow E where
  toFun t := V (-t)
  map_zero' x := by rw [neg_zero, V.map_zero]
  map_add' s t x := by rw [neg_add, V.map_add]
  continuous' x := (V.continuous x).comp continuous_neg

theorem reverse_apply (t : ℝ) (x : E) : V.reverse t x = V (-t) x := rfl

theorem mem_generatorGraph_reverse {x v : E} :
    (x, v) ∈ V.reverse.generatorGraph ↔ (x, -v) ∈ V.generatorGraph := by
  rw [mem_generatorGraph, mem_generatorGraph]
  constructor
  · intro h
    have h1 := HasDerivAt.scomp_of_eq (h := fun t : ℝ ↦ -t) (0 : ℝ) h (hasDerivAt_neg 0) (by simp)
    simpa [Function.comp_def, reverse_apply] using h1
  · intro h
    have h1 := HasDerivAt.scomp_of_eq (h := fun t : ℝ ↦ -t) (0 : ℝ) h (hasDerivAt_neg 0) (by simp)
    simpa [Function.comp_def, reverse_apply] using h1

/-! ### The resolvent -/

variable [CompleteSpace E]

variable (V) in
/-- **The resolvent as a Laplace transform**, `R_z y = ∫_0^∞ e^{-zt} V t y dt = (z + iA)⁻¹ y`. -/
def laplace (z : ℂ) (y : E) : E := ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) • V t y

omit [CompleteSpace E] in
theorem integrableOn_laplace {z : ℂ} (hz : 0 < z.re) (y : E) (c : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * t)) • V t y) (Ioi c) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hz) c).mul_const ‖y‖).mono'
    (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun t ↦ ?_)
  · exact (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(z * t))).smul (V.continuous y)
  · rw [norm_smul, (V t).norm_map, Complex.norm_exp]
    simp

/-- `(z + iA) R_z y = y`, in terms of the derivative of the group. -/
theorem laplace_mem_generatorGraph {z : ℂ} (hz : 0 < z.re) (y : E) :
    (V.laplace z y, z • V.laplace z y - y) ∈ V.generatorGraph := by
  set f : ℝ → E := fun t ↦ Complex.exp (-(z * t)) • V t y with hf
  have hfc : Continuous f :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(z * t))).smul (V.continuous y)
  have h1 : ∀ h : ℝ, V h (V.laplace z y) =
      Complex.exp (z * h) • (V.laplace z y - ∫ t in (0 : ℝ)..h, f t) := fun h ↦ by
    have h2 : V.laplace z y - ∫ t in (0 : ℝ)..h, f t = ∫ t in Ioi h, f t := by
      rw [laplace, ← intervalIntegral.integral_interval_add_Ioi (integrableOn_laplace hz y 0)
        (integrableOn_laplace hz y h), add_sub_cancel_left]
    have h3 : ∫ t in Ioi h, f t = ∫ t in Ioi (0 : ℝ), f (t + h) := by
      have h4 := (measurePreserving_add_right volume h).setIntegral_preimage_emb
        (measurableEmbedding_addRight h) f (Ioi h)
      rw [Set.preimage_add_const_Ioi, sub_self] at h4
      exact h4.symm
    rw [h2, h3, ← integral_smul]
    refine ((V h).toContinuousLinearMap.integral_comp_comm (integrableOn_laplace hz y 0)).symm.trans
      (integral_congr_ae (Eventually.of_forall fun t ↦ ?_))
    change V h (Complex.exp (-(z * t)) • V t y) =
      Complex.exp (z * h) • (Complex.exp (-(z * ((t + h : ℝ) : ℂ))) • V (t + h) y)
    rw [map_smul, smul_smul, ← Complex.exp_add, add_comm t h, V.map_add]
    congr 2
    push_cast
    ring
  rw [mem_generatorGraph]
  simp only [h1]
  have h2 : HasDerivAt (fun h : ℝ ↦ Complex.exp (z * h)) z 0 := by
    have h3 : HasDerivAt (fun h : ℝ ↦ z * (h : ℂ)) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul z
    simpa using h3.cexp
  have h3 : HasDerivAt (fun h : ℝ ↦ V.laplace z y - ∫ t in (0 : ℝ)..h, f t) (-f 0) 0 :=
    ((hfc.integral_hasStrictDerivAt 0 0).hasDerivAt).const_sub _
  have h4 := h2.smul h3
  convert h4 using 1
  simp [hf, sub_eq_neg_add]

theorem laplace_mem_graph {z : ℂ} (hz : 0 < z.re) (y : E) :
    (V.laplace z y, Complex.I • (z • V.laplace z y - y)) ∈ V.generator.graph :=
  mem_generator_graph' (laplace_mem_generatorGraph hz y)

/-- `R_z (z + iA) x = x` for `x` in the domain. -/
theorem laplace_apply_of_mem_graph {z : ℂ} (hz : 0 < z.re) {x y : E}
    (h : (x, y) ∈ V.generator.graph) : V.laplace z (z • x + Complex.I • y) = x := by
  set w := V.laplace z (z • x + Complex.I • y) - x with hw
  have h1 := Submodule.sub_mem _ (laplace_mem_graph hz (V := V) (z • x + Complex.I • y)) h
  have h2 : (w, (Complex.I * z) • w) ∈ V.generator.graph := by
    have e : (Complex.I * z) • w = Complex.I • (z • V.laplace z (z • x + Complex.I • y) -
        (z • x + Complex.I • y)) - y := by
      simp only [hw, smul_sub, smul_add, smul_smul, Complex.I_mul_I]
      module
    rw [e]
    exact h1
  have h3 := im_inner_eq_zero h2
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K] at h3
  have h4 : z.re * ‖w‖ ^ 2 = 0 := by
    rw [← h3]
    change _ = ((Complex.I * z) * ((‖w‖ : ℝ) : ℂ) ^ 2).im
    rw [← Complex.ofReal_pow, Complex.im_mul_ofReal]
    simp
  have h5 : ‖w‖ = 0 := by simpa [hz.ne'] using h4
  exact sub_eq_zero.1 (norm_eq_zero.1 h5)

theorem inner_laplace {z : ℂ} (hz : 0 < z.re) (x y : E) :
    ⟪x, V.laplace z y⟫_ℂ = ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) * ⟪x, V t y⟫_ℂ := by
  refine ((innerSL ℂ x).integral_comp_comm (integrableOn_laplace hz y 0)).symm.trans
    (integral_congr_ae (Eventually.of_forall fun t ↦ ?_))
  exact inner_smul_right _ _ _

omit [CompleteSpace E] in
theorem laplace_sub {z : ℂ} (hz : 0 < z.re) (x y : E) :
    V.laplace z (x - y) = V.laplace z x - V.laplace z y := by
  simp only [laplace, map_sub, smul_sub]
  exact integral_sub (integrableOn_laplace hz x 0) (integrableOn_laplace hz y 0)

/-- `Re z ‖R_z y‖ ≤ ‖y‖`. -/
theorem norm_laplace_le {z : ℂ} (hz : 0 < z.re) (y : E) : z.re * ‖V.laplace z y‖ ≤ ‖y‖ := by
  set x := V.laplace z y with hx
  have h1 := im_inner_eq_zero (laplace_mem_graph (V := V) hz y)
  rw [← hx, inner_smul_right, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K] at h1
  have h2 : z.re * ‖x‖ ^ 2 = (⟪x, y⟫_ℂ).re := by
    have h3 : (Complex.I * (z * ((‖x‖ ^ 2 : ℝ) : ℂ) - ⟪x, y⟫_ℂ)).im = 0 := by
      rw [← h1]
      push_cast
      rfl
    simp only [Complex.I_mul_im, Complex.sub_re, Complex.re_mul_ofReal] at h3
    linarith
  have h3 : (⟪x, y⟫_ℂ).re ≤ ‖x‖ * ‖y‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) x y)
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg y
  · refine le_of_mul_le_mul_left ?_ h0
    linarith [show ‖x‖ * (z.re * ‖x‖) = z.re * ‖x‖ ^ 2 by ring]

theorem continuous_laplace {z : ℂ} (hz : 0 < z.re) : Continuous (V.laplace z) := by
  refine continuous_iff_continuousAt.2 fun y ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : Tendsto (fun x ↦ z.re⁻¹ * ‖x - y‖) (𝓝 y) (𝓝 0) := by
    have : Continuous fun x ↦ z.re⁻¹ * ‖x - y‖ := by fun_prop
    simpa using this.tendsto y
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) h1
  rw [← laplace_sub hz, inv_mul_eq_div, le_div_iff₀ hz, mul_comm]
  exact norm_laplace_le hz _

/-! ### The theorem of Stone -/

variable (V) in
/-- The generator is densely defined. -/
theorem dense_domain_generator : Dense (V.generator.domain : Set E) := by
  have h : V.generator.domain.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro v hv
    have h1 := laplace_mem_graph (V := V) (z := 1) (by simp) v
    set x := V.laplace 1 v with hx
    have h2 := inner_comm_of_mem_graph h1 h1
    have h3 : ⟪x, v⟫_ℂ = 0 := hv x (LinearPMap.mem_domain_of_mem_graph h1)
    have h4 : ⟪v, x⟫_ℂ = 0 := by rw [← inner_conj_symm, h3, map_zero]
    simp only [one_smul, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, h3,
      h4, Complex.conj_I, sub_zero] at h2
    have h5 : (2 * Complex.I) * ⟪x, x⟫_ℂ = 0 := by linear_combination -h2
    have h6 : x = 0 := inner_self_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left (by simp))
    rw [h6] at h1
    have h7 := (V.generator).graph_fst_eq_zero_snd h1 rfl
    simpa using h7
  exact Submodule.dense_iff_topologicalClosure_eq_top.2 h

variable (V) in
/-- **Stone's theorem**: a strongly continuous unitary group has a self-adjoint generator. -/
theorem isSelfAdjoint_generator : IsSelfAdjoint V.generator := by
  refine isSelfAdjoint_of_surjective (μ := 1) V.dense_domain_generator
    (fun x y a b h h' ↦ inner_comm_of_mem_graph h h') (fun w ↦ ?_) fun w ↦ ?_
  · -- `(1 - iA) x = -i w` from the reversed group
    have h1 := laplace_mem_generatorGraph (V := V.reverse) (z := 1) (by simp) (-Complex.I • w)
    rw [mem_generatorGraph_reverse] at h1
    refine ⟨_, _, mem_generator_graph' h1, ?_⟩
    simp only [smul_neg, smul_sub, one_smul, smul_smul, Complex.ofReal_one, one_mul, mul_neg,
      Complex.I_mul_I]
    module
  · refine ⟨_, _, laplace_mem_graph (V := V) (z := 1) (by simp) (Complex.I • w), ?_⟩
    simp only [smul_sub, one_smul, smul_smul, Complex.ofReal_one, one_mul, Complex.I_mul_I]
    module

end UnitaryFlow

end ManyBody

end
