/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FlowGenerator
import LGTLean.Net.GeneratorClosure
import LGTLean.Net.GroundVectorCommutator

/-!
# The unitary group normalized by the energy of the ground vector

Let `H` be a Hamiltonian that is diagonal up to bounded symmetric terms, `U t = e^{-itH}` its
unitary group and `Ω` a ground vector with the energy `E₀`. The group
`e^{-it(H - E₀)} = e^{itE₀} U t` (`ManyBody.UnitaryFlow.rotate`) leaves `Ω` fixed. For its
self-adjoint generator `K = H - E₀`:

* `K Ω = 0` (`ManyBody.IsGroundVector.mem_generator_graph`);
* `K A Ω = [H, A] Ω`, if the commutator of the bounded operator `A` is bounded
  (`ManyBody.IsBoundedCommutator.mem_generator_graph`);
* if `H` has the gap `δ` above approximate ground vectors, then
  `δ (‖x‖² - |⟨Ω, x⟩|²) ≤ Re ⟨x, K x⟩` on the whole domain of `K`
  (`ManyBody.IsGroundVector.gap_le_generator`).

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology LGT
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

namespace UnitaryFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem norm_phase (r t : ℝ) : ‖Complex.exp ((r * t : ℝ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- **A shift of the energy**: the unitary group `e^{irt} V t`. -/
def rotate (V : UnitaryFlow E) (r : ℝ) : UnitaryFlow E where
  toFun t :=
    { toLinearMap := Complex.exp ((r * t : ℝ) * Complex.I) • (V t).toLinearMap
      norm_map' := fun x ↦ by
        change ‖Complex.exp ((r * t : ℝ) * Complex.I) • V t x‖ = ‖x‖
        rw [norm_smul, norm_phase, one_mul, LinearIsometry.norm_map] }
  map_zero' x := by
    change Complex.exp ((r * 0 : ℝ) * Complex.I) • V 0 x = x
    simp
  map_add' s t x := by
    change Complex.exp ((r * (s + t) : ℝ) * Complex.I) • V (s + t) x =
      Complex.exp ((r * s : ℝ) * Complex.I) • V s (Complex.exp ((r * t : ℝ) * Complex.I) • V t x)
    rw [map_smul, smul_smul, ← Complex.exp_add, V.map_add]
    congr 2
    push_cast
    ring
  continuous' x := by
    change Continuous fun t ↦ Complex.exp ((r * t : ℝ) * Complex.I) • V t x
    exact (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp ((r * t : ℝ) * Complex.I)).smul
      (V.continuous x)

theorem rotate_apply (V : UnitaryFlow E) (r t : ℝ) (x : E) :
    V.rotate r t x = Complex.exp ((r * t : ℝ) * Complex.I) • V t x := rfl

variable [CompleteSpace E] {V : UnitaryFlow E}

omit [CompleteSpace E] in
/-- The generator of `e^{irt} V t` is that of `V t` minus `r`. -/
theorem mem_generator_graph_rotate (r : ℝ) {x y : E} (h : (x, y) ∈ V.generator.graph) :
    (x, y - (r : ℂ) • x) ∈ (V.rotate r).generator.graph := by
  rw [mem_generator_graph] at h ⊢
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.exp ((r * t : ℝ) * Complex.I)) (r * Complex.I) 0 := by
    have h2 : HasDerivAt (fun t : ℝ ↦ ((r * t : ℝ) : ℂ) * Complex.I) ((r : ℂ) * Complex.I) 0 := by
      have h3 : HasDerivAt (fun t : ℝ ↦ r * t) r 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul r
      exact h3.ofReal_comp.mul_const _
    simpa using h2.cexp
  have h2 := h1.smul (V.mem_generatorGraph.1 h)
  refine (V.rotate r).mem_generatorGraph.2 ?_
  change HasDerivAt (fun t ↦ Complex.exp ((r * t : ℝ) * Complex.I) • V t x)
    (-Complex.I • (y - (r : ℂ) • x)) 0
  convert h2 using 1
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, UnitaryFlow.map_zero]
  module

omit [CompleteSpace E] in
theorem rotate_rotate_neg (r : ℝ) : (V.rotate r).rotate (-r) = V := by
  refine UnitaryFlow.ext fun t x ↦ ?_
  rw [rotate_apply, rotate_apply, smul_smul, ← Complex.exp_add]
  simp

omit [CompleteSpace E] in
theorem mem_generator_graph_of_rotate (r : ℝ) {x y : E}
    (h : (x, y) ∈ (V.rotate r).generator.graph) : (x, y + (r : ℂ) • x) ∈ V.generator.graph := by
  have h1 := mem_generator_graph_rotate (-r) h
  rwa [rotate_rotate_neg, Complex.ofReal_neg, neg_smul, sub_neg_eq_add] at h1

/-- A vector in the kernel of the generator is fixed. -/
theorem apply_eq_of_mem_graph {x : E} (h : (x, 0) ∈ V.generator.graph) (t : ℝ) : V t x = x := by
  rw [mem_generator_graph, smul_zero, mem_generatorGraph_iff_integral] at h
  have h1 := h t
  simp only [map_zero, intervalIntegral.integral_zero] at h1
  exact sub_eq_zero.1 h1

end UnitaryFlow

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M} {H : Module.End ℂ M}
  {E₀ : ℝ} {Ω : ℓ²(κ, ℂ)} {τ : Type*} [Fintype τ] {ω : κ → ℝ} {T : τ → Module.End ℂ M} {c : τ → ℝ}
  {U : UnitaryFlow ℓ²(κ, ℂ)}

/-- The closure of the Hamiltonian is part of the generator. -/
theorem IsGeneratedBy.mem_generator_graph (hU : IsGeneratedBy b U H) {x y : ℓ²(κ, ℂ)}
    (h : (x, y) ∈ closure (Set.range fun x ↦ (toL2 b x, toL2 b (H x)))) :
    (x, y) ∈ U.generator.graph := by
  rw [UnitaryFlow.mem_generator_graph]
  exact closure_minimal (t := {p : ℓ²(κ, ℂ) × ℓ²(κ, ℂ) | (p.1, -Complex.I • p.2) ∈
    U.generatorGraph}) (by rintro _ ⟨x, rfl⟩; exact hU x)
    (U.isClosed_generatorGraph.preimage (by fun_prop :
      Continuous fun p : ℓ²(κ, ℂ) × ℓ²(κ, ℂ) ↦ (p.1, -Complex.I • p.2))) h

/-- The generator is the closure of the Hamiltonian. -/
theorem IsDiagonalAddTerms.mem_closure_of_mem_generator (hH : IsDiagonalAddTerms b H ω T c)
    (hU : IsGeneratedBy b U H) {x y : ℓ²(κ, ℂ)} (h : (x, y) ∈ U.generator.graph) :
    (x, y) ∈ closure (Set.range fun x ↦ (toL2 b x, toL2 b (H x))) :=
  hH.mem_closure_graph fun m ↦
    (UnitaryFlow.inner_comm_of_mem_graph h
      (hU.mem_generator_graph (subset_closure ⟨m, rfl⟩))).symm

/-- **The ground vector has energy zero** for the normalized unitary group. -/
theorem IsGroundVector.mem_generator_graph (hΩ : IsGroundVector b H E₀ Ω)
    (hU : IsGeneratedBy b U H) : (Ω, 0) ∈ (U.rotate E₀).generator.graph := by
  have h1 := UnitaryFlow.mem_generator_graph_rotate E₀ (hU.mem_generator_graph hΩ.mem_closure)
  rwa [sub_self] at h1

/-- **`(H - E₀) A Ω = [H, A] Ω`** for the generator of the normalized unitary group. -/
theorem IsBoundedCommutator.mem_generator_graph {A C : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (h : IsBoundedCommutator b H A C) (hH : IsDiagonalAddTerms b H ω T c)
    (hΩ : IsGroundVector b H E₀ Ω) (hU : IsGeneratedBy b U H) :
    (A Ω, C Ω) ∈ (U.rotate E₀).generator.graph := by
  have h1 := UnitaryFlow.mem_generator_graph_rotate E₀
    (hU.mem_generator_graph (h.mem_closure_graph hH hΩ))
  rwa [add_sub_cancel_right] at h1

/-- **The gap of the generator** of the normalized unitary group, on its whole domain, if `H` has
the gap `δ` above approximate ground vectors. -/
theorem IsGroundVector.gap_le_generator (hΩ : IsGroundVector b H E₀ Ω)
    (hH : IsDiagonalAddTerms b H ω T c) (hU : IsGeneratedBy b U H) {ι : Type*} {l : Filter ι}
    [l.NeBot] {χ : ι → ℓ²(κ, ℂ)} (hχ : ∀ i, ‖χ i‖ = 1) {E : ι → ℝ} (hE : ∀ i, E₀ ≤ E i) {δ : ℝ}
    (hδ : 0 < δ) (hgap : ∀ x : M, ∀ᶠ i in l, E i * ‖toL2 b x‖ ^ 2 +
      δ * (‖toL2 b x‖ ^ 2 - ‖⟪χ i, toL2 b x⟫_ℂ‖ ^ 2) ≤ (basisInner b x (H x)).re)
    {x y : ℓ²(κ, ℂ)} (h : (x, y) ∈ (U.rotate E₀).generator.graph) :
    δ * (‖x‖ ^ 2 - ‖⟪Ω, x⟫_ℂ‖ ^ 2) ≤ (⟪x, y⟫_ℂ).re := by
  have h1 := hΩ.gap_le_of_mem_closure hχ hE hδ hgap
    (hH.mem_closure_of_mem_generator hU (UnitaryFlow.mem_generator_graph_of_rotate E₀ h))
  have h2 : (⟪x, (E₀ : ℂ) • x⟫_ℂ).re = E₀ * ‖x‖ ^ 2 := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
    norm_cast
  rw [inner_add_right, Complex.add_re, h2] at h1
  linarith

end ManyBody

end
