/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CompactResolvent
import LGTLean.Net.KatoRellich

/-!
# Essential self-adjointness from cutoffs with small commutators

Let `J : M → 𝓗` be a linear map with dense range from a complex vector space to a Hilbert space, and
`T` a symmetric operator on `M`. The closure of the operator `J x ↦ J T x`
(`ManyBody.operatorOn`) is self-adjoint if no `ψ ≠ 0` is orthogonal to the range of `T + i` or to
that of `T - i` (`ManyBody.isSelfAdjoint_closure_operatorOn`).

This holds if there are *cutoffs*: linear maps `X_i : 𝓗 → M` for which `J X_i` is symmetric and
converges strongly to `1`, and for which the commutators `T X_i J - X_i J T` have norm at most
`C_i → 0` (`ManyBody.isSelfAdjoint_closure_of_cutoffs`). Neither `T` nor a part of it is assumed to
be bounded, or bounded from below, or bounded relative to another operator.

*Proof.* Let `ψ` be orthogonal to the range of `T + i μ`, `μ = ± 1`, and let `y = X_i ψ` and
`m = X_i J y`. Then `⟨J T m, ψ⟩ = i μ ⟨J m, ψ⟩ = i μ ‖J y‖²`, while `J T m` differs from
`J X_i J T y` by at most `C_i ‖J y‖`, and `⟨J X_i J T y, ψ⟩ = ⟨J T y, J y⟩` is real. Hence
`‖J y‖² ≤ C_i ‖J y‖ ‖ψ‖`, and in the limit `ψ = 0`.

For an operator given by a matrix see `LGTLean/Net/MatrixSelfAdjoint.lean`.

This file mentions no gauge theory and belongs in QICLean. The statements are not taken from a
source.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
  {M : Type*} [AddCommGroup M] [Module ℂ M] {J : M →ₗ[ℂ] 𝓗} {T : Module.End ℂ M}

section Symmetric

variable (hJ : DenseRange J) (hT : ∀ x y, ⟪J (T x), J y⟫_ℂ = ⟪J x, J (T y)⟫_ℂ)
include hJ hT

/-- The graph of a symmetric operator on a dense range. -/
theorem graph_operatorOn_of_symm :
    (operatorOn J T).graph = LinearMap.range (J.prod (J ∘ₗ T)) := by
  refine Submodule.toLinearPMap_graph_eq _ ?_
  rintro _ ⟨x, rfl⟩ hx
  change J x = 0 at hx
  refine hJ.eq_zero_of_inner_left ℂ fun y ↦ ?_
  change ⟪J (T x), J y⟫_ℂ = 0
  rw [hT, hx, inner_zero_left]

/-- The closure of the graph is symmetric. -/
theorem inner_symm_of_mem_topologicalClosure {p q : 𝓗 × 𝓗}
    (hp : p ∈ (operatorOn J T).graph.topologicalClosure)
    (hq : q ∈ (operatorOn J T).graph.topologicalClosure) : ⟪p.2, q.1⟫_ℂ = ⟪p.1, q.2⟫_ℂ := by
  rw [graph_operatorOn_of_symm hJ hT] at hp hq
  have h1 : ∀ x, ⟪J (T x), q.1⟫_ℂ = ⟪J x, q.2⟫_ℂ := fun x ↦ by
    refine closure_minimal (s := (LinearMap.range (J.prod (J ∘ₗ T)) : Set (𝓗 × 𝓗)))
      (t := {q | ⟪J (T x), q.1⟫_ℂ = ⟪J x, q.2⟫_ℂ}) ?_ ?_ hq
    · rintro _ ⟨y, rfl⟩
      exact hT x y
    · exact isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal (s := (LinearMap.range (J.prod (J ∘ₗ T)) : Set (𝓗 × 𝓗)))
    (t := {p | ⟪p.2, q.1⟫_ℂ = ⟪p.1, q.2⟫_ℂ}) ?_ ?_ hp
  · rintro _ ⟨y, rfl⟩
    exact h1 y
  · exact isClosed_eq (by fun_prop) (by fun_prop)

/-- **A symmetric operator on a dense range is closable.** -/
theorem isClosable_operatorOn : (operatorOn J T).IsClosable := by
  refine ⟨(operatorOn J T).graph.topologicalClosure.toLinearPMap,
    (Submodule.toLinearPMap_graph_eq _ ?_).symm⟩
  rintro ⟨x, y⟩ hx (h0 : x = 0)
  change y = 0
  refine hJ.eq_zero_of_inner_left ℂ fun z ↦ ?_
  have h1 := inner_symm_of_mem_topologicalClosure hJ hT hx
    ((operatorOn J T).graph.le_topologicalClosure
      (graph_operatorOn_of_symm hJ hT ▸ ⟨z, rfl⟩ : (J z, J (T z)) ∈ (operatorOn J T).graph))
  change ⟪y, J z⟫_ℂ = ⟪x, J (T z)⟫_ℂ at h1
  rw [h1, h0, inner_zero_left]

/-- The closure extends the operator. -/
theorem mem_graph_closure_operatorOn (x : M) : (J x, J (T x)) ∈ (operatorOn J T).closure.graph := by
  rw [← (isClosable_operatorOn hJ hT).graph_closure_eq_closure_graph]
  exact Submodule.le_topologicalClosure _ (graph_operatorOn_of_symm hJ hT ▸ ⟨x, rfl⟩)

/-- **The criterion for essential self-adjointness**: the closure of a symmetric operator `T` on a
dense range is self-adjoint if only `0` is orthogonal to the range of `T + i`, and to that of
`T - i`. -/
theorem isSelfAdjoint_closure_operatorOn [CompleteSpace 𝓗]
    (h : ∀ μ : ℝ, |μ| = 1 → ∀ ψ : 𝓗,
      (∀ x, ⟪J (T x) + (μ * Complex.I) • J x, ψ⟫_ℂ = 0) → ψ = 0) :
    IsSelfAdjoint (operatorOn J T).closure := by
  have hgr := (isClosable_operatorOn hJ hT).graph_closure_eq_closure_graph
  have hsym : ∀ {p q : 𝓗 × 𝓗}, p ∈ (operatorOn J T).closure.graph →
      q ∈ (operatorOn J T).closure.graph → ⟪p.2, q.1⟫_ℂ = ⟪p.1, q.2⟫_ℂ := fun hp hq ↦
    inner_symm_of_mem_topologicalClosure hJ hT (hgr ▸ hp) (hgr ▸ hq)
  have key : ∀ μ : ℝ, |μ| = 1 → ∀ w, ∃ x y, (x, y) ∈ (operatorOn J T).closure.graph ∧
      y + (μ * Complex.I) • x = w := fun μ hμ w ↦ by
    set G := (operatorOn J T).closure.graph with hG
    have hcl : IsClosed (G : Set (𝓗 × 𝓗)) := by
      rw [← hgr]
      exact Submodule.isClosed_topologicalClosure _
    have : CompleteSpace G := hcl.completeSpace_coe
    set F : G →L[ℂ] 𝓗 := (ContinuousLinearMap.snd ℂ 𝓗 𝓗 +
      (μ * Complex.I) • ContinuousLinearMap.fst ℂ 𝓗 𝓗) ∘L G.subtypeL with hF
    have hμ2 : μ ^ 2 = 1 := by rw [← sq_abs, hμ, one_pow]
    have hsq : ∀ z : G, ‖F z‖ ^ 2 = ‖z.val.2‖ ^ 2 + ‖z.val.1‖ ^ 2 := fun z ↦
      (norm_add_smul_I_sq (hsym z.property z.property) μ).trans (by rw [hμ2, one_mul])
    have hanti : AntilipschitzWith 1 F := by
      refine AddMonoidHomClass.antilipschitz_of_bound F fun z ↦ ?_
      rw [NNReal.coe_one, one_mul]
      exact max_le
        (le_of_sq_le_sq (le_of_le_of_eq (le_add_of_nonneg_left (sq_nonneg _)) (hsq z).symm)
          (norm_nonneg _))
        (le_of_sq_le_sq (le_of_le_of_eq (le_add_of_nonneg_right (sq_nonneg _)) (hsq z).symm)
          (norm_nonneg _))
    have hr : F.range = ⊤ := by
      have : CompleteSpace F.range :=
        (hanti.isClosed_range F.uniformContinuous).completeSpace_coe
      rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
      exact fun ψ hψ ↦ h μ hμ ψ fun x ↦ (Submodule.mem_orthogonal _ _).mp hψ _
        ⟨⟨(J x, J (T x)), mem_graph_closure_operatorOn hJ hT x⟩, rfl⟩
    obtain ⟨z, hz⟩ : w ∈ F.range := hr ▸ Submodule.mem_top
    exact ⟨z.val.1, z.val.2, z.property, hz⟩
  refine isSelfAdjoint_of_surjective (μ := 1) (hJ.mono ?_) (fun x y a b hxy hab ↦ hsym hab hxy)
    (fun w ↦ key 1 (by simp) w) fun w ↦ ?_
  · rintro _ ⟨x, rfl⟩
    exact LinearPMap.mem_domain_of_mem_graph (mem_graph_closure_operatorOn hJ hT x)
  · obtain ⟨x, y, hxy, hw⟩ := key (-1) (by simp) w
    refine ⟨x, y, hxy, ?_⟩
    rw [← hw, Complex.ofReal_neg, neg_mul, neg_smul, sub_eq_add_neg]

/-- **Essential self-adjointness from cutoffs with small commutators.** Let `X_i` be linear maps
from the Hilbert space to `M` for which `J X_i` is symmetric and tends strongly to `1`, and let
`‖(T X_i J - X_i J T) x‖ ≤ C_i ‖x‖` with `C_i → 0`. Then the closure of `T` is self-adjoint. -/
theorem isSelfAdjoint_closure_of_cutoffs [CompleteSpace 𝓗] {ι : Type*} {l : Filter ι} [l.NeBot]
    (X : ι → 𝓗 →ₗ[ℂ] M) (hX : ∀ i φ ψ, ⟪J (X i φ), ψ⟫_ℂ = ⟪φ, J (X i ψ)⟫_ℂ)
    (hlim : ∀ ψ, Tendsto (fun i ↦ J (X i ψ)) l (𝓝 ψ)) {C : ι → ℝ} (hC : Tendsto C l (𝓝 0))
    (hcomm : ∀ i x, ‖J (T (X i (J x))) - J (X i (J (T x)))‖ ≤ C i * ‖J x‖) :
    IsSelfAdjoint (operatorOn J T).closure := by
  refine isSelfAdjoint_closure_operatorOn hJ hT fun μ hμ ψ hψ ↦ ?_
  have h1 : ∀ i, ‖J (X i ψ)‖ ^ 2 ≤ C i * ‖J (X i ψ)‖ * ‖ψ‖ := fun i ↦ by
    set y := X i ψ with hy
    set m := X i (J y) with hm
    have h2 : ⟪J m, ψ⟫_ℂ = ((‖J y‖ ^ 2 : ℝ) : ℂ) := by
      rw [hm, hX, ← hy, inner_self_eq_norm_sq_to_K]
      norm_cast
    have h3 : ⟪J (T m), ψ⟫_ℂ = (μ * ‖J y‖ ^ 2 : ℝ) * Complex.I := by
      have h4 := hψ m
      rw [inner_add_left, inner_smul_left, h2, map_mul, Complex.conj_ofReal, Complex.conj_I] at h4
      push_cast at h4 ⊢
      linear_combination h4
    have h5 : (⟪J (X i (J (T y))), ψ⟫_ℂ).im = 0 := by
      rw [hX, ← hy]
      have h6 := congrArg Complex.im (hT y y)
      rw [← inner_conj_symm (J y) (J (T y)), Complex.conj_im] at h6
      linarith
    have h7 : (⟪J (T m) - J (X i (J (T y))), ψ⟫_ℂ).im = μ * ‖J y‖ ^ 2 := by
      rw [inner_sub_left, Complex.sub_im, h5, h3, Complex.im_ofReal_mul, Complex.I_im]
      ring
    calc ‖J y‖ ^ 2 = |μ * ‖J y‖ ^ 2| := by rw [abs_mul, hμ, one_mul, abs_of_nonneg (by positivity)]
      _ ≤ ‖⟪J (T m) - J (X i (J (T y))), ψ⟫_ℂ‖ := h7 ▸ Complex.abs_im_le_norm _
      _ ≤ ‖J (T m) - J (X i (J (T y)))‖ * ‖ψ‖ := norm_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcomm i y) (norm_nonneg _)
  have h2 := le_of_tendsto_of_tendsto ((hlim ψ).norm.pow 2)
    ((hC.mul (hlim ψ).norm).mul_const ‖ψ‖) (.of_forall h1)
  rw [zero_mul, zero_mul] at h2
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h2 (sq_nonneg _)))

end Symmetric

/-- **A self-adjoint operator has no proper self-adjoint extension**: a self-adjoint operator that
extends the operator `T` on a dense range is its closure, if the closure is self-adjoint. -/
theorem eq_closure_operatorOn [CompleteSpace 𝓗] (h : IsSelfAdjoint (operatorOn J T).closure)
    (hJ : DenseRange J) {A : 𝓗 →ₗ.[ℂ] 𝓗} (hA : IsSelfAdjoint A)
    (hAT : ∀ x, (J x, J (T x)) ∈ A.graph) : A = (operatorOn J T).closure := by
  have hT : ∀ x y, ⟪J (T x), J y⟫_ℂ = ⟪J x, J (T y)⟫_ℂ := fun x y ↦
    hA.mem_graph_iff_inner.mp (hAT y) _ _ (hAT x)
  have h1 : (operatorOn J T).closure.graph ≤ A.graph := by
    rw [← (isClosable_operatorOn hJ hT).graph_closure_eq_closure_graph,
      graph_operatorOn_of_symm hJ hT]
    refine Submodule.topologicalClosure_minimal _ ?_ hA.isClosed
    rintro _ ⟨x, rfl⟩
    exact hAT x
  refine LinearPMap.eq_of_eq_graph (le_antisymm (fun p hp ↦ ?_) h1)
  rw [h.mem_graph_iff_inner]
  exact fun x y hxy ↦ hA.mem_graph_iff_inner.mp hp x y (h1 hxy)

end ManyBody

end
