/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InvariantSector

/-!
# The gap of a limit of locally indistinguishable vacua

A finite system may have several low levels, `Ω_i` and `Ψ_{i,k}`, `k` in a finite set, with a gap
`Δ` above their span that is uniform in the size `i` of the system. If no local observable has a
matrix element between two of them in the limit, `⟨Ψ_{i,k}, X Ω_i⟩ → 0`, then the limit state of the
`Ω_i` has the gap `Δ`: **`0` is a simple eigenvalue of its Hamiltonian, and the rest of the spectrum
is in `[Δ, ∞)`** (`ManyBody.IsVacuumLimit.isGappedOperator_of_levels`). The differences of the
energies of the low levels do not enter.

*Proof.* The vectors `x_i = X Ω_i - Σ_k ⟨Ψ_{i,k}, X Ω_i⟩ Ψ_{i,k}` differ from `X Ω_i` by a vector
that tends to zero, and lie in a subspace on which the finite system has the gap `Δ` above `Ω_i`
alone.

If the levels are distinguished by a local observable, as in a phase with a broken symmetry, the
hypothesis fails for the levels that are superpositions of the vacua.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology
open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ν : Type*}

/-- The vectors of `F` orthogonal to the vectors `Ψ k`. -/
def orthogonalIn (F : Submodule ℂ E) (Ψ : ν → E) : Submodule ℂ E :=
  F ⊓ (Submodule.span ℂ (Set.range Ψ))ᗮ

theorem mem_orthogonalIn {F : Submodule ℂ E} {Ψ : ν → E} {x : E} :
    x ∈ orthogonalIn F Ψ ↔ x ∈ F ∧ ∀ k, ⟪Ψ k, x⟫_ℂ = 0 := by
  refine and_congr_right fun _ ↦ ⟨fun h k ↦ h _ (Submodule.subset_span ⟨k, rfl⟩), fun h y hy ↦ ?_⟩
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨k, rfl⟩ := hy; exact h k
  | zero => exact inner_zero_left _
  | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
  | smul c y _ hy => rw [inner_smul_left, hy, mul_zero]

/-- **The correlation functions of an operator with a gap above several eigenvectors**, on the
vectors orthogonal to all of them but `Ω`: the condition of `ManyBody.UnitaryFlow.im_nonpos_of_gap`
holds for the vectors of a preserved subspace `F` orthogonal to the eigenvectors `Ψ k`, if the
operator has the gap `Δ` above `Ω` on these vectors. -/
theorem UnitaryFlow.im_nonpos_of_gap_of_levels [CompleteSpace E] {V : UnitaryFlow E} {Δ : ℝ} {Ω : E}
    (hΩ : ‖Ω‖ = 1) (h0 : ∀ t, V t Ω = Ω) {F : Submodule ℂ E} [CompleteSpace F]
    (hF : V.Preserves F) (hΩF : Ω ∈ F) {Ψ : ν → E} {c : ν → ℝ → ℂ}
    (hΨ : ∀ k t, V t (Ψ k) = c k t • Ψ k) (hΨΩ : ∀ k, ⟪Ψ k, Ω⟫_ℂ = 0)
    (hgap : ∀ x y, (x, y) ∈ V.generator.graph → x ∈ F → (∀ k, ⟪Ψ k, x⟫_ℂ = 0) →
      Δ * (‖x‖ ^ 2 - ‖⟪Ω, x⟫_ℂ‖ ^ 2) ≤ (⟪x, y⟫_ℂ).re)
    {x : E} (hxF : x ∈ F) (hx : ∀ k, ⟪Ψ k, x⟫_ℂ = 0) :
    (V.gapIntegral Δ (x - ⟪Ω, x⟫_ℂ • Ω)).im ≤ 0 := by
  set K := orthogonalIn F Ψ with hK
  have hKV : V.Preserves K := fun t y hy ↦ by
    obtain ⟨h1, h2⟩ := mem_orthogonalIn.1 hy
    refine mem_orthogonalIn.2 ⟨hF t y h1, fun k ↦ ?_⟩
    rw [← neg_neg t, ← V.inner_apply_left, hΨ, inner_smul_left, h2, mul_zero]
  have hcl : IsClosed (K : Set E) :=
    (completeSpace_coe_iff_isComplete.1 ‹_›).isClosed.inter (Submodule.isClosed_orthogonal _)
  have : CompleteSpace K := hcl.completeSpace_coe
  set Ω' : K := ⟨Ω, mem_orthogonalIn.2 ⟨hΩF, hΨΩ⟩⟩ with hΩ'
  have h1 := UnitaryFlow.im_nonpos_of_gap (V := V.restrict hKV) (Δ := Δ) (Ω := Ω') hΩ
    (mem_generator_graph_zero_iff.2 fun t ↦ Subtype.ext (h0 t)) (fun y z hyz ↦ ?_)
    ⟨x, mem_orthogonalIn.2 ⟨hxF, hx⟩⟩
  · rwa [gapIntegral_restrict] at h1
  · obtain ⟨h2, h3⟩ := mem_orthogonalIn.1 y.property
    exact hgap y z ((mem_generator_graph_restrict hKV).1 hyz) h2 h3

namespace IsVacuumLimit

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [CompleteSpace E]
  {I : Type*} {l : Filter I} [l.NeBot] [l.IsCountablyGenerated] {π : A →⋆ₐ[ℂ] (E →L[ℂ] E)}
  {ω : A →ₚ[ℂ] ℂ} {τ : ℝ → A →⋆ₐ[ℂ] A} {Ω : I → E} {N : I → UnitaryFlow E}
  (h : IsVacuumLimit l π ω τ Ω N) {δ : Submodule ℂ (A × A)} (hδ : IsSymmetricRelation ω δ)
  (hOC : ∀ p ∈ δ, ∀ᶠ i in l, (π p.1 (Ω i), π p.2 (Ω i)) ∈ (N i).generator.graph)

/-- **Finitely many locally indistinguishable levels have one gapped limit state.** Let `ω` be the
limit of the vacua `Ω_i`, and let `Ψ_{i,k}`, `k ∈ ν`, be further eigenvectors of the finite systems,
of any energies, orthonormal and orthogonal to `Ω_i`. Suppose that the finite systems have the gap
`Δ` above `Ω_i` on the vectors orthogonal to all `Ψ_{i,k}`, and that `⟨Ψ_{i,k}, X Ω_i⟩ → 0` for the
observables `X` in a set `S` for which the vectors `X Ω` are dense. Then the Hamiltonian in the
Hilbert space of `ω` has `0` as a simple eigenvalue and the rest of its spectrum in `[Δ, ∞)`.

The gap is needed only on preserved subspaces `F_i` that contain the vectors `X Ω_i`. -/
theorem isGappedOperator_of_levels [Finite ν] (h1 : (1, 0) ∈ δ) {Δ : ℝ} (hΔ : 0 < Δ) {S : Set A}
    (hS : Dense (gnsVector ω '' S)) {F : I → Submodule ℂ E} [∀ i, CompleteSpace (F i)]
    (hF : ∀ i, (N i).Preserves (F i)) {Ψ : I → ν → E} (hΨF : ∀ i k, Ψ i k ∈ F i)
    (hΨ : ∀ i, Orthonormal ℂ (Ψ i)) (hΨΩ : ∀ i k, ⟪Ψ i k, Ω i⟫_ℂ = 0) {c : I → ν → ℝ → ℂ}
    (hΨN : ∀ i k t, N i t (Ψ i k) = c i k t • Ψ i k)
    (hgap : ∀ᶠ i in l, ∀ x y, (x, y) ∈ (N i).generator.graph → x ∈ F i →
      (∀ k, ⟪Ψ i k, x⟫_ℂ = 0) → Δ * (‖x‖ ^ 2 - ‖⟪Ω i, x⟫_ℂ‖ ^ 2) ≤ (⟪x, y⟫_ℂ).re)
    (hΩF : ∀ i, Ω i ∈ F i) (hSF : ∀ X ∈ S, ∀ᶠ i in l, π X (Ω i) ∈ F i)
    (hSΨ : ∀ X ∈ S, ∀ k, Tendsto (fun i ↦ ⟪Ψ i k, π X (Ω i)⟫_ℂ) l (𝓝 0)) :
    IsGappedOperator (h.isStateFlow hδ hOC).unitaryFlow.generator 0 Δ := by
  classical
  have := Fintype.ofFinite ν
  have hω := norm_gnsVector_one ω h.apply_one
  have h0 : (gnsVector ω 1, 0) ∈ (h.isStateFlow hδ hOC).unitaryFlow.generator.graph := by
    have h2 := (h.isStateFlow hδ hOC).mem_generator_graph (h.sub_eq_integral (hOC _ h1))
    rwa [map_zero] at h2
  refine UnitaryFlow.isGappedOperator_generator hω h0 hΔ hS ?_
  rintro _ ⟨X, hX, rfl⟩
  refine h.im_gapIntegral_nonpos hδ hOC h1
    (y := fun i ↦ π X (Ω i) - ∑ k, ⟪Ψ i k, π X (Ω i)⟫_ℂ • Ψ i k) ?_ ?_
  · have h2 : Tendsto (fun i ↦ ∑ k, ‖⟪Ψ i k, π X (Ω i)⟫_ℂ‖) l (𝓝 0) := by
      have h3 := tendsto_finsetSum Finset.univ fun k _ ↦ (hSΨ X hX k).norm
      simpa using h3
    refine squeeze_zero_norm (fun i ↦ ?_) h2
    rw [sub_sub_cancel_left, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, (hΨ i).1 k, mul_one]
  · filter_upwards [hgap, hSF X hX] with i hi hXi
    refine UnitaryFlow.im_nonpos_of_gap_of_levels (h.norm_eq_one i) (h.fixed i) (hF i) (hΩF i)
      (hΨN i) (hΨΩ i) hi (sub_mem hXi (sum_mem fun k _ ↦ Submodule.smul_mem _ _ (hΨF i k)))
      fun k ↦ ?_
    rw [inner_sub_right, (hΨ i).inner_right_fintype, sub_self]

end IsVacuumLimit

end ManyBody

end
