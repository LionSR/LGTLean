/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BlochMultiplier
import LGTLean.Net.MatrixMultiplier
import LGTLean.Reduction.LocalBandBasis

/-!
# Unitary representation of a band in momentum space

The full Hamiltonian may be unbounded. An isolated band has a bounded restriction.
When projections of the local excitations form a covariant Riesz basis, its restriction
is unitarily equivalent to multiplication by a Hermitian matrix. The unitary also
diagonalizes the given translations.
-/

open Filter ManyBody Matrix MeasureTheory UnitAddTorus
open scoped InnerProductSpace

noncomputable section

namespace LGT

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {A' : K →ₗ.[ℂ] K} {M B : Submodule ℂ K} {δ γ c C : ℝ}

/-- The bounded restriction of the possibly unbounded Hamiltonian to the whole band. -/
theorem IsIsolatedSubspace.exists_restriction (h : IsIsolatedSubspace A' M B δ γ) :
    ∃ A : B →L[ℂ] B, (∀ x : B, ((x : K), (A x : K)) ∈ A'.graph) ∧
      ∀ x, ‖A x‖ ≤ δ * ‖x‖ := by
  have H (x : B) : ∃ y : B, ((x : K), (y : K)) ∈ A'.graph ∧ ‖y‖ ≤ δ * ‖x‖ := by
    obtain ⟨y, hy, hxy, he⟩ := h.apply x x.property
    exact ⟨⟨y, hy⟩, hxy, he⟩
  choose f hgraph hbound using H
  let T : B →ₗ[ℂ] B :=
    { toFun := f
      map_add' := fun x y ↦ Subtype.ext (A'.mem_graph_snd_inj (hgraph (x + y))
        (A'.graph.add_mem (hgraph x) (hgraph y)) rfl)
      map_smul' := fun a x ↦ Subtype.ext (A'.mem_graph_snd_inj (hgraph (a • x))
        (A'.graph.smul_mem a (hgraph x)) rfl) }
  exact ⟨T.mkContinuous δ hbound, hgraph, hbound⟩

variable {D : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- **The whole band, with its multiplicity.** In a single unitary representation
`U` onto vector-valued `L²`, translations `V` act by characters and the restriction
`A` of the shifted Hamiltonian `A'` acts by the measurable matrix `S`. -/
structure IsBandRepresentation (A' : K →ₗ.[ℂ] K) (B : Submodule ℂ K) (δ : ℝ)
    (V : (Fin D → ℤ) → K ≃ₗᵢ[ℂ] K) (A : B →L[ℂ] B) (U : B ≃ₗᵢ[ℂ] BlochSpace D Q)
    (S : UnitAddTorus (Fin D) → Matrix Q Q ℂ) : Prop where
  graph : ∀ x : B, ((x : K), (A x : K)) ∈ A'.graph
  shift_mem : ∀ z (x : B), V z x ∈ B
  shift : ∀ z (x : B), ∀ᵐ t ∂momentumMeasure D,
    U ⟨V z x, shift_mem z x⟩ t = mFourier (-z) t • U x t
  multiply : IsMatrixMultiplier U A S
  measurable : ∀ i j, AEMeasurable (fun t ↦ S t i j) (momentumMeasure D)
  hermitian : ∀ᵐ t ∂momentumMeasure D, (S t).IsHermitian
  bound : ∀ᵐ t ∂momentumMeasure D, ‖toEuclideanCLM (n := Q) (𝕜 := ℂ) (S t)‖ ≤ δ

variable [CompleteSpace K] {s g y : (Fin D → ℤ) × Q → K}

/-- **Unitary matrix multiplication on an isolated band.** The covariance assumptions
are on the projections and their energies. No diagonalization or simplicity assumption
at a fixed momentum is needed. -/
theorem IsLocalBandBasis.exists_representation
    (h : IsLocalBandBasis A' M B s g y δ γ c C) (ha : IsSelfAdjoint A') (hδ : 0 ≤ δ)
    (V : (Fin D → ℤ) → K ≃ₗᵢ[ℂ] K)
    (hg : ∀ z x q, V z (g (x, q)) = g (x + z, q))
    (hy : ∀ z x q, V z (y (x, q)) = y (x + z, q)) :
    ∃ (A : B →L[ℂ] B) (U : B ≃ₗᵢ[ℂ] BlochSpace D Q)
      (S : UnitAddTorus (Fin D) → Matrix Q Q ℂ),
        IsBandRepresentation A' B δ V A U S := by
  classical
  obtain ⟨A, hA, hbound⟩ := h.isolated.exists_restriction
  obtain ⟨b, hb⟩ := h.exists_basis
  let σ := fun z : Fin D → ℤ ↦ (Equiv.addRight z).prodCongr (Equiv.refl Q)
  have hσ (z) : ∀ j, V z (g j) = g (σ z j) := fun j ↦ hg z j.1 j.2
  choose W hW using fun z ↦ exists_restrict_of_permutation h.total (V z) (σ z) (hσ z)
  have hw (z x q) : W z (b (x, q)) = b (x + z, q) :=
    Subtype.ext ((hW z _).trans (hb (V z) (σ z) (hσ z) _))
  let p := fun j ↦ (⟨g j, h.mem j⟩ : B)
  have hAp (j) : (A (p j) : K) = y j :=
    A'.mem_graph_snd_inj (hA _) (h.graph j) rfl
  have hcomm (z) : ∀ w, A (W z w) = W z (A w) := by
    let T := (W z).toLinearIsometry.toContinuousLinearMap
    suffices he : A ∘L T = T ∘L A from fun w ↦ DFunLike.congr_fun he w
    refine ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.2 (dense_span_subtype h.mem h.total)) ?_
    rintro _ ⟨⟨x, q⟩, rfl⟩
    change A (W z (p (x, q))) = W z (A (p (x, q)))
    have he : W z (p (x, q)) = p (x + z, q) := Subtype.ext ((hW z _).trans (hg z x q))
    apply Subtype.ext
    rw [he, hAp, hW, hAp, hy]
  have hm : IsMatrixMultiplier (BlochSpace.transform b) A (BlochSpace.symbol b A) :=
    BlochSpace.transform_apply_eq_mulVec b W hw A hcomm
  have hsym (x y : B) : ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ :=
    ha.mem_graph_iff_inner.1 (hA y) _ _ (hA x)
  have hmem (z) (x : B) : V z x ∈ B := hW z x ▸ (W z x).property
  refine ⟨A, BlochSpace.transform b, BlochSpace.symbol b A, hA, hmem, ?_, hm,
    BlochSpace.measurable_symbol b A, hm.hermitian hsym, hm.opNorm_le hδ hbound⟩
  intro z x
  have he : (⟨V z x, hmem z x⟩ : B) = W z x := Subtype.ext (hW z x).symm
  rw [he]
  exact BlochSpace.transform_shift b z (W z) (hw z) x

end LGT

end
