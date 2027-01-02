/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BlochMultiplier
import LGTLean.Net.MatrixMultiplier
import LGTLean.Reduction.LocalBandBasis

/-!
# A spectral subspace with a translated basis as an `L²` space over the momenta

Let `A'` be a self-adjoint operator on `K` and `B` an isolated spectral subspace of `A'`, on which
its norm is at most `δ`, with a Riesz basis `g (n, q)`, `n ∈ ℤ^D`, `q ∈ Q` (`IsLocalBandBasis`,
`LGTLean/Reduction/LocalBandBasis.lean`). Let unitaries `V z` translate the basis,
`V z g (x, q) = g (x + z, q)`, and also its image under `A'`. Then there is a unitary `U` from `B`
onto `L²(𝕋^D; ℂ^Q)` (`BlochSpace D Q`) in which `V z` is the multiplication by the character `-z`
and `A'` is the multiplication by a measurable family `S t` of Hermitian matrices of norm at most
`δ`.

One orthonormalizes the basis in a translation invariant way and takes the Fourier transform of the
coefficients.

## Main definitions

* `LGT.IsBandRepresentation`.

## Main results

* `LGT.IsIsolatedSubspace.exists_restriction`, `LGT.IsLocalBandBasis.exists_representation`.
-/

open Filter ManyBody Matrix MeasureTheory UnitAddTorus
open scoped InnerProductSpace

noncomputable section

namespace LGT

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {A' : K →ₗ.[ℂ] K} {M B : Submodule ℂ K} {δ γ c C : ℝ}

/-- On an isolated spectral subspace `B` the operator `A'`, possibly unbounded, restricts to a
bounded operator of norm at most `δ`. -/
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

/-- **A spectral subspace in momentum space.** The unitary `U` maps `B` onto `L²(𝕋^D; ℂ^Q)`, turns
the translations `V z` into the multiplication by characters and the restriction `A` of `A'` into
the multiplication by the Hermitian matrices `S t`. -/
structure IsBandRepresentation (A' : K →ₗ.[ℂ] K) (B : Submodule ℂ K) (δ : ℝ)
    (V : (Fin D → ℤ) → K ≃ₗᵢ[ℂ] K) (A : B →L[ℂ] B) (U : B ≃ₗᵢ[ℂ] BlochSpace D Q)
    (S : UnitAddTorus (Fin D) → Matrix Q Q ℂ) : Prop where
  /-- `A` is the restriction of `A'` to `B`. -/
  graph : ∀ x : B, ((x : K), (A x : K)) ∈ A'.graph
  /-- The translations preserve `B`. -/
  shift_mem : ∀ z (x : B), V z x ∈ B
  /-- The translation by `z` is the multiplication by the character `-z`. -/
  shift : ∀ z (x : B), ∀ᵐ t ∂momentumMeasure D,
    U ⟨V z x, shift_mem z x⟩ t = mFourier (-z) t • U x t
  /-- `A` is the multiplication by the matrices `S t`. -/
  multiply : IsMatrixMultiplier U A S
  /-- The entries of `S` are measurable. -/
  measurable : ∀ i j, AEMeasurable (fun t ↦ S t i j) (momentumMeasure D)
  /-- Almost all matrices `S t` are Hermitian. -/
  hermitian : ∀ᵐ t ∂momentumMeasure D, (S t).IsHermitian
  /-- Almost all matrices `S t` have norm at most `δ`. -/
  bound : ∀ᵐ t ∂momentumMeasure D, ‖toEuclideanCLM (n := Q) (𝕜 := ℂ) (S t)‖ ≤ δ

variable [CompleteSpace K] {s g y : (Fin D → ℤ) × Q → K}

/-- **The representation by matrices.** Let `A'` be self-adjoint, and let the unitaries `V z`
translate the Riesz basis `g` of `B` and its image `y` under `A'`. Then `B` has a representation
with the properties `IsBandRepresentation`. The eigenvalues of the matrices may be degenerate. -/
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
