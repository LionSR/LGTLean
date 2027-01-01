/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Spectral subspaces inside invariant subspaces

For an operator `T` on an inner product space and a set `S` of real numbers, the spectral subspace
is the span of the eigenvectors of `T` with eigenvalue in `S`. This file counts its dimension
inside a subspace `W` invariant under a symmetric `T`: it is the number of eigenvalues of the
restriction `T|_W` in `S` (`finrank_inf_spectralSubspace`).

It then compares two families of subspaces `Pᵢ` and `Qᵢ` which belong to commuting local algebras.
If `dim (W ∩ Qᵢ) = dim (W ∩ Pᵢ)` for every subspace `W` invariant under the `i`-th algebra, and `Pⱼ`
and `Qⱼ` are invariant under the `i`-th algebra for `i ≠ j`, then
`dim (G ∩ ⋂ᵢ Qᵢ) = dim (G ∩ ⋂ᵢ Pᵢ)` for every subspace `G` invariant under all of them
(`finrank_inf_iInf_eq_of_forall`). So the low-energy sector of a sum of commuting local
Hamiltonians, each compared with its unperturbed one, has the unperturbed dimension, whatever the
number of terms.

The file states no gauge theory and belongs in QICLean.

## Main definitions

* `LGT.spectralSubspace` — the span of the eigenvectors with eigenvalue in a set.

## Main results

* `LGT.finrank_inf_spectralSubspace` — its dimension inside an invariant subspace.
* `LGT.finrank_inf_iInf_eq_of_forall` — replacing the subspaces of one family by those of another.
-/

namespace LGT

open Module.End

open scoped InnerProductSpace

section Exchange

variable {R V ι : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- **Replacing one local condition after the other.** Let `𝒜 i` be sets of operators, `P i` and
`Q i` subspaces with `dim (W ∩ Q i) = dim (W ∩ P i)` for every subspace `W` invariant under `𝒜 i`,
and let `P j` and `Q j` be invariant under `𝒜 i` for `i ≠ j`. Then
`dim (W ∩ ⋂ᵢ Q i) = dim (W ∩ ⋂ᵢ P i)` for every `W` invariant under all `𝒜 i`. -/
theorem finrank_inf_iInf_eq_of_forall [Finite ι] {𝒜 : ι → Set (Module.End R V)}
    {P Q : ι → Submodule R V}
    (h : ∀ i, ∀ W : Submodule R V, (∀ X ∈ 𝒜 i, ∀ u ∈ W, X u ∈ W) →
      Module.finrank R ↥(W ⊓ Q i) = Module.finrank R ↥(W ⊓ P i))
    (hP : ∀ i j, i ≠ j → ∀ X ∈ 𝒜 i, ∀ u ∈ P j, X u ∈ P j)
    (hQ : ∀ i j, i ≠ j → ∀ X ∈ 𝒜 i, ∀ u ∈ Q j, X u ∈ Q j)
    {W : Submodule R V} (hW : ∀ i, ∀ X ∈ 𝒜 i, ∀ u ∈ W, X u ∈ W) :
    Module.finrank R ↥(W ⊓ ⨅ i, Q i) = Module.finrank R ↥(W ⊓ ⨅ i, P i) := by
  classical
  have := Fintype.ofFinite ι
  suffices key : ∀ s : Finset ι, ∀ W : Submodule R V, (∀ i ∈ s, ∀ X ∈ 𝒜 i, ∀ u ∈ W, X u ∈ W) →
      Module.finrank R ↥(W ⊓ ⨅ i ∈ s, Q i) = Module.finrank R ↥(W ⊓ ⨅ i ∈ s, P i) by
    have hu : ∀ F : ι → Submodule R V, ⨅ i ∈ Finset.univ, F i = ⨅ i, F i := fun F ↦ by simp
    rw [← hu Q, ← hu P]
    exact key Finset.univ W fun i _ ↦ hW i
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have he : ∀ F : ι → Submodule R V, ⨅ i ∈ (∅ : Finset ι), F i = ⊤ := fun F ↦ by simp
    exact fun W _ ↦ by rw [he, he]
  | insert a s has ih =>
    intro W hW
    have hne : ∀ i ∈ s, a ≠ i := fun i hi h ↦ has (h ▸ hi)
    rw [Finset.iInf_insert, Finset.iInf_insert, ← inf_assoc, ih (W ⊓ Q a) fun i hi X hX u hu ↦
      ⟨hW i (Finset.mem_insert_of_mem hi) X hX u hu.1, hQ i a (hne i hi).symm X hX u hu.2⟩,
      inf_right_comm, h a (W ⊓ ⨅ i ∈ s, P i) fun X hX u hu ↦ ⟨hW a (Finset.mem_insert_self a s) X hX
        u hu.1, ?_⟩, inf_right_comm, inf_assoc]
    have h2 := hu.2
    simp only [SetLike.mem_coe, Submodule.mem_iInf] at h2 ⊢
    exact fun i hi ↦ hP a i (hne i hi) X hX u (h2 i hi)

end Exchange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T X : Module.End ℂ E}
  {S : Set ℝ} {W : Submodule ℂ E}

/-- An operator commuting with `T` preserves the eigenspaces of `T`. -/
theorem apply_mem_eigenspace_of_commute (h : Commute X T) {μ : ℂ} {x : E}
    (hx : x ∈ eigenspace T μ) : X x ∈ eigenspace T μ := by
  rw [mem_eigenspace_iff] at hx ⊢
  rw [← mul_apply_eq_comp, ← h.eq, mul_apply_eq_comp, hx, map_smul]

/-- **The spectral subspace** of `T` for a set `S` of real numbers: the span of the eigenvectors
with eigenvalue in `S`. -/
def spectralSubspace (T : Module.End ℂ E) (S : Set ℝ) : Submodule ℂ E :=
  ⨆ e ∈ S, eigenspace T ((e : ℝ) : ℂ)

theorem eigenspace_le_spectralSubspace {e : ℝ} (he : e ∈ S) :
    eigenspace T (e : ℂ) ≤ spectralSubspace T S :=
  le_iSup₂ (f := fun (e : ℝ) (_ : e ∈ S) ↦ eigenspace T (e : ℂ)) e he

/-- An operator commuting with `T` preserves the spectral subspaces of `T`. -/
theorem apply_mem_spectralSubspace (h : Commute X T) {x : E} (hx : x ∈ spectralSubspace T S) :
    X x ∈ spectralSubspace T S := by
  have h' : spectralSubspace T S ≤ (spectralSubspace T S).comap X := iSup₂_le fun e he y hy ↦
    eigenspace_le_spectralSubspace he (apply_mem_eigenspace_of_commute h hy)
  exact h' hx

/-- An eigenvector of a symmetric operator with eigenvalue outside `S` is orthogonal to the spectral
subspace for `S`. -/
theorem inner_eq_zero_of_mem_spectralSubspace (hT : T.IsSymmetric) {μ : ℝ} (hμ : μ ∉ S) {b x : E}
    (hb : T b = (μ : ℂ) • b) (hx : x ∈ spectralSubspace T S) : ⟪b, x⟫_ℂ = 0 := by
  have h : spectralSubspace T S ≤ (ℂ ∙ b)ᗮ := iSup₂_le fun e he y hy ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have h1 := hT b y
    rw [hb, mem_eigenspace_iff.mp hy, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
    exact (mul_eq_mul_right_iff.mp h1).resolve_left fun h ↦
      hμ (Complex.ofReal_injective h ▸ he)
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h hx)

/-- An eigenvector of a symmetric operator in the spectral subspace for `S` has its eigenvalue in
`S`. -/
theorem mem_of_mem_spectralSubspace (hT : T.IsSymmetric) {e : ℝ} {x : E} (hx0 : x ≠ 0)
    (hx : x ∈ spectralSubspace T S) (hTx : T x = (e : ℂ) • x) : e ∈ S := by
  by_contra h
  exact hx0 (inner_self_eq_zero.mp (inner_eq_zero_of_mem_spectralSubspace hT h hTx hx))

/-- **The spectral subspace inside an invariant subspace**: for a symmetric `T` preserving a
finite-dimensional `W`, the dimension of `W ∩ spectralSubspace T S` is the number of eigenvalues
of `T|_W` in `S`, counted with multiplicity. -/
theorem finrank_inf_spectralSubspace [FiniteDimensional ℂ W] (hT : T.IsSymmetric)
    (hW : ∀ x ∈ W, T x ∈ W) {n : ℕ} (hn : Module.finrank ℂ W = n) :
    Module.finrank ℂ ↥(W ⊓ spectralSubspace T S) =
      Nat.card {i // (hT.restrict_invariant hW).eigenvalues hn i ∈ S} := by
  classical
  set b := (hT.restrict_invariant hW).eigenvectorBasis hn
  set lam := (hT.restrict_invariant hW).eigenvalues hn
  have hb : ∀ i, T (b i : E) = (lam i : ℂ) • (b i : E) := fun i ↦
    congrArg Subtype.val ((hT.restrict_invariant hW).apply_eigenvectorBasis hn i)
  have h1 : W ⊓ spectralSubspace T S = (Submodule.span ℂ (b '' {i | lam i ∈ S})).map W.subtype := by
    refine le_antisymm (fun x hx ↦ ?_)
      (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_))
    · refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, ← b.sum_repr' ⟨x, hx.1⟩]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi : lam i ∈ S
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · have h0 : ⟪b i, (⟨x, hx.1⟩ : W)⟫_ℂ = 0 :=
          inner_eq_zero_of_mem_spectralSubspace hT hi (hb i) hx.2
        rw [h0, zero_smul]
        exact Submodule.zero_mem _
    · rintro _ ⟨i, hi, rfl⟩
      exact Submodule.mem_inf.mpr ⟨(b i).property,
        eigenspace_le_spectralSubspace hi (mem_eigenspace_iff.mpr (hb i))⟩
  rw [h1, Submodule.finrank_map_subtype_eq, ← b.coe_toBasis,
    finrank_span_set_eq_card (b.toBasis.linearIndepOn _).id_image, Set.toFinset_card,
    Nat.card_eq_fintype_card]
  exact (Fintype.card_congr (Equiv.Set.image b.toBasis _ b.toBasis.injective)).symm

end LGT
