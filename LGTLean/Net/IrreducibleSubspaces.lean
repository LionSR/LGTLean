/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Finite-dimensional invariant subspaces as sums of irreducible ones

Let `𝒢` be a set of bounded operators on a complex Hilbert space that contains with every operator
its adjoint, for example the unitary operators of a symmetry group. A closed subspace is invariant
under `𝒢` exactly if its projection commutes with `𝒢`.

* Every invariant subspace of finite dimension is the sum of finitely many irreducible invariant
  subspaces that are orthogonal to each other
  (`LGT.exists_irreducible_decomposition`).
* **Schur's lemma**: if `P` is the projection onto an irreducible invariant subspace of finite
  dimension and `T` commutes with `𝒢`, then `P T P` is a multiple of `P`
  (`LGT.IsIrreducibleSubspace.exists_smul_eq`).

The statements mention no gauge theory and belong in QICLean.
-/

open scoped InnerProductSpace

noncomputable section

namespace LGT

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- A subspace that every operator of `𝒢` maps into itself. -/
def IsInvariantSubspace (𝒢 : Set (𝓗 →L[ℂ] 𝓗)) (W : Submodule ℂ 𝓗) : Prop :=
  ∀ g ∈ 𝒢, ∀ x ∈ W, g x ∈ W

/-- **An irreducible invariant subspace**: it is not zero, and has no invariant subspaces other than
zero and itself. -/
structure IsIrreducibleSubspace (𝒢 : Set (𝓗 →L[ℂ] 𝓗)) (W : Submodule ℂ 𝓗) : Prop where
  /-- The subspace is not zero. -/
  ne_bot : W ≠ ⊥
  /-- The subspace is invariant. -/
  invariant : IsInvariantSubspace 𝒢 W
  /-- There are no invariant subspaces in between. -/
  eq_of_le : ∀ W' ≤ W, IsInvariantSubspace 𝒢 W' → W' = ⊥ ∨ W' = W

variable {𝒢 : Set (𝓗 →L[ℂ] 𝓗)}

theorem IsInvariantSubspace.inf {V W : Submodule ℂ 𝓗} (hV : IsInvariantSubspace 𝒢 V)
    (hW : IsInvariantSubspace 𝒢 W) : IsInvariantSubspace 𝒢 (V ⊓ W) :=
  fun g hg x hx ↦ ⟨hV g hg x hx.1, hW g hg x hx.2⟩

/-- A nonzero invariant subspace of finite dimension contains an irreducible one. -/
theorem IsInvariantSubspace.exists_irreducible_le {V : Submodule ℂ 𝓗} [FiniteDimensional ℂ V]
    (hV : IsInvariantSubspace 𝒢 V) (h0 : V ≠ ⊥) : ∃ W ≤ V, IsIrreducibleSubspace 𝒢 W := by
  classical
  have hex : ∃ k : ℕ, ∃ W ≤ V, W ≠ ⊥ ∧ IsInvariantSubspace 𝒢 W ∧ Module.finrank ℂ W = k :=
    ⟨_, V, le_rfl, h0, hV, rfl⟩
  obtain ⟨W, hWV, hW0, hW, hk⟩ := Nat.find_spec hex
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hWV
  refine ⟨W, hWV, hW0, hW, fun W' hle hW' ↦ ?_⟩
  by_cases h : W' = ⊥
  · exact .inl h
  · refine .inr (Submodule.eq_of_le_of_finrank_le hle ?_)
    rw [hk]
    exact Nat.find_min' hex ⟨W', hle.trans hWV, h, hW', rfl⟩

variable [CompleteSpace 𝓗]

/-- The orthogonal complement of an invariant subspace is invariant. -/
theorem IsInvariantSubspace.orthogonal (h𝒢 : ∀ g ∈ 𝒢, star g ∈ 𝒢) {W : Submodule ℂ 𝓗}
    (hW : IsInvariantSubspace 𝒢 W) : IsInvariantSubspace 𝒢 Wᗮ := fun g hg x hx ↦ by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro u hu
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact hx _ (hW _ (h𝒢 g hg) u hu)

/-- The projection onto an invariant subspace commutes with the operators. -/
theorem IsInvariantSubspace.commute_starProjection (h𝒢 : ∀ g ∈ 𝒢, star g ∈ 𝒢) {W : Submodule ℂ 𝓗}
    [W.HasOrthogonalProjection] (hW : IsInvariantSubspace 𝒢 W) {g : 𝓗 →L[ℂ] 𝓗} (hg : g ∈ 𝒢) :
    Commute g W.starProjection := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change g (W.starProjection x) = W.starProjection (g x)
  have h1 : g x = g (W.starProjection x) + g (x - W.starProjection x) := by
    rw [← map_add, add_sub_cancel]
  rw [h1, map_add, W.starProjection_eq_self_iff.2
    (hW g hg _ (Submodule.starProjection_apply_mem W x)),
    (Submodule.starProjection_apply_eq_zero_iff W).2
    (hW.orthogonal h𝒢 g hg _ (Submodule.sub_starProjection_mem_orthogonal x)), add_zero]

/-- **An invariant subspace of finite dimension is an orthogonal sum of irreducible ones.** -/
theorem exists_irreducible_decomposition (h𝒢 : ∀ g ∈ 𝒢, star g ∈ 𝒢) (V : Submodule ℂ 𝓗)
    [FiniteDimensional ℂ V] (hV : IsInvariantSubspace 𝒢 V) :
    ∃ (n : ℕ) (W : Fin n → Submodule ℂ 𝓗), (∀ i, IsIrreducibleSubspace 𝒢 (W i)) ∧
      (∀ i j, i ≠ j → W i ⟂ W j) ∧ ⨆ i, W i = V := by
  induction hk : Module.finrank ℂ V using Nat.strong_induction_on generalizing V with
  | _ k ih =>
    by_cases h0 : V = ⊥
    · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp [h0]⟩
    obtain ⟨W₀, hle, hW₀⟩ := hV.exists_irreducible_le h0
    have : FiniteDimensional ℂ W₀ := Submodule.finiteDimensional_of_le hle
    set V' := W₀ᗮ ⊓ V with hV'
    have : FiniteDimensional ℂ V' := Submodule.finiteDimensional_of_le inf_le_right
    have hlt : V' < V := by
      refine lt_of_le_of_ne inf_le_right fun h ↦ hW₀.ne_bot ?_
      have h1 : W₀ ≤ W₀ᗮ := hle.trans (inf_eq_right.1 h)
      exact Submodule.isOrtho_self.1 h1
    obtain ⟨n, W, hW, hort, hsup⟩ := ih _ (hk ▸ Submodule.finrank_lt_finrank_of_lt hlt) V'
      ((hW₀.invariant.orthogonal h𝒢).inf hV) rfl
    have hWV' : ∀ i, W i ≤ W₀ᗮ := fun i ↦ (le_iSup W i).trans (hsup.le.trans inf_le_left)
    refine ⟨n + 1, Fin.cons W₀ W, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · refine Fin.cases hW₀ (fun i ↦ ?_) i
      simpa using hW i
    · induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => simpa using (Submodule.isOrtho_iff_le.2 (hWV' j)).symm
      | succ i =>
        induction j using Fin.cases with
        | zero => simpa using Submodule.isOrtho_iff_le.2 (hWV' i)
        | succ j => simpa using hort i j fun h ↦ hij (congrArg _ h)
    · have h1 : (⨆ i, (Fin.cons W₀ W : Fin (n + 1) → Submodule ℂ 𝓗) i) = W₀ ⊔ ⨆ i, W i := by
        refine le_antisymm (iSup_le fun i ↦ Fin.cases le_sup_left
          (fun i ↦ (le_iSup W i).trans le_sup_right) i) (sup_le ?_ (iSup_le fun i ↦ ?_))
        · exact le_iSup (Fin.cons W₀ W : Fin (n + 1) → Submodule ℂ 𝓗) 0
        · exact le_iSup (Fin.cons W₀ W : Fin (n + 1) → Submodule ℂ 𝓗) i.succ
      rw [h1, hsup]
      exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle

/-- **Schur's lemma** for an irreducible invariant subspace of finite dimension. -/
theorem IsIrreducibleSubspace.exists_smul_eq (h𝒢 : ∀ g ∈ 𝒢, star g ∈ 𝒢) {W : Submodule ℂ 𝓗}
    [FiniteDimensional ℂ W] (hW : IsIrreducibleSubspace 𝒢 W) {T : 𝓗 →L[ℂ] 𝓗}
    (hT : ∀ g ∈ 𝒢, Commute g T) :
    ∃ z : ℂ, W.starProjection * T * W.starProjection = z • W.starProjection := by
  set P := W.starProjection with hP
  have hPmem : ∀ x, P x ∈ W := Submodule.starProjection_apply_mem W
  have hPid : ∀ x ∈ W, P x = x := fun x hx ↦ W.starProjection_eq_self_iff.2 hx
  set A : W →ₗ[ℂ] W := LinearMap.codRestrict W (P.toLinearMap ∘ₗ T.toLinearMap ∘ₗ W.subtype)
    (fun x ↦ hPmem _) with hA
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW.ne_bot
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue A
  refine ⟨z, ?_⟩
  set W' : Submodule ℂ 𝓗 := (Module.End.eigenspace A z).map W.subtype with hW'
  have hmem : ∀ x, x ∈ W' ↔ x ∈ W ∧ P (T x) = z • x := fun x ↦ by
    rw [hW', Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.property, ?_⟩
      exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hy)
    · rintro ⟨hx, h⟩
      exact ⟨⟨x, hx⟩, Module.End.mem_eigenspace_iff.2 (Subtype.ext h), rfl⟩
  have hinv : IsInvariantSubspace 𝒢 W' := fun g hg x hx ↦ by
    obtain ⟨h1, h2⟩ := (hmem x).1 hx
    refine (hmem _).2 ⟨hW.invariant g hg x h1, ?_⟩
    have h3 : T (g x) = g (T x) := (congrArg (· x) (hT g hg).eq).symm
    have h4 : P (g (T x)) = g (P (T x)) :=
      (congrArg (· (T x)) (hW.invariant.commute_starProjection h𝒢 hg).eq).symm
    rw [h3, h4, h2, map_smul]
  have hle : W' ≤ W := fun x hx ↦ ((hmem x).1 hx).1
  have hne : W' ≠ ⊥ := fun h ↦ by
    obtain ⟨y, hy, hy0⟩ := hz.exists_hasEigenvector
    have h1 : (y : 𝓗) ∈ W' := Submodule.mem_map_of_mem hy
    rw [h, Submodule.mem_bot] at h1
    exact hy0 (Subtype.ext h1)
  have hall := (hW.eq_of_le W' hle hinv).resolve_left hne
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change P (T (P x)) = z • P x
  exact ((hmem _).1 (hall ▸ hPmem x)).2

end LGT

end
