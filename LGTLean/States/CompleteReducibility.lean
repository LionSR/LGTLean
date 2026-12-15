/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RepresentationTheory.Subrepresentation
import QICLean.Algebra.Cohomology.ProjectiveRepresentation
import LGTLean.States.MatterTensorBlocks
import LGTLean.States.TensorProductIrreducibles

/-!
# Complete reducibility and the elementary blocks of the matter tensor

Proposition `lem:WigEckClassA` describes an elementary block of the matter tensor through a
decomposition of `\overline{X} ⊗ Y` into irreducible representations, whose coefficients are
the Clebsch–Gordan coefficients. `LGT.MPS.elementaryABlock_iff_exists_eq_sum` takes such a
decomposition `U` as a hypothesis. The decomposition exists by complete reducibility:

* `Matrix.exists_mul_eq_fromBlocks_mul_of_hasInvariantComplements`: for a representation `ρ` of
  a group by complex matrices whose invariant subspaces have invariant complements
  (`Matrix.HasInvariantComplements`) and any family `Θ` of `d × d` matrices, there is an
  invertible `U` with `U ρ(g) U⁻¹ = (⊕_{J < k₀} Θ(g)) ⊕ (⊕_{J < k₁} D^J(g))`, every `D^J`
  irreducible, of positive dimension and not equivalent to `Θ`. The blocks equivalent to `Θ` are
  conjugated to `Θ` itself, which is the convention `rem:uniqueCoice` (line 583) of one
  representative in each class.
* `Matrix.exists_mul_eq_fromBlocks_mul_of_unitary` is the case of a unitary representation of
  any group (orthogonal complements, `LGTLean.States.UnitaryReducibility`),
  `Matrix.exists_mul_eq_fromBlocks_mul_of_continuous` that of a continuous representation of a
  compact group (Haar averages, `LGTLean.States.CompactReducibility`), and
  `Matrix.exists_mul_eq_fromBlocks_mul` that of a finite group with the discrete topology
  (Maschke's theorem).

The proof decomposes the space by induction on the dimension: a subrepresentation either has
no proper nonzero subrepresentation, and is a single block, or splits as `W₁ ⊕ (W ⊓ C)` with
`C` an invariant complement of `W₁`; a basis adapted to the blocks gives `U`.

With it, Proposition `lem:WigEckClassA` holds with no decomposition among the hypotheses
(`LGT.MPS.exists_elementaryABlock_iff_of_hasInvariantComplements`): `X^∨ ⊗ Y` is a linear
representation when `X` and `Y` are projective representations with the same multiplier
(`ProjectiveRepresentation.contragredientKronecker`), unitary when they are
(`ProjectiveRepresentation.contragredientKronecker_mem_unitaryGroup`) and continuous when they
are (`ProjectiveRepresentation.continuous_contragredientKronecker`). The constants `α_J` are
unique (`Matrix.eq_of_forall_sum_mul_eq`), so the solutions of `eq:AGroupTrans` form a space
whose dimension is the multiplicity `k₀` of `D^{J₀}` in `X^∨ ⊗ Y`
(`LGT.MPS.exists_finrank_elementaryABlock_of_hasInvariantComplements`). The unitary, compact and
finite-group statements are its cases.

The representations of the source are unitary (lines 457–463), and
`LGT.MPS.exists_elementaryABlock_iff_of_unitary_of_unitary` and
`LGT.MPS.exists_finrank_elementaryABlock_of_unitary` have its hypotheses, for any group.
**Scope restriction (continuous representations):** the statements
`LGT.MPS.exists_elementaryABlock_iff_of_continuous`,
`LGT.MPS.exists_elementaryABlock_iff_of_unitary_of_continuous` and
`LGT.MPS.exists_finrank_elementaryABlock_of_continuous` take `X` and `Y` continuous for a compact
group, in place of unitary; the source allows finite or compact Lie groups (line 446) and
requires the multipliers of a compact Lie group to be continuous (line 456). The multiplier of
`Y` is that of `X`, the **Local fix** of `LGTLean.States.MatterTensorBlocks` for the misprint at
line 1203. See `docs/paper-gaps/kmzc17_gauge_tensor_blocks.tex`.

The sections on complete reducibility, on the coefficients and on
`ProjectiveRepresentation.contragredientKronecker` mention no gauge theory; they belong in
QICLean next to `Matrix.IsIrreducibleAction` and `ProjectiveRepresentation`, and move there with
the next QICLean pin, together with the Schur section of `LGTLean.States.GaugeTensorBlocks`,
`LGTLean.States.UnitaryReducibility` and `LGTLean.States.CompactReducibility`.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, line 446, `thm:GenWigEck` (line 560),
`rem:uniqueCoice` (line 583), `eq:AGroupTrans` (line 1146), Definition `def:ElementaryAblock`
(line 1191) and Proposition `lem:WigEckClassA` (line 1200, proof at lines 2320–2336).

## Main results

* `Matrix.exists_mul_eq_fromBlocks_mul_of_hasInvariantComplements`,
  `Matrix.exists_mul_eq_fromBlocks_mul_of_unitary`,
  `Matrix.exists_mul_eq_fromBlocks_mul_of_continuous`, `Matrix.exists_mul_eq_fromBlocks_mul` —
  complete reducibility in the block form of the Wigner–Eckart theorem, from invariant
  complements, for a unitary representation, for a compact and for a finite group.
* `Matrix.eq_of_forall_sum_mul_eq` — uniqueness of the coefficients.
* `ProjectiveRepresentation.contragredientKronecker` — the linear representation `X^∨ ⊗ Y`.
* `LGT.MPS.exists_elementaryABlock_iff_of_hasInvariantComplements` — Proposition
  `lem:WigEckClassA` from complete reducibility of `X^∨ ⊗ Y`;
  `LGT.MPS.exists_elementaryABlock_iff_of_unitary_of_unitary` — for unitary `X` and `Y`;
  `LGT.MPS.exists_elementaryABlock_iff_of_continuous`,
  `LGT.MPS.exists_elementaryABlock_iff_of_unitary_of_continuous` — for a compact group;
  `LGT.MPS.exists_elementaryABlock_iff`, `LGT.MPS.exists_elementaryABlock_iff_of_unitary` — for
  a finite group.
* `LGT.MPS.exists_finrank_elementaryABlock_of_hasInvariantComplements`,
  `LGT.MPS.exists_finrank_elementaryABlock_of_unitary`,
  `LGT.MPS.exists_finrank_elementaryABlock_of_continuous`,
  `LGT.MPS.exists_finrank_elementaryABlock` — the dimension of the space of elementary blocks is
  the multiplicity of `D^{J₀}` in `X^∨ ⊗ Y`.
-/

open Matrix Module
open scoped Kronecker

namespace Matrix

section Adapted

variable {G ι : Type*} [Fintype ι] {d : ℕ}

/-- A family `b` adapted to the decomposition of `W` into copies of `Θ`, indexed by
`Fin d × K₀`, and irreducible blocks inequivalent to `Θ`, indexed by `K₁`. -/
private def IsAdapted (Θ : G → Matrix (Fin d) (Fin d) ℂ) (ρ : G → Matrix ι ι ℂ)
    (W : Submodule ℂ (ι → ℂ)) : Prop :=
  ∃ (K₀ K₁ : Type) (_ : Fintype K₀) (_ : Fintype K₁) (n : K₁ → ℕ)
    (D : ∀ J, G → Matrix (Fin (n J)) (Fin (n J)) ℂ)
    (b : (Fin d × K₀) ⊕ (Σ J, Fin (n J)) → ι → ℂ),
    LinearIndependent ℂ b ∧ Submodule.span ℂ (Set.range b) = W ∧
    (∀ J, IsIrreducibleAction (D J)) ∧ (∀ J, 0 < n J) ∧
    (∀ J, ¬ ∃ (P : Matrix (Fin d) (Fin (n J)) ℂ) (Q : Matrix (Fin (n J)) (Fin d) ℂ),
      P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Θ g * P = P * D J g) ∧
    (∀ g M J, ρ g *ᵥ b (.inl (M, J)) = ∑ N, Θ g N M • b (.inl (N, J))) ∧
    (∀ g J μ, ρ g *ᵥ b (.inr ⟨J, μ⟩) = ∑ ν, D J g ν μ • b (.inr ⟨J, ν⟩))

/-- Adapted families of two independent subspaces combine to one of their sum. -/
private theorem isAdapted_sup {Θ : G → Matrix (Fin d) (Fin d) ℂ} {ρ : G → Matrix ι ι ℂ}
    {W₁ W₂ : Submodule ℂ (ι → ℂ)} (h₁ : IsAdapted Θ ρ W₁) (h₂ : IsAdapted Θ ρ W₂)
    (h : Disjoint W₁ W₂) : IsAdapted Θ ρ (W₁ ⊔ W₂) := by
  obtain ⟨K₀, K₁, _, _, n, D, b, hli, hspan, hirr, hpos, hne, hb₀, hb₁⟩ := h₁
  obtain ⟨K₀', K₁', _, _, n', D', b', hli', hspan', hirr', hpos', hne', hb₀', hb₁'⟩ := h₂
  let e : (Fin d × (K₀ ⊕ K₀')) ⊕ (Σ J : K₁ ⊕ K₁', Fin (Sum.elim n n' J)) ≃
      ((Fin d × K₀) ⊕ (Σ J, Fin (n J))) ⊕ ((Fin d × K₀') ⊕ (Σ J, Fin (n' J))) :=
    { toFun := fun
        | .inl (M, .inl J) => .inl (.inl (M, J))
        | .inl (M, .inr J) => .inr (.inl (M, J))
        | .inr ⟨.inl J, μ⟩ => .inl (.inr ⟨J, μ⟩)
        | .inr ⟨.inr J, μ⟩ => .inr (.inr ⟨J, μ⟩)
      invFun := fun
        | .inl (.inl (M, J)) => .inl (M, .inl J)
        | .inr (.inl (M, J)) => .inl (M, .inr J)
        | .inl (.inr ⟨J, μ⟩) => .inr ⟨.inl J, μ⟩
        | .inr (.inr ⟨J, μ⟩) => .inr ⟨.inr J, μ⟩
      left_inv := by rintro (⟨M, J | J⟩ | ⟨J | J, μ⟩) <;> rfl
      right_inv := by rintro ((⟨M, J⟩ | ⟨J, μ⟩) | (⟨M, J⟩ | ⟨J, μ⟩)) <;> rfl }
  refine ⟨K₀ ⊕ K₀', K₁ ⊕ K₁', inferInstance, inferInstance, Sum.elim n n',
    fun | .inl J => D J | .inr J => D' J, Sum.elim b b' ∘ e,
    (hli.sum_type hli' (by rwa [hspan, hspan'])).comp e e.injective, ?_,
    fun | .inl J => hirr J | .inr J => hirr' J, fun | .inl J => hpos J | .inr J => hpos' J,
    fun | .inl J => hne J | .inr J => hne' J, ?_, ?_⟩
  · rw [e.surjective.range_comp, Set.Sum.elim_range, Submodule.span_union, hspan, hspan']
  · rintro g M (J | J)
    · exact hb₀ g M J
    · exact hb₀' g M J
  · rintro g (J | J) μ
    · exact hb₁ g J μ
    · exact hb₁' g J μ


/-- Recombining a linearly independent family by an invertible matrix keeps it linearly
independent. -/
private theorem linearIndependent_sum_smul {κ κ' V : Type*} [Fintype κ] [Finite κ']
    [DecidableEq κ'] [AddCommGroup V] [Module ℂ V] {v : κ → V} (hv : LinearIndependent ℂ v)
    {P : Matrix κ' κ ℂ} {Q : Matrix κ κ' ℂ} (hPQ : P * Q = 1) :
    LinearIndependent ℂ fun M ↦ ∑ μ, Q μ M • v μ := by
  cases nonempty_fintype κ'
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro a ha
  have hQa : Q *ᵥ a = 0 := funext fun μ ↦ by
    refine hv (Q *ᵥ a) ?_ μ
    rw [← ha]
    simp only [mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
  intro M
  have := congrFun (congrArg (P *ᵥ ·) hQa) M
  simpa [mulVec_mulVec, hPQ] using this

/-- Recombining a family by an invertible matrix keeps its span. -/
private theorem span_range_sum_smul {κ κ' V : Type*} [Fintype κ] [Fintype κ'] [DecidableEq κ]
    [AddCommGroup V] [Module ℂ V] (v : κ → V) {P : Matrix κ' κ ℂ} {Q : Matrix κ κ' ℂ}
    (hQP : Q * P = 1) :
    Submodule.span ℂ (Set.range fun M ↦ ∑ μ, Q μ M • v μ) = Submodule.span ℂ (Set.range v) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨M, rfl⟩
    exact Submodule.sum_mem _ fun μ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, rfl⟩)
  · rintro _ ⟨μ, rfl⟩
    have : v μ = ∑ M, P M μ • ∑ ν, Q ν M • v ν := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul]
      have h : ∀ ν, ∑ M, P M μ * Q ν M = (1 : Matrix κ κ ℂ) ν μ := fun ν ↦ by
        rw [← hQP, mul_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      simp [h, one_apply]
    rw [this]
    exact Submodule.sum_mem _ fun M _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨M, rfl⟩)

/-- Recombining an invariant family by an intertwiner `D Q = Q Θ`. -/
private theorem mulVec_sum_smul {κ κ' : Type*} [Fintype κ] [Fintype κ'] {R : Matrix ι ι ℂ}
    {v : κ → ι → ℂ} {D : Matrix κ κ ℂ} {Θ : Matrix κ' κ' ℂ} {Q : Matrix κ κ' ℂ}
    (hv : ∀ μ, R *ᵥ v μ = ∑ ν, D ν μ • v ν) (hDQ : D * Q = Q * Θ) (M : κ') :
    R *ᵥ ∑ μ, Q μ M • v μ = ∑ N, Θ N M • ∑ μ, Q μ N • v μ := by
  have h : ∀ ν, ∑ μ, Q μ M * D ν μ = ∑ N, Θ N M * Q ν N := fun ν ↦ by
    have := congrFun (congrFun hDQ ν) M
    simp only [mul_apply] at this
    simp only [mul_comm (Q _ M), mul_comm (Θ _ M), this]
  calc R *ᵥ ∑ μ, Q μ M • v μ = ∑ ν, (∑ μ, Q μ M * D ν μ) • v ν := by
        simp only [mulVec_sum, mulVec_smul, hv, Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm
    _ = ∑ N, Θ N M • ∑ μ, Q μ N • v μ := by
        simp only [h, Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm

end Adapted

section Maschke

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The representation of `G` on `ι → ℂ` by the matrices `ρ g`. -/
noncomputable def mulVecRepresentation (ρ : G →* Matrix ι ι ℂ) :
    Representation ℂ G (ι → ℂ) where
  toFun g := toLin' (ρ g)
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := by simp [toLin'_mul, Module.End.mul_eq_comp]

/-- `mulVecRepresentation ρ g` acts by `v ↦ ρ(g) v`. -/
theorem mulVecRepresentation_apply (ρ : G →* Matrix ι ι ℂ) (g : G) (v : ι → ℂ) :
    mulVecRepresentation ρ g v = ρ g *ᵥ v := rfl

/-- **The base case:** a subrepresentation with no proper nonzero subrepresentation is a copy of
`Θ` or an irreducible block inequivalent to `Θ`. -/
private theorem isAdapted_of_forall_le (Θ : G → Matrix (Fin d) (Fin d) ℂ)
    (ρ : G →* Matrix ι ι ℂ)
    (W : Subrepresentation (mulVecRepresentation ρ))
    (hW : ∀ W' : Subrepresentation (mulVecRepresentation ρ), W' ≤ W → W' = ⊥ ∨ W' = W) :
    IsAdapted Θ ρ W.toSubmodule := by
  classical
  by_cases h0 : W.toSubmodule = ⊥
  · refine ⟨Empty, Empty, inferInstance, inferInstance, Empty.elim, fun J ↦ J.elim,
      fun x ↦ isEmptyElim x, linearIndependent_empty_type, ?_, fun J ↦ J.elim, fun J ↦ J.elim,
      fun J ↦ J.elim, fun _ _ J ↦ J.elim, fun _ J ↦ J.elim⟩
    rw [h0, Set.range_eq_empty, Submodule.span_empty]
  set m := finrank ℂ W.toSubmodule
  let bW : Basis (Fin m) ℂ W.toSubmodule := Module.finBasis ℂ W.toSubmodule
  let D : G → Matrix (Fin m) (Fin m) ℂ := fun g ↦ LinearMap.toMatrix bW bW (W.toRepresentation g)
  let v : Fin m → ι → ℂ := fun μ ↦ bW μ
  have hv : ∀ g μ, ρ g *ᵥ v μ = ∑ ν, D g ν μ • v ν := fun g μ ↦ by
    have h := bW.sum_repr (W.toRepresentation g (bW μ))
    have h' := congrArg Subtype.val h
    rw [Submodule.coe_sum] at h'
    simp only [Submodule.coe_smul] at h'
    simp only [v, D, LinearMap.toMatrix_apply]
    rw [h']
    rfl
  have hvli : LinearIndependent ℂ v :=
    bW.linearIndependent.map' W.toSubmodule.subtype (Submodule.ker_subtype _)
  have hvspan : Submodule.span ℂ (Set.range v) = W.toSubmodule := by
    rw [show v = W.toSubmodule.subtype ∘ bW from rfl, Set.range_comp, ← Submodule.map_span,
      bW.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hDmul : ∀ g x, bW.equivFun (W.toRepresentation g x) = D g *ᵥ bW.equivFun x :=
    fun g x ↦ by simp only [Basis.equivFun_apply, D, LinearMap.toMatrix_mulVec_repr]
  have hirr : IsIrreducibleAction D := by
    intro S hS
    let S' : Subrepresentation (mulVecRepresentation ρ) :=
      { toSubmodule := (S.map bW.equivFun.symm.toLinearMap).map W.toSubmodule.subtype
        apply_mem_toSubmodule := by
          rintro g _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
          refine ⟨_, ⟨D g *ᵥ s, hS g s hs, rfl⟩, ?_⟩
          have : bW.equivFun.symm (D g *ᵥ s) = W.toRepresentation g (bW.equivFun.symm s) :=
            bW.equivFun.injective (by rw [hDmul, LinearEquiv.apply_symm_apply,
              LinearEquiv.apply_symm_apply])
          simp only [LinearEquiv.coe_coe, Submodule.subtype_apply, this]
          rfl }
    have hmem : ∀ x, x ∈ S' ↔ ∃ s ∈ S, (bW.equivFun.symm s : ι → ℂ) = x := fun x ↦ by
      change x ∈ (S.map _).map _ ↔ _
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        exact ⟨s, hs, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    have hle : S' ≤ W := fun x hx ↦ by
      obtain ⟨s, -, rfl⟩ := (hmem x).1 hx
      exact (bW.equivFun.symm s).2
    rcases hW S' hle with h | h
    · refine Or.inl ((Submodule.eq_bot_iff S).2 fun s hs ↦ ?_)
      have hx : (bW.equivFun.symm s : ι → ℂ) ∈ S' := (hmem _).2 ⟨s, hs, rfl⟩
      rw [h] at hx
      change _ ∈ (⊥ : Submodule ℂ (ι → ℂ)) at hx
      rw [Submodule.mem_bot, ZeroMemClass.coe_eq_zero] at hx
      exact (LinearEquiv.map_eq_zero_iff _).1 hx
    · refine Or.inr (eq_top_iff.2 fun s _ ↦ ?_)
      have hx : (bW.equivFun.symm s : ι → ℂ) ∈ S' := by
        rw [h]
        exact (bW.equivFun.symm s).2
      obtain ⟨t, ht, hts⟩ := (hmem _).1 hx
      rwa [← bW.equivFun.symm.injective (Subtype.ext hts)]
  by_cases hP : ∃ (P : Matrix (Fin d) (Fin m) ℂ) (Q : Matrix (Fin m) (Fin d) ℂ),
      P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Θ g * P = P * D g
  · obtain ⟨P, Q, hPQ, hQP, hΘ⟩ := hP
    let c : Fin d → ι → ℂ := fun M ↦ ∑ μ, Q μ M • v μ
    have hcli : LinearIndependent ℂ c := linearIndependent_sum_smul hvli hPQ
    have hcspan : Submodule.span ℂ (Set.range c) = W.toSubmodule := by
      rw [span_range_sum_smul v hQP, hvspan]
    have hDQ : ∀ g, D g * Q = Q * Θ g := fun g ↦ by
      calc D g * Q = Q * (Θ g * P) * Q := by rw [hΘ, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
        _ = Q * Θ g := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hPQ, Matrix.mul_one]
    refine ⟨Unit, Empty, inferInstance, inferInstance, Empty.elim, fun J ↦ J.elim,
      Sum.elim (fun p ↦ c p.1) fun p ↦ p.1.elim, ?_, ?_, fun J ↦ J.elim, fun J ↦ J.elim,
      fun J ↦ J.elim, fun g M _ ↦ mulVec_sum_smul (hv g) (hDQ g) M, fun _ J ↦ J.elim⟩
    · refine (hcli.comp Prod.fst fun p q h ↦ Prod.ext h (Subsingleton.elim _ _)).sum_type
        linearIndependent_empty_type ?_
      exact Disjoint.mono_right (Submodule.span_le.2 (by rintro _ ⟨⟨J, _⟩, _⟩; exact J.elim))
        disjoint_bot_right
    · have hr : Set.range (fun p : Fin d × Unit ↦ c p.1) = Set.range c :=
        Prod.fst_surjective.range_comp c
      rw [Set.Sum.elim_range, Set.range_eq_empty (f := fun p : Σ J : Empty, _ ↦ _),
        Set.union_empty, hr, hcspan]
  · refine ⟨Empty, Unit, inferInstance, inferInstance, fun _ ↦ m, fun _ ↦ D,
      Sum.elim (fun p ↦ p.2.elim) fun p ↦ v p.2, ?_, ?_, fun _ ↦ hirr, fun _ ↦ ?_,
      fun _ ↦ hP, fun _ _ J ↦ J.elim, fun g _ μ ↦ hv g μ⟩
    · refine linearIndependent_empty_type.sum_type
        (hvli.comp (fun p : Σ _ : Unit, Fin m ↦ p.2) ?_) ?_
      · rintro ⟨⟨⟩, μ⟩ ⟨⟨⟩, ν⟩ (h : μ = ν)
        rw [h]
      exact Disjoint.mono_left (Submodule.span_le.2 (by rintro _ ⟨⟨_, J⟩, _⟩; exact J.elim))
        disjoint_bot_left
    · have hr : Set.range (fun p : Σ _ : Unit, Fin m ↦ v p.2) = Set.range v :=
        (show Function.Surjective fun p : Σ _ : Unit, Fin m ↦ p.2 from
          fun μ ↦ ⟨⟨(), μ⟩, rfl⟩).range_comp v
      rw [Set.Sum.elim_range, Set.range_eq_empty (f := fun p : Fin d × Empty ↦ _),
        Set.empty_union, hr, hvspan]
    · exact Nat.pos_of_ne_zero fun h ↦ h0 (Submodule.finrank_eq_zero.1 h)

/-- **Complete reducibility, for subrepresentations:** every subrepresentation has a complement
when every invariant subspace has an invariant complement. -/
private theorem exists_isCompl_subrepresentation {ρ : G →* Matrix ι ι ℂ}
    (hρ : HasInvariantComplements fun g ↦ ρ g)
    (W : Subrepresentation (mulVecRepresentation ρ)) : ∃ C, IsCompl W C := by
  obtain ⟨C, hC, hWC⟩ := hρ W.toSubmodule fun g v hv ↦ W.apply_mem_toSubmodule g hv
  refine ⟨⟨C, fun g _ hv ↦ hC g _ hv⟩, ⟨disjoint_iff.2 (Subrepresentation.toSubmodule_injective
    (disjoint_iff.1 hWC.disjoint)), codisjoint_iff.2 (Subrepresentation.toSubmodule_injective
    (codisjoint_iff.1 hWC.codisjoint))⟩⟩

/-- Every subrepresentation is the span of a family adapted to `Θ` when every subrepresentation
has a complement: induction on the dimension. -/
private theorem isAdapted_subrepresentation (Θ : G → Matrix (Fin d) (Fin d) ℂ)
    (ρ : G →* Matrix ι ι ℂ)
    (hcompl : ∀ W : Subrepresentation (mulVecRepresentation ρ), ∃ C, IsCompl W C)
    (W : Subrepresentation (mulVecRepresentation ρ)) :
    IsAdapted Θ ρ W.toSubmodule := by
  induction h : finrank ℂ W.toSubmodule using Nat.strong_induction_on generalizing W with
  | _ k ih =>
  by_cases hW : ∀ W' : Subrepresentation (mulVecRepresentation ρ), W' ≤ W → W' = ⊥ ∨ W' = W
  · exact isAdapted_of_forall_le Θ ρ W hW
  push Not at hW
  obtain ⟨W₁, hle, hbot, hne⟩ := hW
  obtain ⟨C, hC⟩ := hcompl W₁
  have hle' : W₁.toSubmodule ≤ W.toSubmodule := hle
  have hdisj : W₁.toSubmodule ⊓ C.toSubmodule = ⊥ :=
    congrArg Subrepresentation.toSubmodule (disjoint_iff.1 hC.disjoint)
  have hcodisj : W₁.toSubmodule ⊔ C.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule (codisjoint_iff.1 hC.codisjoint)
  have hsup : W₁.toSubmodule ⊔ (W ⊓ C).toSubmodule = W.toSubmodule := by
    rw [Subrepresentation.toSubmodule_inf, inf_comm, ← sup_inf_assoc_of_le _ hle', hcodisj,
      top_inf_eq]
  have hlt₁ : finrank ℂ W₁.toSubmodule < k := h ▸ Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne hle' fun h' ↦ hne (Subrepresentation.toSubmodule_injective h'))
  have hlt₂ : finrank ℂ (W ⊓ C).toSubmodule < k := by
    refine h ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun h' ↦ hbot ?_)
    have hWC : W.toSubmodule ≤ C.toSubmodule := by
      rw [← h', Subrepresentation.toSubmodule_inf]
      exact inf_le_right
    exact Subrepresentation.toSubmodule_injective
      (eq_bot_iff.2 (hdisj ▸ le_inf le_rfl (hle'.trans hWC)))
  rw [← hsup]
  refine isAdapted_sup (ih _ hlt₁ W₁ rfl) (ih _ hlt₂ (W ⊓ C) rfl) (disjoint_iff.2 ?_)
  rw [Subrepresentation.toSubmodule_inf, ← inf_assoc, inf_right_comm, hdisj, bot_inf_eq]

/-- **Complete reducibility, matrix form.** Let `ρ` be a representation of a group `G` by complex
matrices whose invariant subspaces have invariant complements, and `Θ` a family of `d × d`
matrices. There is an invertible `U` bringing `ρ` to the block form
`U ρ(g) U⁻¹ = (⊕_{J < k₀} Θ(g)) ⊕ (⊕_{J < k₁} D^J(g))`, with every `D^J` irreducible, of positive
dimension and not equivalent to `Θ`. Source: arXiv:1708.00362v2, `thm:GenWigEck` (line 560) and
`rem:uniqueCoice` (line 583). -/
theorem exists_mul_eq_fromBlocks_mul_of_hasInvariantComplements
    (Θ : G → Matrix (Fin d) (Fin d) ℂ) (ρ : G →* Matrix ι ι ℂ)
    (hρ : HasInvariantComplements fun g ↦ ρ g) :
    ∃ (k₀ k₁ : ℕ) (n : Fin k₁ → ℕ) (D : ∀ J, G → Matrix (Fin (n J)) (Fin (n J)) ℂ)
      (U : Matrix ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) ι ℂ)
      (V : Matrix ι ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) ℂ),
      (∀ J, IsIrreducibleAction (D J)) ∧ (∀ J, 0 < n J) ∧
      (∀ J, ¬ ∃ (P : Matrix (Fin d) (Fin (n J)) ℂ) (Q : Matrix (Fin (n J)) (Fin d) ℂ),
        P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Θ g * P = P * D J g) ∧
      U * V = 1 ∧ V * U = 1 ∧
      ∀ g, U * ρ g =
        fromBlocks (blockDiagonal fun _ ↦ Θ g) 0 0 (blockDiagonal' fun J ↦ D J g) * U := by
  classical
  obtain ⟨K₀, K₁, _, _, n, D, b, hli, hspan, hirr, hpos, hne, hb₀, hb₁⟩ :=
    isAdapted_subrepresentation Θ ρ (exists_isCompl_subrepresentation hρ) ⊤
  let e₀ := Fintype.equivFin K₀
  let e₁ := Fintype.equivFin K₁
  let e : (Fin d × Fin (Fintype.card K₀)) ⊕
      (Σ J : Fin (Fintype.card K₁), Fin (n (e₁.symm J))) ≃ (Fin d × K₀) ⊕ (Σ J, Fin (n J)) :=
    Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) e₀.symm)
      (Equiv.sigmaCongrLeft (β := fun J ↦ Fin (n J)) e₁.symm)
  have hcspan : ⊤ ≤ Submodule.span ℂ (Set.range (b ∘ e)) := by
    rw [e.surjective.range_comp, hspan]
    exact le_rfl
  let bB := Basis.mk (hli.comp e e.injective) hcspan
  refine ⟨_, _, fun J ↦ n (e₁.symm J), fun J ↦ D (e₁.symm J), bB.toMatrix (Pi.basisFun ℂ ι),
    (Pi.basisFun ℂ ι).toMatrix bB, fun J ↦ hirr _, fun J ↦ hpos _, fun J ↦ hne _,
    bB.toMatrix_mul_toMatrix_flip _, (Pi.basisFun ℂ ι).toMatrix_mul_toMatrix_flip _, fun g ↦ ?_⟩
  have hV : ρ g * (Pi.basisFun ℂ ι).toMatrix bB = (Pi.basisFun ℂ ι).toMatrix bB *
      fromBlocks (blockDiagonal fun _ ↦ Θ g) 0 0 (blockDiagonal' fun J ↦ D (e₁.symm J) g) := by
    ext x (⟨M, J⟩ | ⟨J, μ⟩)
    · have := congrFun (hb₀ g M (e₀.symm J)) x
      simp [bB, e, mul_apply, Basis.toMatrix_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
        blockDiagonal_apply, mulVec, dotProduct, Finset.sum_apply] at this ⊢
      simp only [this, mul_comm]
    · have := congrFun (hb₁ g (e₁.symm J) μ) x
      simp [bB, e, mul_apply, Basis.toMatrix_apply, Fintype.sum_sum_type, Fintype.sum_sigma,
        blockDiagonal'_apply, mulVec, dotProduct, Finset.sum_apply] at this ⊢
      simp only [this, mul_comm]
  calc bB.toMatrix (Pi.basisFun ℂ ι) * ρ g = bB.toMatrix (Pi.basisFun ℂ ι) * ρ g *
        ((Pi.basisFun ℂ ι).toMatrix bB * bB.toMatrix (Pi.basisFun ℂ ι)) := by
        rw [(Pi.basisFun ℂ ι).toMatrix_mul_toMatrix_flip, Matrix.mul_one]
    _ = bB.toMatrix (Pi.basisFun ℂ ι) * (ρ g * (Pi.basisFun ℂ ι).toMatrix bB) *
        bB.toMatrix (Pi.basisFun ℂ ι) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hV, ← Matrix.mul_assoc, bB.toMatrix_mul_toMatrix_flip, Matrix.one_mul]

/-- **Complete reducibility, matrix form, for a compact group.** The case of
`Matrix.exists_mul_eq_fromBlocks_mul_of_hasInvariantComplements` for a continuous representation
of a compact group (`Matrix.hasInvariantComplements_of_continuous`). Source: arXiv:1708.00362v2,
`thm:GenWigEck` (line 560) and `rem:uniqueCoice` (line 583), for `G` finite or compact Lie
(line 446). -/
theorem exists_mul_eq_fromBlocks_mul_of_continuous [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (Θ : G → Matrix (Fin d) (Fin d) ℂ) (ρ : G →* Matrix ι ι ℂ)
    (hρ : Continuous ρ) :
    ∃ (k₀ k₁ : ℕ) (n : Fin k₁ → ℕ) (D : ∀ J, G → Matrix (Fin (n J)) (Fin (n J)) ℂ)
      (U : Matrix ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) ι ℂ)
      (V : Matrix ι ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) ℂ),
      (∀ J, IsIrreducibleAction (D J)) ∧ (∀ J, 0 < n J) ∧
      (∀ J, ¬ ∃ (P : Matrix (Fin d) (Fin (n J)) ℂ) (Q : Matrix (Fin (n J)) (Fin d) ℂ),
        P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Θ g * P = P * D J g) ∧
      U * V = 1 ∧ V * U = 1 ∧
      ∀ g, U * ρ g =
        fromBlocks (blockDiagonal fun _ ↦ Θ g) 0 0 (blockDiagonal' fun J ↦ D J g) * U :=
  exists_mul_eq_fromBlocks_mul_of_hasInvariantComplements Θ ρ
    (hasInvariantComplements_of_continuous ρ hρ)

/-- **Complete reducibility, matrix form, for a unitary representation** of any group, with no
topology. The case of `Matrix.exists_mul_eq_fromBlocks_mul_of_hasInvariantComplements` with the
orthogonal complements (`Matrix.hasInvariantComplements_of_unitary`). Source:
arXiv:1708.00362v2, `thm:GenWigEck` (line 560) and `rem:uniqueCoice` (line 583); the
representations of the source are unitary and finite dimensional (line 463). -/
theorem exists_mul_eq_fromBlocks_mul_of_unitary (Θ : G → Matrix (Fin d) (Fin d) ℂ)
    (ρ : G →* Matrix ι ι ℂ) (hρ : ∀ g, ρ g ∈ unitaryGroup ι ℂ) :
    ∃ (k₀ k₁ : ℕ) (n : Fin k₁ → ℕ) (D : ∀ J, G → Matrix (Fin (n J)) (Fin (n J)) ℂ)
      (U : Matrix ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) ι ℂ)
      (V : Matrix ι ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) ℂ),
      (∀ J, IsIrreducibleAction (D J)) ∧ (∀ J, 0 < n J) ∧
      (∀ J, ¬ ∃ (P : Matrix (Fin d) (Fin (n J)) ℂ) (Q : Matrix (Fin (n J)) (Fin d) ℂ),
        P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Θ g * P = P * D J g) ∧
      U * V = 1 ∧ V * U = 1 ∧
      ∀ g, U * ρ g =
        fromBlocks (blockDiagonal fun _ ↦ Θ g) 0 0 (blockDiagonal' fun J ↦ D J g) * U :=
  exists_mul_eq_fromBlocks_mul_of_hasInvariantComplements Θ ρ
    (hasInvariantComplements_of_unitary hρ)

/-- **Complete reducibility, matrix form (Maschke).** The case of
`Matrix.exists_mul_eq_fromBlocks_mul_of_continuous` for a finite group with the discrete
topology. Source: arXiv:1708.00362v2, `thm:GenWigEck` (line 560) and `rem:uniqueCoice`
(line 583). -/
theorem exists_mul_eq_fromBlocks_mul [Finite G] (Θ : G → Matrix (Fin d) (Fin d) ℂ)
    (ρ : G →* Matrix ι ι ℂ) :
    ∃ (k₀ k₁ : ℕ) (n : Fin k₁ → ℕ) (D : ∀ J, G → Matrix (Fin (n J)) (Fin (n J)) ℂ)
      (U : Matrix ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) ι ℂ)
      (V : Matrix ι ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) ℂ),
      (∀ J, IsIrreducibleAction (D J)) ∧ (∀ J, 0 < n J) ∧
      (∀ J, ¬ ∃ (P : Matrix (Fin d) (Fin (n J)) ℂ) (Q : Matrix (Fin (n J)) (Fin d) ℂ),
        P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Θ g * P = P * D J g) ∧
      U * V = 1 ∧ V * U = 1 ∧
      ∀ g, U * ρ g =
        fromBlocks (blockDiagonal fun _ ↦ Θ g) 0 0 (blockDiagonal' fun J ↦ D J g) * U := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  exact exists_mul_eq_fromBlocks_mul_of_continuous Θ ρ continuous_of_discreteTopology

end Maschke

end Matrix

/-! ### The coefficients of the Wigner–Eckart theorem -/

namespace Matrix

variable {ι 𝔍₀ κ : Type*} [Fintype ι] [Fintype 𝔍₀] [DecidableEq 𝔍₀] [DecidableEq κ] {d : ℕ}

/-- **The coefficients of the Wigner–Eckart theorem are unique.** For an invertible `U` and
`d > 0`, the constants `c_J` are determined by the matrix `T_{M,x} = Σ_J c_J U_{(M,J),x}`: pair
the row `M` with the column `(M, J)` of `U⁻¹`. -/
theorem eq_of_forall_sum_mul_eq [NeZero d] {U : Matrix ((Fin d × 𝔍₀) ⊕ κ) ι ℂ}
    {V : Matrix ι ((Fin d × 𝔍₀) ⊕ κ) ℂ} (hUV : U * V = 1) {c c' : 𝔍₀ → ℂ}
    (h : ∀ M x, ∑ J, c J * U (.inl (M, J)) x = ∑ J, c' J * U (.inl (M, J)) x) : c = c' := by
  funext J₀
  have key : ∀ c : 𝔍₀ → ℂ,
      ∑ x, (∑ J, c J * U (.inl (0, J)) x) * V x (.inl (0, J₀)) = c J₀ := fun c ↦ by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← mul_apply, hUV, one_apply]
    simp
  rw [← key c, ← key c']
  simp only [h]

end Matrix

/-! ### The contragredient tensor product of two projective representations -/

namespace ProjectiveRepresentation

variable {G : Type} [Group G] {γ : ScalarCocycle G} {D₁ D₂ : ℕ}

/-- **The representation `X^∨ ⊗ Y`** of two projective representations with the same multiplier,
`g ↦ (X(g)⁻¹)ᵀ ⊗ Y(g)`. The multipliers cancel, so it is a linear representation. Source:
arXiv:1708.00362v2, `lem:WigEckClassA` (line 1200), where `\overline{D^j_γ} ⊗ D^l_γ` is
decomposed. -/
noncomputable def contragredientKronecker (X : ProjectiveRepresentation (D := D₁) γ)
    (Y : ProjectiveRepresentation (D := D₂) γ) :
    G →* Matrix (Fin D₁ × Fin D₂) (Fin D₁ × Fin D₂) ℂ where
  toFun g := (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ)ᵀ ⊗ₖ (Y.X g : Matrix (Fin D₂) (Fin D₂) ℂ)
  map_one' := by
    have h : (γ (1, 1) : ℂ) • (↑(X.X 1)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) = 1 := by
      calc (γ (1, 1) : ℂ) • (↑(X.X 1)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) =
          ↑(X.X 1)⁻¹ * ((γ (1, 1) : ℂ) • 1) := by rw [Matrix.mul_smul, Matrix.mul_one]
        _ = 1 := by rw [← val_one, Units.inv_mul]
    simp only [val_one Y, kronecker_smul, ← smul_kronecker, ← transpose_smul, h, transpose_one,
      one_kronecker_one]
  map_mul' g h := by
    rw [← mul_kronecker_mul, ← transpose_mul, Y.map_mul, kronecker_smul, ← smul_kronecker,
      ← transpose_smul, ← val_inv_mul]

/-- `contragredientKronecker X Y g = (X(g)⁻¹)ᵀ ⊗ Y(g)`. -/
theorem contragredientKronecker_apply (X : ProjectiveRepresentation (D := D₁) γ)
    (Y : ProjectiveRepresentation (D := D₂) γ) (g : G) :
    contragredientKronecker X Y g =
      (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ)ᵀ ⊗ₖ (Y.X g : Matrix (Fin D₂) (Fin D₂) ℂ) :=
  rfl

/-- `X^∨ ⊗ Y` is continuous when `X` and `Y` are continuous as maps to the invertible
matrices. -/
theorem continuous_contragredientKronecker [TopologicalSpace G]
    {X : ProjectiveRepresentation (D := D₁) γ} {Y : ProjectiveRepresentation (D := D₂) γ}
    (hX : Continuous X.X) (hY : Continuous Y.X) : Continuous (contragredientKronecker X Y) :=
  continuous_matrix fun i j ↦
    ((Units.continuous_coe_inv.comp hX).matrix_elem j.1 i.1).mul
      ((Units.continuous_val.comp hY).matrix_elem i.2 j.2)

/-- `X^∨ ⊗ Y` is unitary when `X` and `Y` are: for a unitary `X`, `(X(g)⁻¹)ᵀ` is the complex
conjugate `\overline{X(g)}` (`LGT.MPS.inv_transpose_eq_map_conj`). -/
theorem contragredientKronecker_mem_unitaryGroup {X : ProjectiveRepresentation (D := D₁) γ}
    {Y : ProjectiveRepresentation (D := D₂) γ}
    (hX : ∀ g, (X.X g : Matrix (Fin D₁) (Fin D₁) ℂ) ∈ unitaryGroup (Fin D₁) ℂ)
    (hY : ∀ g, (Y.X g : Matrix (Fin D₂) (Fin D₂) ℂ) ∈ unitaryGroup (Fin D₂) ℂ) (g : G) :
    contragredientKronecker X Y g ∈ unitaryGroup (Fin D₁ × Fin D₂) ℂ := by
  rw [contragredientKronecker_apply, LGT.MPS.inv_transpose_eq_map_conj (hX g)]
  exact kronecker_mem_unitary (map_star_mem_unitaryGroup_iff.mpr (hX g)) (hY g)

end ProjectiveRepresentation

/-! ### Proposition `lem:WigEckClassA` for a compact or finite group -/

namespace LGT

namespace MPS

variable {G : Type} [Group G] {γ : ScalarCocycle G} {d D₁ D₂ : ℕ}
  {Θ : G → Matrix (Fin d) (Fin d) ℂ}

section General

/-- **Proposition `lem:WigEckClassA` from complete reducibility.** Let `𝓒 = D^{J₀}` be
irreducible and `X`, `Y` projective representations with the same multiplier `γ` such that every
subspace invariant under `X^∨ ⊗ Y`, `X^∨(g) = (X(g)⁻¹)ᵀ`, has an invariant complement. There is a
decomposition `U` of `X^∨ ⊗ Y` into `k₀` copies of `D^{J₀}` and irreducible blocks `D^J` not
equivalent to `D^{J₀}`, and `A` satisfies `Σ_{i'} 𝓒(g)_{ii'} A^{i'} = X(g)⁻¹ A^i Y(g)`
(`eq:AGroupTrans`) if and only if `A^M_{mn} = Σ_{J < k₀} α_J U_{(M,J),(m,n)}` for some constants
`α_J`. The decomposition is `Matrix.exists_mul_eq_fromBlocks_mul_of_hasInvariantComplements`,
and the equivalence is `LGT.MPS.elementaryABlock_iff_exists_eq_sum`. Source:
arXiv:1708.00362v2, `def:ElementaryAblock` (line 1191) and `lem:WigEckClassA` (line 1200, proof
at lines 2320–2336), with `thm:GenWigEck` (line 560). -/
theorem exists_elementaryABlock_iff_of_hasInvariantComplements (hΘ : IsIrreducibleAction Θ)
    (X : ProjectiveRepresentation (D := D₁) γ) (Y : ProjectiveRepresentation (D := D₂) γ)
    (h : HasInvariantComplements fun g ↦ X.contragredientKronecker Y g) :
    ∃ (k₀ k₁ : ℕ) (n : Fin k₁ → ℕ) (D : ∀ J, G → Matrix (Fin (n J)) (Fin (n J)) ℂ)
      (U : Matrix ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) (Fin D₁ × Fin D₂) ℂ)
      (V : Matrix (Fin D₁ × Fin D₂) ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) ℂ),
      (∀ J, IsIrreducibleAction (D J)) ∧ (∀ J, 0 < n J) ∧
      (∀ J, ¬ ∃ (P : Matrix (Fin d) (Fin (n J)) ℂ) (Q : Matrix (Fin (n J)) (Fin d) ℂ),
        P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Θ g * P = P * D J g) ∧
      U * V = 1 ∧ V * U = 1 ∧
      (∀ g, U * ((↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ)ᵀ ⊗ₖ (Y.X g : Matrix _ _ ℂ)) =
        fromBlocks (blockDiagonal fun _ ↦ Θ g) 0 0 (blockDiagonal' fun J ↦ D J g) * U) ∧
      ∀ A : Fin d → Matrix (Fin D₁) (Fin D₂) ℂ,
        (∀ g i, ∑ i', Θ g i i' • A i' =
          (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) * A i * (Y.X g : Matrix _ _ ℂ)) ↔
        ∃ c : Fin k₀ → ℂ, ∀ M m n, A M m n = ∑ J, c J * U (.inl (M, J)) (m, n) := by
  obtain ⟨k₀, k₁, n, D, U, V, hD, hn, hne, hUV, hVU, hU⟩ :=
    Matrix.exists_mul_eq_fromBlocks_mul_of_hasInvariantComplements Θ
      (X.contragredientKronecker Y) h
  exact ⟨k₀, k₁, n, D, U, V, hD, hn, hne, hUV, hVU, hU, fun _ ↦
    elementaryABlock_iff_exists_eq_sum hΘ hD hne hUV hVU hU⟩

/-- **The multiplicity in Proposition `lem:WigEckClassA`.** In the setting of
`LGT.MPS.exists_elementaryABlock_iff_of_hasInvariantComplements`, with `𝓒` of positive
dimension, the solutions `A` of `eq:AGroupTrans` form a space of dimension `k₀`, the multiplicity
of `D^{J₀}` in `X^∨ ⊗ Y`: the constants `α_J` are unique. Source: arXiv:1708.00362v2,
`lem:WigEckClassA` (line 1200), where the `α_J` are "arbitrary constants", one for each copy of
`D^{J₀}`. -/
theorem exists_finrank_elementaryABlock_of_hasInvariantComplements [NeZero d]
    (hΘ : IsIrreducibleAction Θ)
    (X : ProjectiveRepresentation (D := D₁) γ) (Y : ProjectiveRepresentation (D := D₂) γ)
    (h : HasInvariantComplements fun g ↦ X.contragredientKronecker Y g) :
    ∃ (k₀ k₁ : ℕ) (n : Fin k₁ → ℕ) (D : ∀ J, G → Matrix (Fin (n J)) (Fin (n J)) ℂ)
      (U : Matrix ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) (Fin D₁ × Fin D₂) ℂ)
      (V : Matrix (Fin D₁ × Fin D₂) ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) ℂ),
      (∀ J, IsIrreducibleAction (D J)) ∧ (∀ J, 0 < n J) ∧
      (∀ J, ¬ ∃ (P : Matrix (Fin d) (Fin (n J)) ℂ) (Q : Matrix (Fin (n J)) (Fin d) ℂ),
        P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Θ g * P = P * D J g) ∧
      U * V = 1 ∧ V * U = 1 ∧
      (∀ g, U * ((↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ)ᵀ ⊗ₖ (Y.X g : Matrix _ _ ℂ)) =
        fromBlocks (blockDiagonal fun _ ↦ Θ g) 0 0 (blockDiagonal' fun J ↦ D J g) * U) ∧
      ∀ S : Submodule ℂ (Fin d → Matrix (Fin D₁) (Fin D₂) ℂ),
        (∀ A, A ∈ S ↔ ∀ g i, ∑ i', Θ g i i' • A i' =
          (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) * A i * (Y.X g : Matrix _ _ ℂ)) →
        Module.finrank ℂ S = k₀ := by
  obtain ⟨k₀, k₁, n, D, U, V, hD, hn, hne, hUV, hVU, hU, hA⟩ :=
    exists_elementaryABlock_iff_of_hasInvariantComplements hΘ X Y h
  refine ⟨k₀, k₁, n, D, U, V, hD, hn, hne, hUV, hVU, hU, fun S hS ↦ ?_⟩
  let L : (Fin k₀ → ℂ) →ₗ[ℂ] (Fin d → Matrix (Fin D₁) (Fin D₂) ℂ) :=
    { toFun := fun c M ↦ Matrix.of fun m n ↦ ∑ J, c J * U (.inl (M, J)) (m, n)
      map_add' := fun c c' ↦ by
        ext M m n
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        ext M m n
        simp [Finset.mul_sum, mul_assoc] }
  have hL : Function.Injective L := fun c c' h ↦
    Matrix.eq_of_forall_sum_mul_eq hUV fun M x ↦ by
      simpa [L] using congrFun (congrFun (congrFun h M) x.1) x.2
  have hSL : S = LinearMap.range L := by
    ext A
    rw [hS, hA, LinearMap.mem_range]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, funext fun M ↦ Matrix.ext fun m n ↦ (hc M m n).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, fun M m n ↦ rfl⟩
  rw [hSL, LinearMap.finrank_range_of_inj hL, Module.finrank_fin_fun]


/-- **Proposition `lem:WigEckClassA` for unitary representations, as printed**, for any group
and with no topology. For unitary `X` and `Y` the representation `X^∨ ⊗ Y` is unitary
(`Matrix.ProjectiveRepresentation.contragredientKronecker_mem_unitaryGroup`), so its invariant
subspaces have invariant orthogonal complements (`Matrix.hasInvariantComplements_of_unitary`);
the decomposition `U` is one of `\overline{X} ⊗ Y`, and the conclusion is that of
`LGT.MPS.exists_elementaryABlock_iff_of_hasInvariantComplements`. Source: arXiv:1708.00362v2,
`lem:WigEckClassA` (line 1200); the representations of the source are unitary and finite
dimensional (lines 457–463). -/
theorem exists_elementaryABlock_iff_of_unitary_of_unitary (hΘ : IsIrreducibleAction Θ)
    (X : ProjectiveRepresentation (D := D₁) γ) (Y : ProjectiveRepresentation (D := D₂) γ)
    (hXu : ∀ g, (X.X g : Matrix (Fin D₁) (Fin D₁) ℂ) ∈ unitaryGroup (Fin D₁) ℂ)
    (hYu : ∀ g, (Y.X g : Matrix (Fin D₂) (Fin D₂) ℂ) ∈ unitaryGroup (Fin D₂) ℂ) :
    ∃ (k₀ k₁ : ℕ) (n : Fin k₁ → ℕ) (D : ∀ J, G → Matrix (Fin (n J)) (Fin (n J)) ℂ)
      (U : Matrix ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) (Fin D₁ × Fin D₂) ℂ)
      (V : Matrix (Fin D₁ × Fin D₂) ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) ℂ),
      (∀ J, IsIrreducibleAction (D J)) ∧ (∀ J, 0 < n J) ∧
      (∀ J, ¬ ∃ (P : Matrix (Fin d) (Fin (n J)) ℂ) (Q : Matrix (Fin (n J)) (Fin d) ℂ),
        P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Θ g * P = P * D J g) ∧
      U * V = 1 ∧ V * U = 1 ∧
      (∀ g, U * ((X.X g : Matrix (Fin D₁) (Fin D₁) ℂ).map (starRingEnd ℂ) ⊗ₖ
          (Y.X g : Matrix _ _ ℂ)) =
        fromBlocks (blockDiagonal fun _ ↦ Θ g) 0 0 (blockDiagonal' fun J ↦ D J g) * U) ∧
      ∀ A : Fin d → Matrix (Fin D₁) (Fin D₂) ℂ,
        (∀ g i, ∑ i', Θ g i i' • A i' =
          (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) * A i * (Y.X g : Matrix _ _ ℂ)) ↔
        ∃ c : Fin k₀ → ℂ, ∀ M m n, A M m n = ∑ J, c J * U (.inl (M, J)) (m, n) := by
  obtain ⟨k₀, k₁, n, D, U, V, hD, hn, hne, hUV, hVU, hU, hA⟩ :=
    exists_elementaryABlock_iff_of_hasInvariantComplements hΘ X Y
      (hasInvariantComplements_of_unitary
        (ProjectiveRepresentation.contragredientKronecker_mem_unitaryGroup hXu hYu))
  exact ⟨k₀, k₁, n, D, U, V, hD, hn, hne, hUV, hVU,
    fun g ↦ by rw [← inv_transpose_eq_map_conj (hXu g)]; exact hU g, hA⟩

/-- **The multiplicity in Proposition `lem:WigEckClassA` for unitary representations**, the case
of `LGT.MPS.exists_finrank_elementaryABlock_of_hasInvariantComplements` with the orthogonal
complements (`Matrix.hasInvariantComplements_of_unitary`). Source: arXiv:1708.00362v2,
`lem:WigEckClassA` (line 1200); the representations of the source are unitary (lines 457–463).
-/
theorem exists_finrank_elementaryABlock_of_unitary [NeZero d] (hΘ : IsIrreducibleAction Θ)
    (X : ProjectiveRepresentation (D := D₁) γ) (Y : ProjectiveRepresentation (D := D₂) γ)
    (hXu : ∀ g, (X.X g : Matrix (Fin D₁) (Fin D₁) ℂ) ∈ unitaryGroup (Fin D₁) ℂ)
    (hYu : ∀ g, (Y.X g : Matrix (Fin D₂) (Fin D₂) ℂ) ∈ unitaryGroup (Fin D₂) ℂ) :
    ∃ (k₀ k₁ : ℕ) (n : Fin k₁ → ℕ) (D : ∀ J, G → Matrix (Fin (n J)) (Fin (n J)) ℂ)
      (U : Matrix ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) (Fin D₁ × Fin D₂) ℂ)
      (V : Matrix (Fin D₁ × Fin D₂) ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) ℂ),
      (∀ J, IsIrreducibleAction (D J)) ∧ (∀ J, 0 < n J) ∧
      (∀ J, ¬ ∃ (P : Matrix (Fin d) (Fin (n J)) ℂ) (Q : Matrix (Fin (n J)) (Fin d) ℂ),
        P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Θ g * P = P * D J g) ∧
      U * V = 1 ∧ V * U = 1 ∧
      (∀ g, U * ((↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ)ᵀ ⊗ₖ (Y.X g : Matrix _ _ ℂ)) =
        fromBlocks (blockDiagonal fun _ ↦ Θ g) 0 0 (blockDiagonal' fun J ↦ D J g) * U) ∧
      ∀ S : Submodule ℂ (Fin d → Matrix (Fin D₁) (Fin D₂) ℂ),
        (∀ A, A ∈ S ↔ ∀ g i, ∑ i', Θ g i i' • A i' =
          (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) * A i * (Y.X g : Matrix _ _ ℂ)) →
        Module.finrank ℂ S = k₀ :=
  exists_finrank_elementaryABlock_of_hasInvariantComplements hΘ X Y
    (hasInvariantComplements_of_unitary
      (ProjectiveRepresentation.contragredientKronecker_mem_unitaryGroup hXu hYu))

end General

section Compact

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **Proposition `lem:WigEckClassA` for a compact group.** Let `𝓒 = D^{J₀}` be irreducible and
`X`, `Y` continuous projective representations of a compact group with the same multiplier `γ`.
There is a decomposition `U` of
`X^∨ ⊗ Y`, `X^∨(g) = (X(g)⁻¹)ᵀ`, into `k₀` copies of `D^{J₀}` and irreducible blocks `D^J`
not equivalent to `D^{J₀}`, and `A` satisfies `Σ_{i'} 𝓒(g)_{ii'} A^{i'} = X(g)⁻¹ A^i Y(g)`
(`eq:AGroupTrans`) if and only if `A^M_{mn} = Σ_{J < k₀} α_J U_{(M,J),(m,n)}` for some constants
`α_J`. The decomposition exists by complete reducibility for the continuous representation
`X^∨ ⊗ Y` (`Matrix.hasInvariantComplements_of_continuous`), and the statement is the case of
`LGT.MPS.exists_elementaryABlock_iff_of_hasInvariantComplements`. Source: arXiv:1708.00362v2,
`def:ElementaryAblock` (line 1191) and `lem:WigEckClassA` (line 1200, proof at lines
2320–2336), with `thm:GenWigEck` (line 560), for `G` finite or compact Lie (line 446). -/
theorem exists_elementaryABlock_iff_of_continuous (hΘ : IsIrreducibleAction Θ)
    (X : ProjectiveRepresentation (D := D₁) γ) (Y : ProjectiveRepresentation (D := D₂) γ)
    (hX : Continuous X.X) (hY : Continuous Y.X) :
    ∃ (k₀ k₁ : ℕ) (n : Fin k₁ → ℕ) (D : ∀ J, G → Matrix (Fin (n J)) (Fin (n J)) ℂ)
      (U : Matrix ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) (Fin D₁ × Fin D₂) ℂ)
      (V : Matrix (Fin D₁ × Fin D₂) ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) ℂ),
      (∀ J, IsIrreducibleAction (D J)) ∧ (∀ J, 0 < n J) ∧
      (∀ J, ¬ ∃ (P : Matrix (Fin d) (Fin (n J)) ℂ) (Q : Matrix (Fin (n J)) (Fin d) ℂ),
        P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Θ g * P = P * D J g) ∧
      U * V = 1 ∧ V * U = 1 ∧
      (∀ g, U * ((↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ)ᵀ ⊗ₖ (Y.X g : Matrix _ _ ℂ)) =
        fromBlocks (blockDiagonal fun _ ↦ Θ g) 0 0 (blockDiagonal' fun J ↦ D J g) * U) ∧
      ∀ A : Fin d → Matrix (Fin D₁) (Fin D₂) ℂ,
        (∀ g i, ∑ i', Θ g i i' • A i' =
          (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) * A i * (Y.X g : Matrix _ _ ℂ)) ↔
        ∃ c : Fin k₀ → ℂ, ∀ M m n, A M m n = ∑ J, c J * U (.inl (M, J)) (m, n) :=
  exists_elementaryABlock_iff_of_hasInvariantComplements hΘ X Y
    (hasInvariantComplements_of_continuous _ (X.continuous_contragredientKronecker hX hY))

/-- **Proposition `lem:WigEckClassA` for a compact group, as printed.** For unitary `X` the
decomposition `U` is one of `\overline{X} ⊗ Y`, and the conclusion is that of
`LGT.MPS.exists_elementaryABlock_iff_of_continuous`. Source: arXiv:1708.00362v2, `lem:WigEckClassA`
(line 1200); the representations of the source are unitary (lines 457–463). -/
theorem exists_elementaryABlock_iff_of_unitary_of_continuous (hΘ : IsIrreducibleAction Θ)
    (X : ProjectiveRepresentation (D := D₁) γ) (Y : ProjectiveRepresentation (D := D₂) γ)
    (hX : Continuous X.X) (hY : Continuous Y.X)
    (hXu : ∀ g, (X.X g : Matrix (Fin D₁) (Fin D₁) ℂ) ∈ unitaryGroup (Fin D₁) ℂ) :
    ∃ (k₀ k₁ : ℕ) (n : Fin k₁ → ℕ) (D : ∀ J, G → Matrix (Fin (n J)) (Fin (n J)) ℂ)
      (U : Matrix ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) (Fin D₁ × Fin D₂) ℂ)
      (V : Matrix (Fin D₁ × Fin D₂) ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) ℂ),
      (∀ J, IsIrreducibleAction (D J)) ∧ (∀ J, 0 < n J) ∧
      (∀ J, ¬ ∃ (P : Matrix (Fin d) (Fin (n J)) ℂ) (Q : Matrix (Fin (n J)) (Fin d) ℂ),
        P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Θ g * P = P * D J g) ∧
      U * V = 1 ∧ V * U = 1 ∧
      (∀ g, U * ((X.X g : Matrix (Fin D₁) (Fin D₁) ℂ).map (starRingEnd ℂ) ⊗ₖ
          (Y.X g : Matrix _ _ ℂ)) =
        fromBlocks (blockDiagonal fun _ ↦ Θ g) 0 0 (blockDiagonal' fun J ↦ D J g) * U) ∧
      ∀ A : Fin d → Matrix (Fin D₁) (Fin D₂) ℂ,
        (∀ g i, ∑ i', Θ g i i' • A i' =
          (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) * A i * (Y.X g : Matrix _ _ ℂ)) ↔
        ∃ c : Fin k₀ → ℂ, ∀ M m n, A M m n = ∑ J, c J * U (.inl (M, J)) (m, n) := by
  obtain ⟨k₀, k₁, n, D, U, V, hD, hn, hne, hUV, hVU, hU, hA⟩ :=
    exists_elementaryABlock_iff_of_continuous hΘ X Y hX hY
  exact ⟨k₀, k₁, n, D, U, V, hD, hn, hne, hUV, hVU,
    fun g ↦ by rw [← inv_transpose_eq_map_conj (hXu g)]; exact hU g, hA⟩

/-- **The multiplicity in Proposition `lem:WigEckClassA` for a compact group**, the case of
`LGT.MPS.exists_finrank_elementaryABlock_of_hasInvariantComplements` for continuous `X` and `Y`
(`Matrix.hasInvariantComplements_of_continuous`). Source: arXiv:1708.00362v2,
`lem:WigEckClassA` (line 1200), for `G` finite or compact Lie (line 446). -/
theorem exists_finrank_elementaryABlock_of_continuous [NeZero d] (hΘ : IsIrreducibleAction Θ)
    (X : ProjectiveRepresentation (D := D₁) γ) (Y : ProjectiveRepresentation (D := D₂) γ)
    (hX : Continuous X.X) (hY : Continuous Y.X) :
    ∃ (k₀ k₁ : ℕ) (n : Fin k₁ → ℕ) (D : ∀ J, G → Matrix (Fin (n J)) (Fin (n J)) ℂ)
      (U : Matrix ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) (Fin D₁ × Fin D₂) ℂ)
      (V : Matrix (Fin D₁ × Fin D₂) ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) ℂ),
      (∀ J, IsIrreducibleAction (D J)) ∧ (∀ J, 0 < n J) ∧
      (∀ J, ¬ ∃ (P : Matrix (Fin d) (Fin (n J)) ℂ) (Q : Matrix (Fin (n J)) (Fin d) ℂ),
        P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Θ g * P = P * D J g) ∧
      U * V = 1 ∧ V * U = 1 ∧
      (∀ g, U * ((↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ)ᵀ ⊗ₖ (Y.X g : Matrix _ _ ℂ)) =
        fromBlocks (blockDiagonal fun _ ↦ Θ g) 0 0 (blockDiagonal' fun J ↦ D J g) * U) ∧
      ∀ S : Submodule ℂ (Fin d → Matrix (Fin D₁) (Fin D₂) ℂ),
        (∀ A, A ∈ S ↔ ∀ g i, ∑ i', Θ g i i' • A i' =
          (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) * A i * (Y.X g : Matrix _ _ ℂ)) →
        Module.finrank ℂ S = k₀ :=
  exists_finrank_elementaryABlock_of_hasInvariantComplements hΘ X Y
    (hasInvariantComplements_of_continuous _ (X.continuous_contragredientKronecker hX hY))

end Compact

section Finite

/-- **Proposition `lem:WigEckClassA` for a finite group**, the case of
`LGT.MPS.exists_elementaryABlock_iff_of_continuous` for the discrete topology. Source:
arXiv:1708.00362v2, `def:ElementaryAblock` (line 1191) and `lem:WigEckClassA` (line 1200, proof
at lines 2320–2336). -/
theorem exists_elementaryABlock_iff [Finite G] (hΘ : IsIrreducibleAction Θ)
    (X : ProjectiveRepresentation (D := D₁) γ) (Y : ProjectiveRepresentation (D := D₂) γ) :
    ∃ (k₀ k₁ : ℕ) (n : Fin k₁ → ℕ) (D : ∀ J, G → Matrix (Fin (n J)) (Fin (n J)) ℂ)
      (U : Matrix ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) (Fin D₁ × Fin D₂) ℂ)
      (V : Matrix (Fin D₁ × Fin D₂) ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) ℂ),
      (∀ J, IsIrreducibleAction (D J)) ∧ (∀ J, 0 < n J) ∧
      (∀ J, ¬ ∃ (P : Matrix (Fin d) (Fin (n J)) ℂ) (Q : Matrix (Fin (n J)) (Fin d) ℂ),
        P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Θ g * P = P * D J g) ∧
      U * V = 1 ∧ V * U = 1 ∧
      (∀ g, U * ((↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ)ᵀ ⊗ₖ (Y.X g : Matrix _ _ ℂ)) =
        fromBlocks (blockDiagonal fun _ ↦ Θ g) 0 0 (blockDiagonal' fun J ↦ D J g) * U) ∧
      ∀ A : Fin d → Matrix (Fin D₁) (Fin D₂) ℂ,
        (∀ g i, ∑ i', Θ g i i' • A i' =
          (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) * A i * (Y.X g : Matrix _ _ ℂ)) ↔
        ∃ c : Fin k₀ → ℂ, ∀ M m n, A M m n = ∑ J, c J * U (.inl (M, J)) (m, n) := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  exact exists_elementaryABlock_iff_of_continuous hΘ X Y continuous_of_discreteTopology
    continuous_of_discreteTopology

/-- **Proposition `lem:WigEckClassA` for a finite group, as printed**, the case of
`LGT.MPS.exists_elementaryABlock_iff_of_unitary_of_continuous` for the discrete topology. Source:
arXiv:1708.00362v2, `lem:WigEckClassA` (line 1200); the representations of the source are
unitary (lines 457–463). -/
theorem exists_elementaryABlock_iff_of_unitary [Finite G] (hΘ : IsIrreducibleAction Θ)
    (X : ProjectiveRepresentation (D := D₁) γ) (Y : ProjectiveRepresentation (D := D₂) γ)
    (hXu : ∀ g, (X.X g : Matrix (Fin D₁) (Fin D₁) ℂ) ∈ unitaryGroup (Fin D₁) ℂ) :
    ∃ (k₀ k₁ : ℕ) (n : Fin k₁ → ℕ) (D : ∀ J, G → Matrix (Fin (n J)) (Fin (n J)) ℂ)
      (U : Matrix ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) (Fin D₁ × Fin D₂) ℂ)
      (V : Matrix (Fin D₁ × Fin D₂) ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) ℂ),
      (∀ J, IsIrreducibleAction (D J)) ∧ (∀ J, 0 < n J) ∧
      (∀ J, ¬ ∃ (P : Matrix (Fin d) (Fin (n J)) ℂ) (Q : Matrix (Fin (n J)) (Fin d) ℂ),
        P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Θ g * P = P * D J g) ∧
      U * V = 1 ∧ V * U = 1 ∧
      (∀ g, U * ((X.X g : Matrix (Fin D₁) (Fin D₁) ℂ).map (starRingEnd ℂ) ⊗ₖ
          (Y.X g : Matrix _ _ ℂ)) =
        fromBlocks (blockDiagonal fun _ ↦ Θ g) 0 0 (blockDiagonal' fun J ↦ D J g) * U) ∧
      ∀ A : Fin d → Matrix (Fin D₁) (Fin D₂) ℂ,
        (∀ g i, ∑ i', Θ g i i' • A i' =
          (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) * A i * (Y.X g : Matrix _ _ ℂ)) ↔
        ∃ c : Fin k₀ → ℂ, ∀ M m n, A M m n = ∑ J, c J * U (.inl (M, J)) (m, n) := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  exact exists_elementaryABlock_iff_of_unitary_of_continuous hΘ X Y continuous_of_discreteTopology
    continuous_of_discreteTopology hXu

/-- **The multiplicity in Proposition `lem:WigEckClassA` for a finite group**, the case of
`LGT.MPS.exists_finrank_elementaryABlock_of_continuous` for the discrete topology. Source:
arXiv:1708.00362v2, `lem:WigEckClassA` (line 1200). -/
theorem exists_finrank_elementaryABlock [Finite G] [NeZero d] (hΘ : IsIrreducibleAction Θ)
    (X : ProjectiveRepresentation (D := D₁) γ) (Y : ProjectiveRepresentation (D := D₂) γ) :
    ∃ (k₀ k₁ : ℕ) (n : Fin k₁ → ℕ) (D : ∀ J, G → Matrix (Fin (n J)) (Fin (n J)) ℂ)
      (U : Matrix ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) (Fin D₁ × Fin D₂) ℂ)
      (V : Matrix (Fin D₁ × Fin D₂) ((Fin d × Fin k₀) ⊕ (Σ J, Fin (n J))) ℂ),
      (∀ J, IsIrreducibleAction (D J)) ∧ (∀ J, 0 < n J) ∧
      (∀ J, ¬ ∃ (P : Matrix (Fin d) (Fin (n J)) ℂ) (Q : Matrix (Fin (n J)) (Fin d) ℂ),
        P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Θ g * P = P * D J g) ∧
      U * V = 1 ∧ V * U = 1 ∧
      (∀ g, U * ((↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ)ᵀ ⊗ₖ (Y.X g : Matrix _ _ ℂ)) =
        fromBlocks (blockDiagonal fun _ ↦ Θ g) 0 0 (blockDiagonal' fun J ↦ D J g) * U) ∧
      ∀ S : Submodule ℂ (Fin d → Matrix (Fin D₁) (Fin D₂) ℂ),
        (∀ A, A ∈ S ↔ ∀ g i, ∑ i', Θ g i i' • A i' =
          (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) * A i * (Y.X g : Matrix _ _ ℂ)) →
        Module.finrank ℂ S = k₀ := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  exact exists_finrank_elementaryABlock_of_continuous hΘ X Y continuous_of_discreteTopology
    continuous_of_discreteTopology

end Finite

end MPS

end LGT
