/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Basis
import LGTLean.States.MatterTensorBlocks
import LGTLean.States.TensorProductIrreducibles

/-!
# Complete reducibility and the elementary blocks of the matter tensor

Proposition `lem:WigEckClassA` describes an elementary block of the matter tensor through a
decomposition of `\overline{X} ⊗ Y` into irreducible representations, whose coefficients are
the Clebsch–Gordan coefficients. `LGT.MPS.elementaryABlock_iff_exists_eq_sum` takes such a
decomposition (`Matrix.IsotypicDecomposition`) as a hypothesis. It exists by complete
reducibility (`Matrix.exists_isotypicDecomposition`): for a family `ρ` of matrices whose
invariant subspaces have invariant complements (`Matrix.HasInvariantComplements`) and any family
`Θ` of `d × d` matrices, there is an invertible `U` with
`U ρ(g) U⁻¹ = (⊕_{J < k₀} Θ(g)) ⊕ (⊕_{J < k₁} D^J(g))`, every `D^J` irreducible, of positive
dimension and not equivalent to `Θ`. The blocks equivalent to `Θ` are conjugated to `Θ` itself,
which is the convention `rem:uniqueCoice` (line 583) of one representative in each class.
Invariant complements exist for a unitary family (`Matrix.hasInvariantComplements_of_unitary`)
and for a continuous representation of a compact group, such as a finite group with the discrete
topology (`Matrix.hasInvariantComplements_of_continuous`).

With it, Proposition `lem:WigEckClassA` holds with no decomposition among the hypotheses
(`LGT.MPS.exists_elementaryABlock_iff_of_hasInvariantComplements`): `X^∨ ⊗ Y` is a linear
representation when `X` and `Y` are projective representations with the same multiplier
(`ProjectiveRepresentation.contragredientKronecker`), unitary when they are and continuous when
they are.

The representations of the source are unitary (lines 457–463), and
`LGT.MPS.exists_elementaryABlock_iff_of_unitary_of_unitary` has its hypotheses, for any group.
**Scope restriction (continuous representations):**
`LGT.MPS.exists_elementaryABlock_iff_of_continuous` takes `X` and `Y` continuous for a compact
group, in place of unitary; the source allows finite or compact Lie groups (line 446) and
requires the multipliers of a compact Lie group to be continuous (line 456). The multiplier of
`Y` is that of `X`, the **Local fix** of `LGTLean.States.MatterTensorBlocks` for the misprint at
line 1203. See `docs/paper-gaps/kmzc17_gauge_tensor_blocks.tex`.

The sections on complete reducibility and on `ProjectiveRepresentation.contragredientKronecker`
mention no gauge theory; they belong in QICLean next to `Matrix.IsIrreducibleAction` and
`ProjectiveRepresentation`, and move there with `LGTLean.States.InvariantDecomposition` and the
Schur section of `LGTLean.States.GaugeTensorBlocks`.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, line 446, `thm:GenWigEck` (line 560),
`rem:uniqueCoice` (line 583), `eq:AGroupTrans` (line 1146), Definition `def:ElementaryAblock`
(line 1191) and Proposition `lem:WigEckClassA` (line 1200, proof at lines 2320–2336).

## Main results

* `Matrix.exists_isotypicDecomposition` — complete reducibility in the block form of the
  Wigner–Eckart theorem, from invariant complements.
* `ProjectiveRepresentation.contragredientKronecker` — the linear representation `X^∨ ⊗ Y`.
* `LGT.MPS.exists_elementaryABlock_iff_of_hasInvariantComplements` — Proposition
  `lem:WigEckClassA` from complete reducibility of `X^∨ ⊗ Y`, with the dimension of the space of
  elementary blocks; `LGT.MPS.exists_elementaryABlock_iff_of_unitary_of_unitary` — for unitary
  `X` and `Y`; `LGT.MPS.exists_elementaryABlock_iff_of_continuous` — for a compact group.
-/

open Matrix Module
open scoped Kronecker

/-! ### Complete reducibility -/

namespace Matrix

/-- A basis on which a family acts by `D` can be recombined to one on which it acts by an
equivalent family `Θ`. -/
private theorem exists_basis_of_isEquivalentAction {κ m n V : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [AddCommGroup V] [Module ℂ V] {T : κ → Module.End ℂ V} {u : m → V}
    {D : κ → Matrix m m ℂ} {Θ : κ → Matrix n n ℂ} (hu : LinearIndependent ℂ u)
    (hT : ∀ x μ, T x (u μ) = ∑ ν, D x ν μ • u ν) (h : IsEquivalentAction Θ D) :
    ∃ v : n → V, LinearIndependent ℂ v ∧
      Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range u) ∧
      ∀ x M, T x (v M) = ∑ N, Θ x N M • v N := by
  obtain ⟨P, Q, hPQ, hQP, hΘ⟩ := h
  let f : (n → ℂ) →ₗ[ℂ] V := Fintype.linearCombination ℂ u ∘ₗ Q.mulVecLin
  have hQ : Function.Injective Q.mulVecLin := Function.LeftInverse.injective (g := P.mulVecLin)
    fun s ↦ by simp [hPQ]
  have hQ' : Function.Surjective Q.mulVecLin := fun s ↦ ⟨P *ᵥ s, by simp [hQP]⟩
  have hf : LinearMap.ker f = ⊥ :=
    LinearMap.ker_eq_bot.2 (hu.fintypeLinearCombination_injective.comp hQ)
  refine ⟨f ∘ Pi.basisFun ℂ n, (Pi.basisFun ℂ n).linearIndependent.map' f hf, ?_, fun x M ↦ ?_⟩
  · rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hQ'),
      Fintype.range_linearCombination]
  · have hDQ : D x * Q = Q * Θ x := by
      calc D x * Q = Q * (Θ x * P) * Q := by rw [hΘ, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
        _ = Q * Θ x := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hPQ, Matrix.mul_one]
    have hTf : ∀ s, T x (f s) = f (Θ x *ᵥ s) := fun s ↦ by
      simp only [f, LinearMap.comp_apply, mulVecLin_apply, apply_linearCombination (hT x),
        mulVec_mulVec, hDQ]
    rw [Function.comp_apply, hTf, ← (Pi.basisFun ℂ n).sum_repr (Θ x *ᵥ Pi.basisFun ℂ n M), map_sum]
    simp

variable {G ι : Type*} [Fintype ι] {d : ℕ}

/-- An irreducible family of positive dimension not equivalent to `Θ`. -/
private structure OtherBlock (Θ : G → Matrix (Fin d) (Fin d) ℂ) where
  n : ℕ
  D : G → Matrix (Fin n) (Fin n) ℂ
  irreducible : IsIrreducibleAction D
  pos : 0 < n
  not_equivalent : ¬ IsEquivalentAction Θ D

/-- The matrices of a block: `Θ` itself or one of the others. -/
private def blockFamily (Θ : G → Matrix (Fin d) (Fin d) ℂ) : ∀ β : Option (OtherBlock Θ),
    G → Matrix (Fin (β.elim d OtherBlock.n)) (Fin (β.elim d OtherBlock.n)) ℂ
  | none => Θ
  | some B => B.D

/-- Sorting a finite sequence of blocks: first the copies of `Θ`, then the others. -/
private theorem exists_equiv_comp_eq_sum_elim {B : Type*} {K : ℕ} (β : Fin K → Option B) :
    ∃ (k₀ k₁ : ℕ) (e : Fin k₀ ⊕ Fin k₁ ≃ Fin K) (β₁ : Fin k₁ → B),
      β ∘ e = Sum.elim (fun _ ↦ none) (some ∘ β₁) := by
  classical
  let e₀ := (Fintype.equivFin {k // β k = none}).symm
  let e₁ := (Fintype.equivFin {k // ¬ β k = none}).symm
  exact ⟨_, _, (e₀.sumCongr e₁).trans (Equiv.sumCompl _),
    fun i ↦ (β (e₁ i)).get (Option.isSome_iff_ne_none.2 (e₁ i).property),
    funext fun | .inl i => (e₀ i).property | .inr i => (Option.some_get _).symm⟩

/-- **Complete reducibility, matrix form.** Let `ρ` be a family of matrices, such as a
representation of a group, whose invariant subspaces have invariant complements, and `Θ` a family
of `d × d` matrices. There is an invertible `U` bringing `ρ` to the block form
`U ρ(g) U⁻¹ = (⊕_{J < k₀} Θ(g)) ⊕ (⊕_{J < k₁} D^J(g))`, with every `D^J` irreducible, of positive
dimension and not equivalent to `Θ`. Source: arXiv:1708.00362v2, `thm:GenWigEck` (line 560) and
`rem:uniqueCoice` (line 583); the representations of the source are unitary and finite
dimensional (line 463), and `Matrix.hasInvariantComplements_of_unitary` gives the hypothesis. -/
theorem exists_isotypicDecomposition [DecidableEq ι] (Θ : G → Matrix (Fin d) (Fin d) ℂ)
    {ρ : G → Matrix ι ι ℂ} (hρ : HasInvariantComplements ρ) :
    ∃ (k₀ k₁ : ℕ) (E : IsotypicDecomposition Θ ρ (Fin k₀) (Fin k₁)), ∀ J, 0 < E.n J := by
  classical
  obtain ⟨K, β, h⟩ := exists_basis_of_hasComplementsIn (W := ⊤) (D := blockFamily Θ)
    (fun _ _ _ ↦ Submodule.mem_top) (hρ.hasComplementsIn fun _ _ _ ↦ Submodule.mem_top)
    fun S _ hS hS0 hmin ↦ by
      obtain ⟨r, u, D, hli, hspan, hD, hu⟩ :=
        exists_irreducible_basis_of_minimal (fun g ↦ (ρ g).mulVecLin) S hS hmin
      by_cases hΘ : IsEquivalentAction Θ D
      · obtain ⟨v, hv, hvspan, hvT⟩ := exists_basis_of_isEquivalentAction hli hu hΘ
        exact ⟨none, v, hv, hvspan.trans hspan, hvT⟩
      · have hr : 0 < r := Nat.pos_of_ne_zero <| by
          rintro rfl
          exact hS0 (by rw [← hspan, Set.range_eq_empty, Submodule.span_empty])
        exact ⟨some ⟨r, D, hD, hr, hΘ⟩, u, hli, hspan, hu⟩
  obtain ⟨k₀, k₁, e, β₁, he⟩ := exists_equiv_comp_eq_sum_elim β
  have h' := h.comp_equiv e
  rw [he] at h'
  obtain ⟨b, hli, hspan, hb⟩ := h'
  let f : (Fin d × Fin k₀) ⊕ (Σ J, Fin (β₁ J).n) ≃ Σ k : Fin k₀ ⊕ Fin k₁,
      Fin ((Sum.elim (fun _ ↦ none) (some ∘ β₁) k : Option (OtherBlock Θ)).elim d OtherBlock.n) :=
    { toFun := fun | .inl (M, J) => ⟨.inl J, M⟩ | .inr ⟨J, μ⟩ => ⟨.inr J, μ⟩
      invFun := fun | ⟨.inl J, M⟩ => .inl (M, J) | ⟨.inr J, μ⟩ => .inr ⟨J, μ⟩
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro ⟨_ | _, _⟩ <;> rfl }
  let bB := Basis.mk (hli.comp f f.injective) (by rw [f.surjective.range_comp, hspan])
  have hV : ∀ g, ρ g * (Pi.basisFun ℂ ι).toMatrix bB = (Pi.basisFun ℂ ι).toMatrix bB *
      fromBlocks (blockDiagonal fun _ ↦ Θ g) 0 0 (blockDiagonal' fun J ↦ (β₁ J).D g) := fun g ↦ by
    ext x (⟨M, J⟩ | ⟨J, μ⟩)
    · have h : ρ g *ᵥ b ⟨.inl J, M⟩ = ∑ N, Θ g N M • b ⟨.inl J, N⟩ := hb g (.inl J) M
      have := congrFun h x
      simp [bB, f, Matrix.mul_apply, Basis.toMatrix_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, blockDiagonal_apply, mulVec, dotProduct, Finset.sum_apply] at this ⊢
      simp only [this, mul_comm]
    · have h : ρ g *ᵥ b ⟨.inr J, μ⟩ = ∑ ν, (β₁ J).D g ν μ • b ⟨.inr J, ν⟩ := hb g (.inr J) μ
      have := congrFun h x
      simp [bB, f, Matrix.mul_apply, Basis.toMatrix_apply, Fintype.sum_sum_type, Fintype.sum_sigma,
        blockDiagonal'_apply, mulVec, dotProduct, Finset.sum_apply] at this ⊢
      simp only [this, mul_comm]
  have hUV := bB.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ ι)
  have hVU := (Pi.basisFun ℂ ι).toMatrix_mul_toMatrix_flip bB
  exact ⟨k₀, k₁, {
    n := fun J ↦ (β₁ J).n
    D := fun J ↦ (β₁ J).D
    U := bB.toMatrix (Pi.basisFun ℂ ι)
    V := (Pi.basisFun ℂ ι).toMatrix bB
    irreducible := fun J ↦ (β₁ J).irreducible
    not_equivalent := fun J ↦ (β₁ J).not_equivalent
    U_mul_V := hUV
    V_mul_U := hVU
    mul_eq := fun g ↦ by
      rw [← Matrix.mul_one (_ * ρ g), ← hVU, Matrix.mul_assoc, ← Matrix.mul_assoc (ρ g), hV,
        Matrix.mul_assoc, ← Matrix.mul_assoc, hUV, Matrix.one_mul] }, fun J ↦ (β₁ J).pos⟩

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

/-! ### Proposition `lem:WigEckClassA` without a decomposition among the hypotheses -/

namespace LGT

namespace MPS

variable {G : Type} [Group G] {γ : ScalarCocycle G} {d D₁ D₂ : ℕ}
  {Θ : G → Matrix (Fin d) (Fin d) ℂ}

/-- **Proposition `lem:WigEckClassA` from complete reducibility.** Let `𝓒 = D^{J₀}` be
irreducible and `X`, `Y` projective representations with the same multiplier `γ` such that every
subspace invariant under `X^∨ ⊗ Y`, `X^∨(g) = (X(g)⁻¹)ᵀ`, has an invariant complement. There is a
decomposition `U` of `X^∨ ⊗ Y` into `k₀` copies of `D^{J₀}` and irreducible blocks `D^J` of
positive dimension not equivalent to `D^{J₀}`, and `A` satisfies
`Σ_{i'} 𝓒(g)_{ii'} A^{i'} = X(g)⁻¹ A^i Y(g)` (`eq:AGroupTrans`) if and only if
`A^M_{mn} = Σ_{J < k₀} α_J U_{(M,J),(m,n)}` for some constants `α_J`. When `𝓒` has positive
dimension the `α_J` are unique, and the solutions `A` form a space whose dimension is the
multiplicity `k₀` of `D^{J₀}` in `X^∨ ⊗ Y`. Source: arXiv:1708.00362v2, `def:ElementaryAblock`
(line 1191) and `lem:WigEckClassA` (line 1200, proof at lines 2320–2336), with `thm:GenWigEck`
(line 560). -/
theorem exists_elementaryABlock_iff_of_hasInvariantComplements (hΘ : IsIrreducibleAction Θ)
    (X : ProjectiveRepresentation (D := D₁) γ) (Y : ProjectiveRepresentation (D := D₂) γ)
    (h : HasInvariantComplements fun g ↦ X.contragredientKronecker Y g) :
    ∃ (k₀ k₁ : ℕ) (E : IsotypicDecomposition Θ (fun g ↦ (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ)ᵀ
        ⊗ₖ (Y.X g : Matrix (Fin D₂) (Fin D₂) ℂ)) (Fin k₀) (Fin k₁)), (∀ J, 0 < E.n J) ∧
      (∀ A : Fin d → Matrix (Fin D₁) (Fin D₂) ℂ,
        (∀ g i, ∑ i', Θ g i i' • A i' =
          (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) * A i * (Y.X g : Matrix _ _ ℂ)) ↔
        ∃ c : Fin k₀ → ℂ, ∀ M m n, A M m n = ∑ J, c J * E.U (.inl (M, J)) (m, n)) ∧
      (d ≠ 0 → ∀ S : Submodule ℂ (Fin d → Matrix (Fin D₁) (Fin D₂) ℂ),
        (∀ A, A ∈ S ↔ ∀ g i, ∑ i', Θ g i i' • A i' =
          (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) * A i * (Y.X g : Matrix _ _ ℂ)) →
        finrank ℂ S = k₀) := by
  obtain ⟨k₀, k₁, E, hE⟩ := exists_isotypicDecomposition Θ h
  refine ⟨k₀, k₁, E, hE, fun _ ↦ elementaryABlock_iff_exists_eq_sum hΘ E, fun hd S hS ↦ ?_⟩
  have : NeZero d := ⟨hd⟩
  rw [finrank_elementaryABlock hΘ E hS, Fintype.card_fin]

/-- **Proposition `lem:WigEckClassA` for unitary representations, as printed**, for any group
and with no topology. For unitary `X` and `Y` the representation `X^∨ ⊗ Y` is
`\overline{X} ⊗ Y` and unitary, so its invariant subspaces have invariant orthogonal complements;
the conclusion is that of `LGT.MPS.exists_elementaryABlock_iff_of_hasInvariantComplements`.
Source: arXiv:1708.00362v2, `lem:WigEckClassA` (line 1200); the representations of the source are
unitary and finite dimensional (lines 457–463). -/
theorem exists_elementaryABlock_iff_of_unitary_of_unitary (hΘ : IsIrreducibleAction Θ)
    (X : ProjectiveRepresentation (D := D₁) γ) (Y : ProjectiveRepresentation (D := D₂) γ)
    (hXu : ∀ g, (X.X g : Matrix (Fin D₁) (Fin D₁) ℂ) ∈ unitaryGroup (Fin D₁) ℂ)
    (hYu : ∀ g, (Y.X g : Matrix (Fin D₂) (Fin D₂) ℂ) ∈ unitaryGroup (Fin D₂) ℂ) :
    ∃ (k₀ k₁ : ℕ) (E : IsotypicDecomposition Θ (fun g ↦
        (X.X g : Matrix (Fin D₁) (Fin D₁) ℂ).map (starRingEnd ℂ)
        ⊗ₖ (Y.X g : Matrix (Fin D₂) (Fin D₂) ℂ)) (Fin k₀) (Fin k₁)), (∀ J, 0 < E.n J) ∧
      (∀ A : Fin d → Matrix (Fin D₁) (Fin D₂) ℂ,
        (∀ g i, ∑ i', Θ g i i' • A i' =
          (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) * A i * (Y.X g : Matrix _ _ ℂ)) ↔
        ∃ c : Fin k₀ → ℂ, ∀ M m n, A M m n = ∑ J, c J * E.U (.inl (M, J)) (m, n)) ∧
      (d ≠ 0 → ∀ S : Submodule ℂ (Fin d → Matrix (Fin D₁) (Fin D₂) ℂ),
        (∀ A, A ∈ S ↔ ∀ g i, ∑ i', Θ g i i' • A i' =
          (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) * A i * (Y.X g : Matrix _ _ ℂ)) →
        finrank ℂ S = k₀) := by
  have hX : (fun g ↦ (X.X g : Matrix (Fin D₁) (Fin D₁) ℂ).map (starRingEnd ℂ) ⊗ₖ
      (Y.X g : Matrix (Fin D₂) (Fin D₂) ℂ)) = fun g ↦
        (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ)ᵀ ⊗ₖ (Y.X g : Matrix (Fin D₂) (Fin D₂) ℂ) :=
    funext fun g ↦ by rw [inv_transpose_eq_map_conj (hXu g)]
  rw [hX]
  exact exists_elementaryABlock_iff_of_hasInvariantComplements hΘ X Y
    (hasInvariantComplements_of_unitary
      (ProjectiveRepresentation.contragredientKronecker_mem_unitaryGroup hXu hYu))

/-- **Proposition `lem:WigEckClassA` for a compact group**, with `X` and `Y` continuous:
the representation `X^∨ ⊗ Y` is continuous, so its invariant subspaces have invariant
complements (`Matrix.hasInvariantComplements_of_continuous`), and the conclusion is that of
`LGT.MPS.exists_elementaryABlock_iff_of_hasInvariantComplements`. A finite group is the case of
the discrete topology. Source: arXiv:1708.00362v2, `def:ElementaryAblock` (line 1191) and
`lem:WigEckClassA` (line 1200), for `G` finite or compact Lie (line 446). -/
theorem exists_elementaryABlock_iff_of_continuous [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (hΘ : IsIrreducibleAction Θ)
    (X : ProjectiveRepresentation (D := D₁) γ) (Y : ProjectiveRepresentation (D := D₂) γ)
    (hX : Continuous X.X) (hY : Continuous Y.X) :
    ∃ (k₀ k₁ : ℕ) (E : IsotypicDecomposition Θ (fun g ↦ (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ)ᵀ
        ⊗ₖ (Y.X g : Matrix (Fin D₂) (Fin D₂) ℂ)) (Fin k₀) (Fin k₁)), (∀ J, 0 < E.n J) ∧
      (∀ A : Fin d → Matrix (Fin D₁) (Fin D₂) ℂ,
        (∀ g i, ∑ i', Θ g i i' • A i' =
          (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) * A i * (Y.X g : Matrix _ _ ℂ)) ↔
        ∃ c : Fin k₀ → ℂ, ∀ M m n, A M m n = ∑ J, c J * E.U (.inl (M, J)) (m, n)) ∧
      (d ≠ 0 → ∀ S : Submodule ℂ (Fin d → Matrix (Fin D₁) (Fin D₂) ℂ),
        (∀ A, A ∈ S ↔ ∀ g i, ∑ i', Θ g i i' • A i' =
          (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) * A i * (Y.X g : Matrix _ _ ℂ)) →
        finrank ℂ S = k₀) :=
  exists_elementaryABlock_iff_of_hasInvariantComplements hΘ X Y
    (hasInvariantComplements_of_continuous _ (X.continuous_contragredientKronecker hX hY))

end MPS

end LGT
