/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Kronecker
import QICLean.Algebra.MatrixAlgebra.MatrixFamilyAction

/-!
# Elementary blocks of the gauge-field tensor

Let the physical space of a gauge field be `ℋ_l ⊗ ℋ_r`, with basis `|m⟩ ⊗ |n⟩`, on which the
two gauge transformations act by `𝓡(g) = 1 ⊗ D^r(g)` and `𝓛(g) = D^l(g) ⊗ 1`. A tensor `B` with
components `B^{(m,n)}` (matrices `D₁ × D₂`) is an *elementary block* when

* `Σ_j 𝓡(g)_{ij} B^j = B^i X(g)` and `Σ_j 𝓛(g)_{ij} B^j = Y(g)⁻¹ B^i`

(`eq:BRightGroupTransPre`) with `D^l`, `D^r`, `X` and `Y` irreducible. Each row `α` of the
components, `(n, β) ↦ B^{(m,n)}_{αβ}`, intertwines `X` with `D^r`, and each column `β`,
`(m, α) ↦ B^{(m,n)}_{αβ}`, intertwines the contragredient `Y^∨(g) = (Y(g)⁻¹)ᵀ` with `D^l`.
Schur's lemma then gives Proposition `prop:ElemBBlock`: `B = 0` unless `X ≅ D^r` and
`Y^∨ ≅ D^l`, and when `X = D^r` and `Y^∨ = D^l` the tensor is `B^{(m,n)} = c |m⟩⟨n|`.

The source writes the second condition as `\overline{Y(g)} = D^l(g)`; for a unitary `Y(g)`, as
throughout the source (lines 459–463), `\overline{Y(g)} = (Y(g)⁻¹)ᵀ`
(`LGT.MPS.exists_eq_smul_single_of_elementaryBlock_of_unitary`). The source's proof applies Schur's
lemma once, to the irreducible representation `D^l ⊗ D^r` of `G × G` (lines 1958–2001); here it
is applied to each factor separately, which needs neither the irreducibility of tensor products
nor the multipliers. The group structure of `G` is not used either: the statements hold for
families of matrices indexed by any type.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, `eq:BRightGroupTransPre`
(line 876), `rem:BdoubleIndex` (lines 938–957), Definition `def:ElementaryBblock` (line 997),
Proposition `prop:ElemBBlock` (line 1003, proof at lines 1958–2001), Schur's lemma `thm:Schur`
(line 539).

**Local fix (equality of representations):** the source fixes one representative in each
equivalence class of irreducible projective representations (`rem:uniqueCoice`, line 583), so
that inequivalent means unequal. Here the vanishing alternative is stated with equivalence (an
invertible intertwiner) and the nonvanishing alternative with equality, which together are the
source's statement under its convention. The equivalence is linear, `D^r(g) P = P X(g)` with no
phase: under the source's equivalence "in the sense of projective representations" (line 465),
which allows `D^r(g) P = μ(g) P X(g)`, the classes would not determine the block: for `D^r = 1`
and `X = χ` a nontrivial character the two are projectively equivalent, yet `B = 0`.
See `docs/paper-gaps/kmzc17_gauge_tensor_blocks.tex`.

The first section (Schur's lemma for irreducible families of matrices indexed by any type, and
the irreducibility of the transpose and of the inverse) mentions no gauge theory; it belongs in
QICLean next to `Matrix.IsIrreducibleAction` and moves there with the next QICLean pin. TNLean's
`MPSTensor.eq_zero_or_exists_inverse_of_intertwines` and
`MPSTensor.exists_eq_smul_one_of_intertwines` are the cases of families indexed by `Fin d`.

## Main results

* `Matrix.IsIrreducibleAction.eq_zero_or_exists_inverse`,
  `Matrix.IsIrreducibleAction.exists_eq_smul_one` — Schur's lemma.
* `Matrix.IsIrreducibleAction.transpose`, `Matrix.IsIrreducibleAction.inv` — the contragredient
  of an irreducible family is irreducible.
* `LGT.MPS.eq_zero_or_equiv_of_elementaryBlock` — Proposition `prop:ElemBBlock`, the vanishing
  alternative.
* `LGT.MPS.exists_eq_smul_single_of_elementaryBlock` — Proposition `prop:ElemBBlock`, the
  nonvanishing alternative, and its form `…_of_unitary` with `\overline{Y} = D^l`.
* `LGT.MPS.trace_mul_mem_span`, `LGT.MPS.mulVec_mem_physicalSubspace_of_right`,
  `LGT.MPS.mulVec_mem_physicalSubspace_of_left`, `LGT.MPS.mulVec_comm_of_mem_physicalSubspace` —
  the steps of the proof of Proposition `prop:HBsturct` (lines 1896–1950) that are proved there:
  only the span `ℋ` (`physicalSubspace`) of the vectors `φ_{ab} = Σ_i ⟨a|B^i|b⟩ |i⟩` occurs at a
  gauge-field site, `𝓡` and `𝓛` preserve `ℋ`, and they commute on `ℋ`. The decomposition
  `ℋ = ⊕_k ℋ_{l_k} ⊗ ℋ_{r_k}` itself is in `LGTLean.States.GaugeFieldSpace`; on the complement of
  `ℋ` the two actions need not commute.
-/

open Matrix
open scoped Kronecker

/-! ### Schur's lemma for irreducible families of matrices -/

/-- **Equivalence of two families of matrices**, `A(i) P = P C(i)` for an invertible `P`, possibly
between two index types of the same size: linear equivalence of representations, for families
indexed by any type. TNLean's `MPSTensor.IsGaugeRelated` is the case of the index types `Fin D`. -/
def Matrix.IsEquivalentAction {ι m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : ι → Matrix m m ℂ) (C : ι → Matrix n n ℂ) : Prop :=
  ∃ (P : Matrix m n ℂ) (Q : Matrix n m ℂ), P * Q = 1 ∧ Q * P = 1 ∧ ∀ i, A i * P = P * C i

namespace Matrix.IsIrreducibleAction

variable {ι : Type*} {D D' : ℕ}

/-- **The transpose of an irreducible family is irreducible.** The vectors orthogonal, for the
bilinear pairing `u ⬝ᵥ v`, to a subspace invariant under the transposed matrices form a subspace
invariant under the matrices, and a proper subspace has a nonzero orthogonal vector. -/
theorem transpose {A : ι → Matrix (Fin D) (Fin D) ℂ} (hA : IsIrreducibleAction A) :
    IsIrreducibleAction fun i ↦ (A i)ᵀ := by
  classical
  intro W hW
  let W' : Submodule ℂ (Fin D → ℂ) :=
    { carrier := {v | ∀ u ∈ W, u ⬝ᵥ v = 0}
      add_mem' := fun ha hb u hu ↦ by rw [dotProduct_add, ha u hu, hb u hu, add_zero]
      zero_mem' := fun u _ ↦ dotProduct_zero u
      smul_mem' := fun a v hv u hu ↦ by rw [dotProduct_smul, hv u hu, smul_zero] }
  have hmem : ∀ v, v ∈ W' ↔ ∀ u ∈ W, u ⬝ᵥ v = 0 := fun v ↦ Iff.rfl
  have hinv : IsInvariantSubmodule A W' := fun i v hv ↦ (hmem _).2 fun u hu ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose]
    exact (hmem v).1 hv _ (hW i u hu)
  rcases hA W' hinv with h | h
  · refine Or.inr (eq_top_iff.2 fun x _ ↦ ?_)
    by_contra hx
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (p := W)
      (lt_top_iff_ne_top.2 fun hW' ↦ hx (by rw [hW']; exact Submodule.mem_top)) inferInstance
    let a : Fin D → ℂ := fun j ↦ f (Pi.single j 1)
    have hf' : ∀ y, f y = y ⬝ᵥ a := fun y ↦ by
      conv_lhs => rw [pi_eq_sum_univ' y]
      simp [map_sum, dotProduct, a]
    have ha : a ∈ W' := (hmem a).2 fun u hu ↦ by
      rw [← hf']
      exact (Submodule.mem_bot ℂ).1 (hmap ▸ Submodule.mem_map_of_mem hu)
    rw [h, Submodule.mem_bot] at ha
    exact hf (LinearMap.ext fun y ↦ by rw [hf' y, ha, dotProduct_zero, LinearMap.zero_apply])
  · refine Or.inl ((Submodule.eq_bot_iff W).2 fun u hu ↦ funext fun j ↦ ?_)
    have := (hmem (Pi.single j 1)).1 (h ▸ Submodule.mem_top) u hu
    simpa using this

/-- **The inverses of an irreducible family of invertible matrices are irreducible.** An
invertible matrix that maps a subspace into itself maps it onto itself, so its inverse maps the
subspace into itself as well. -/
theorem inv {A : ι → GL (Fin D) ℂ}
    (hA : IsIrreducibleAction fun i ↦ (A i : Matrix (Fin D) (Fin D) ℂ)) :
    IsIrreducibleAction fun i ↦ (↑(A i)⁻¹ : Matrix (Fin D) (Fin D) ℂ) := by
  intro W hW
  refine hA W fun i v hv ↦ ?_
  let f : W →ₗ[ℂ] W :=
    (toLin' (↑(A i)⁻¹ : Matrix (Fin D) (Fin D) ℂ)).restrict fun x hx ↦ hW i x hx
  have hf : Function.Injective f := fun x y hxy ↦ by
    have h := congrArg (fun z : W ↦ (A i : Matrix (Fin D) (Fin D) ℂ) *ᵥ (z : Fin D → ℂ)) hxy
    change (A i : Matrix (Fin D) (Fin D) ℂ) *ᵥ (↑(A i)⁻¹ *ᵥ (x : Fin D → ℂ)) =
      (A i : Matrix (Fin D) (Fin D) ℂ) *ᵥ (↑(A i)⁻¹ *ᵥ (y : Fin D → ℂ)) at h
    simp only [mulVec_mulVec, Units.mul_inv, one_mulVec] at h
    exact Subtype.ext h
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.mp hf ⟨v, hv⟩
  have hu' : (↑(A i)⁻¹ : Matrix (Fin D) (Fin D) ℂ) *ᵥ (u : Fin D → ℂ) = v :=
    congrArg Subtype.val hu
  rw [← hu', mulVec_mulVec, Units.mul_inv, one_mulVec]
  exact u.property

/-- **The contragredient of an irreducible family is irreducible:** the family
`i ↦ (A(i)⁻¹)ᵀ`. -/
theorem contragredient {A : ι → GL (Fin D) ℂ}
    (hA : IsIrreducibleAction fun i ↦ (A i : Matrix (Fin D) (Fin D) ℂ)) :
    IsIrreducibleAction fun i ↦ (↑(A i)⁻¹ : Matrix (Fin D) (Fin D) ℂ)ᵀ :=
  hA.inv.transpose

/-- **Schur's lemma, first assertion.** A matrix `T` with `C(i) T = T A(i)` for all `i`, where
the families `A` and `C` are irreducible, is zero or invertible: its kernel is invariant under
`A` and its range under `C`. Source: arXiv:1708.00362v2, `thm:Schur` (line 539), for a family
of matrices indexed by any type. -/
theorem eq_zero_or_exists_inverse {A : ι → Matrix (Fin D) (Fin D) ℂ}
    {C : ι → Matrix (Fin D') (Fin D') ℂ} (hA : IsIrreducibleAction A)
    (hC : IsIrreducibleAction C) {T : Matrix (Fin D') (Fin D) ℂ}
    (hT : ∀ i, C i * T = T * A i) :
    T = 0 ∨ ∃ S : Matrix (Fin D) (Fin D') ℂ, T * S = 1 ∧ S * T = 1 := by
  by_cases hT0 : T = 0
  · exact Or.inl hT0
  right
  have hker : IsInvariantSubmodule A (LinearMap.ker (toLin' T)) := by
    intro i v hv
    rw [LinearMap.mem_ker, toLin'_apply', mulVecLin_apply] at hv ⊢
    rw [mulVec_mulVec, ← hT i, ← mulVec_mulVec, hv, mulVec_zero]
  have hran : IsInvariantSubmodule C (LinearMap.range (toLin' T)) := by
    rintro i _ ⟨v, rfl⟩
    refine ⟨A i *ᵥ v, ?_⟩
    simp only [toLin'_apply', mulVecLin_apply, mulVec_mulVec, hT i]
  have hinj : LinearMap.ker (toLin' T) = ⊥ := (hA _ hker).resolve_right fun h ↦
    hT0 (toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 h))
  have hsurj : LinearMap.range (toLin' T) = ⊤ := (hC _ hran).resolve_left fun h ↦
    hT0 (toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 h))
  let e := LinearEquiv.ofBijective (toLin' T)
    ⟨LinearMap.ker_eq_bot.1 hinj, LinearMap.range_eq_top.1 hsurj⟩
  refine ⟨LinearMap.toMatrix' (e.symm : (Fin D' → ℂ) →ₗ[ℂ] (Fin D → ℂ)), ?_, ?_⟩
  · apply mulVecLin_injective
    rw [mulVecLin_mul, LinearMap.mulVecLin_toMatrix', mulVecLin_one]
    exact LinearMap.ext fun v ↦ e.apply_symm_apply v
  · apply mulVecLin_injective
    rw [mulVecLin_mul, LinearMap.mulVecLin_toMatrix', mulVecLin_one]
    exact LinearMap.ext fun v ↦ e.symm_apply_apply v

/-- **Schur's lemma, second assertion.** A matrix commuting with every member of an irreducible
family is a scalar: `T` has an eigenvalue `c`, and `T - c` commutes with the family and is not
invertible, hence zero. Source: arXiv:1708.00362v2, `thm:Schur` (line 539). -/
theorem exists_eq_smul_one {A : ι → Matrix (Fin D) (Fin D) ℂ} (hA : IsIrreducibleAction A)
    {T : Matrix (Fin D) (Fin D) ℂ} (hT : ∀ i, A i * T = T * A i) : ∃ c : ℂ, T = c • 1 := by
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    exact ⟨0, Subsingleton.elim _ _⟩
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (toLin' T)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  refine ⟨c, ?_⟩
  have hint : ∀ i, A i * (T - c • 1) = (T - c • 1) * A i := fun i ↦ by
    rw [Matrix.mul_sub, Matrix.sub_mul, hT i, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
  rcases eq_zero_or_exists_inverse hA hA hint with h | ⟨S, -, hST⟩
  · exact sub_eq_zero.1 h
  · exfalso
    have h1 : (T - c • 1) *ᵥ v = 0 := by
      have := hv.apply_eq_smul
      rw [toLin'_apply', mulVecLin_apply] at this
      rw [sub_mulVec, this, smul_mulVec, one_mulVec, sub_self]
    refine hv.2 ?_
    calc v = (S * (T - c • 1)) *ᵥ v := by rw [hST, one_mulVec]
      _ = 0 := by rw [← mulVec_mulVec, h1, mulVec_zero]

end Matrix.IsIrreducibleAction

/-! ### Elementary blocks of the gauge-field tensor -/

namespace LGT

namespace MPS

/-- **The virtual form of the two gauge transformations** (`eq:BRightGroupTransPre`): the operator
`𝓡` on the physical index of `B` acts by `X` on the right bond and `𝓛` by `Y⁻¹` on the left bond,
`Σ_j 𝓡_{ij} B^j = B^i X` and `Σ_j 𝓛_{ij} B^j = Y⁻¹ B^i`. For a gauge field alone `Y = X`
(`eq:BLRTGroupransformation`). Source: arXiv:1708.00362v2, `eq:BRightGroupTransPre` (line 876),
`eq:BLRTGroupransformation` (line 851), `eq:BRightGroupTrans` (line 1126). -/
structure TransformsBy {α m n : Type*} [Fintype α] [Fintype m] [DecidableEq m] [Fintype n]
    (R L : Matrix α α ℂ) (B : α → Matrix m n ℂ) (Y : GL m ℂ) (X : Matrix n n ℂ) : Prop where
  /-- `𝓡 · B = B X`. -/
  right : ∀ i, ∑ j, R i j • B j = B i * X
  /-- `𝓛 · B = Y⁻¹ B`. -/
  left : ∀ i, ∑ j, L i j • B j = (↑Y⁻¹ : Matrix m m ℂ) * B i

section Kronecker

variable {μ ν E : Type*} [Fintype μ] [Fintype ν] [AddCommMonoid E] [Module ℂ E]

/-- **`𝓡 = 1 ⊗ D^r` on the physical index.** Acting with `1 ⊗ M` on the components
`B^{(m,n)}` acts with `M` on `n`. Source: arXiv:1708.00362v2, `rem:BdoubleIndex`
(lines 951–954). -/
theorem sum_one_kronecker_smul [DecidableEq μ] (M : Matrix ν ν ℂ) (B : μ × ν → E) (i : μ × ν) :
    ∑ j, ((1 : Matrix μ μ ℂ) ⊗ₖ M) i j • B j = ∑ n, M i.2 n • B (i.1, n) := by
  rw [Fintype.sum_prod_type]
  simp [kroneckerMap_apply, Matrix.one_apply, ite_smul]

/-- **`𝓛 = D^l ⊗ 1` on the physical index.** Acting with `M ⊗ 1` on the components
`B^{(m,n)}` acts with `M` on `m`. Source: arXiv:1708.00362v2, `rem:BdoubleIndex`
(lines 951–954). -/
theorem sum_kronecker_one_smul [DecidableEq ν] (M : Matrix μ μ ℂ) (B : μ × ν → E) (i : μ × ν) :
    ∑ j, (M ⊗ₖ (1 : Matrix ν ν ℂ)) i j • B j = ∑ m, M i.1 m • B (m, i.2) := by
  rw [Fintype.sum_prod_type]
  simp [kroneckerMap_apply, Matrix.one_apply, ite_smul]

end Kronecker

section ElementaryBlock

variable {G : Type*} {l r D₁ D₂ : ℕ} {Dl : G → Matrix (Fin l) (Fin l) ℂ}
  {Dr : G → Matrix (Fin r) (Fin r) ℂ} {B : Fin l × Fin r → Matrix (Fin D₁) (Fin D₂) ℂ}

/-- **The rows of an elementary block are intertwiners.** If `(1 ⊗ D^r(g)) · B = B X(g)`, then for
every `m` and every row `α` the matrix `T_{nβ} = B^{(m,n)}_{αβ}` satisfies `D^r(g) T = T X(g)`.
Source: arXiv:1708.00362v2, `rem:BdoubleIndex` (lines 951–954) and the proof of `prop:ElemBBlock`
(lines 1989–2000), the factor `D^r(g) ⊗ X(g)`. -/
theorem row_intertwines {X : G → Matrix (Fin D₂) (Fin D₂) ℂ}
    (hR : ∀ g i, ∑ j, ((1 : Matrix (Fin l) (Fin l) ℂ) ⊗ₖ Dr g) i j • B j = B i * X g)
    (m : Fin l) (α : Fin D₁) (g : G) :
    Dr g * Matrix.of (fun n β ↦ B (m, n) α β) = Matrix.of (fun n β ↦ B (m, n) α β) * X g := by
  ext n β
  have h := congrFun (congrFun (hR g (m, n)) α) β
  rw [sum_one_kronecker_smul] at h
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at h
  simpa [Matrix.mul_apply] using h

/-- **The columns of an elementary block are intertwiners.** If `(D^l(g) ⊗ 1) · B = W(g) B`, then
for every `n` and every column `β` the matrix `S_{mα} = B^{(m,n)}_{αβ}` satisfies
`D^l(g) S = S W(g)ᵀ`. With `W(g) = Y(g)⁻¹` the right side is the contragredient of `Y`. Source:
arXiv:1708.00362v2, `rem:BdoubleIndex` (lines 951–954) and the proof of `prop:ElemBBlock`
(lines 1989–2000), the factor `D^l(h) ⊗ \overline{Y(h)}`. -/
theorem column_intertwines {W : G → Matrix (Fin D₁) (Fin D₁) ℂ}
    (hL : ∀ g i, ∑ j, (Dl g ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) i j • B j = W g * B i)
    (n : Fin r) (β : Fin D₂) (g : G) :
    Dl g * Matrix.of (fun m α ↦ B (m, n) α β) =
      Matrix.of (fun m α ↦ B (m, n) α β) * (W g)ᵀ := by
  ext m α
  have h := congrFun (congrFun (hL g (m, n)) α) β
  rw [sum_kronecker_one_smul] at h
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at h
  simp only [Matrix.mul_apply, of_apply, transpose_apply, h]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Proposition `prop:ElemBBlock`, the vanishing alternative.** An elementary block
(`def:ElementaryBblock`): `𝓡(g) = 1 ⊗ D^r(g)` and `𝓛(g) = D^l(g) ⊗ 1` act on `B` by
`𝓡(g) · B = B X(g)` and `𝓛(g) · B = Y(g)⁻¹ B` (`eq:BRightGroupTransPre`), with `D^l`, `D^r`, `X`
and `Y` irreducible. Then `B = 0` unless `X ≅ D^r` and `(Y⁻¹)ᵀ ≅ D^l`. The multipliers are not
used. Source: arXiv:1708.00362v2, `def:ElementaryBblock` (line 997) and `prop:ElemBBlock`
(line 1003, proof at lines 1958–2001). -/
theorem eq_zero_or_equiv_of_elementaryBlock {X : G → Matrix (Fin D₂) (Fin D₂) ℂ}
    {Y : G → GL (Fin D₁) ℂ} (hDl : IsIrreducibleAction Dl) (hDr : IsIrreducibleAction Dr)
    (hX : IsIrreducibleAction X)
    (hY : IsIrreducibleAction fun g ↦ (Y g : Matrix (Fin D₁) (Fin D₁) ℂ))
    (h : ∀ g, TransformsBy (1 ⊗ₖ Dr g) (Dl g ⊗ₖ 1) B (Y g) (X g)) :
    B = 0 ∨ IsEquivalentAction Dr X ∧
      IsEquivalentAction Dl fun g ↦ (↑(Y g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ)ᵀ := by
  by_cases hB : ∀ i α β, B i α β = 0
  · exact Or.inl (funext fun i ↦ Matrix.ext (hB i))
  right
  push Not at hB
  obtain ⟨⟨m, n⟩, α, β, hαβ⟩ := hB
  have hrow := row_intertwines (fun g ↦ (h g).right) m α
  have hcol := column_intertwines (fun g ↦ (h g).left) n β
  constructor
  · obtain h0 | ⟨S, hTS, hST⟩ := hX.eq_zero_or_exists_inverse hDr hrow
    · exact absurd (congrFun (congrFun h0 n) β) hαβ
    · exact ⟨_, S, hTS, hST, hrow⟩
  · obtain h0 | ⟨S, hTS, hST⟩ := hY.contragredient.eq_zero_or_exists_inverse hDl hcol
    · exact absurd (congrFun (congrFun h0 m) α) hαβ
    · exact ⟨_, S, hTS, hST, hcol⟩

end ElementaryBlock

section ElementaryBlockEqual

variable {G : Type*} {l r : ℕ} {Dl : G → Matrix (Fin l) (Fin l) ℂ}
  {Dr : G → Matrix (Fin r) (Fin r) ℂ} {X : G → Matrix (Fin r) (Fin r) ℂ} {Y : G → GL (Fin l) ℂ}
  {B : Fin l × Fin r → Matrix (Fin l) (Fin r) ℂ}

/-- **Proposition `prop:ElemBBlock`, the nonvanishing alternative.** For an elementary block
with `X = D^r` and `(Y⁻¹)ᵀ = D^l`, and `D^l` and `D^r` irreducible, `B^{(m,n)} = c |m⟩⟨n|` for one
constant `c`. Each row of the components commutes with `D^r` and each column with `D^l`, so both
are scalars by Schur's lemma; the two descriptions agree only for
`B^{(m,n)}_{αβ} = c δ_{mα} δ_{nβ}`. Source: arXiv:1708.00362v2, `prop:ElemBBlock` (line 1003, proof
at lines 1958–2001). -/
theorem exists_eq_smul_single_of_elementaryBlock (hDl : IsIrreducibleAction Dl)
    (hDr : IsIrreducibleAction Dr) (hXr : ∀ g, X g = Dr g)
    (hYl : ∀ g, (↑(Y g)⁻¹ : Matrix (Fin l) (Fin l) ℂ)ᵀ = Dl g)
    (h : ∀ g, TransformsBy (1 ⊗ₖ Dr g) (Dl g ⊗ₖ 1) B (Y g) (X g)) :
    ∃ c : ℂ, ∀ m n, B (m, n) = c • single m n 1 := by
  choose c hc using fun m α ↦ hDr.exists_eq_smul_one fun g ↦ by
    rw [row_intertwines (fun g ↦ (h g).right) m α g, hXr]
  choose d hd using fun n β ↦ hDl.exists_eq_smul_one fun g ↦ by
    rw [column_intertwines (fun g ↦ (h g).left) n β g, hYl]
  have hc' : ∀ m α n β, B (m, n) α β = if n = β then c m α else 0 := fun m α n β ↦ by
    simpa [Matrix.one_apply] using congrFun (congrFun (hc m α) n) β
  have hd' : ∀ n β m α, B (m, n) α β = if m = α then d n β else 0 := fun n β m α ↦ by
    simpa [Matrix.one_apply] using congrFun (congrFun (hd n β) m) α
  rcases isEmpty_or_nonempty (Fin l × Fin r) with he | ⟨⟨m₀, n₀⟩⟩
  · exact ⟨0, fun m n ↦ (he.false (m, n)).elim⟩
  have hdiag : ∀ m, c m m = c m₀ m₀ := fun m ↦ by
    have h1 := hc' m m n₀ n₀
    have h2 := hd' n₀ n₀ m m
    have h3 := hc' m₀ m₀ n₀ n₀
    have h4 := hd' n₀ n₀ m₀ m₀
    rw [ite_eq_left rfl] at h1 h2 h3 h4
    rw [← h1, h2, ← h4, h3]
  refine ⟨c m₀ m₀, fun m n ↦ Matrix.ext fun α β ↦ ?_⟩
  rw [hc' m α n β, Matrix.smul_apply, single_apply, smul_eq_mul]
  by_cases hβ : n = β
  · subst hβ
    by_cases hα : m = α
    · subst hα
      simp [hdiag]
    · have h := hd' n n m α
      rw [hc' m α n n, ite_eq_left rfl, ite_eq_right hα] at h
      simp [h, hα]
  · simp [hβ]

/-- For a unitary `U`, the contragredient `(U⁻¹)ᵀ` is the complex conjugate `\overline{U}`. -/
theorem inv_transpose_eq_map_conj {U : GL (Fin l) ℂ}
    (hU : (U : Matrix (Fin l) (Fin l) ℂ) ∈ unitaryGroup (Fin l) ℂ) :
    (↑U⁻¹ : Matrix (Fin l) (Fin l) ℂ)ᵀ = (U : Matrix (Fin l) (Fin l) ℂ).map (starRingEnd ℂ) := by
  rw [Units.inv_eq_of_mul_eq_one_right (mem_unitaryGroup_iff.mp hU), star_eq_conjTranspose]
  ext i j
  simp

/-- **Proposition `prop:ElemBBlock` as printed.** For an elementary block with unitary `Y`,
`X = D^r` and `\overline{Y} = D^l`, `B^{(m,n)} = c |m⟩⟨n|`. Source: arXiv:1708.00362v2,
`prop:ElemBBlock` (line 1003, proof at lines 1958–2001); the source's representations are
unitary (lines 459–463). -/
theorem exists_eq_smul_single_of_elementaryBlock_of_unitary (hDl : IsIrreducibleAction Dl)
    (hDr : IsIrreducibleAction Dr) (hYu : ∀ g, (Y g : Matrix (Fin l) (Fin l) ℂ) ∈
      unitaryGroup (Fin l) ℂ) (hXr : ∀ g, X g = Dr g)
    (hYl : ∀ g, (Y g : Matrix (Fin l) (Fin l) ℂ).map (starRingEnd ℂ) = Dl g)
    (h : ∀ g, TransformsBy (1 ⊗ₖ Dr g) (Dl g ⊗ₖ 1) B (Y g) (X g)) :
    ∃ c : ℂ, ∀ m n, B (m, n) = c • single m n 1 :=
  exists_eq_smul_single_of_elementaryBlock hDl hDr hXr
    (fun g ↦ by rw [inv_transpose_eq_map_conj (hYu g), hYl]) h

end ElementaryBlockEqual

section PhysicalSubspace

variable {α β₁ β₂ : Type*} {B : α → Matrix β₁ β₂ ℂ}

/-- **The physical subspace of a gauge-field tensor**, `ℋ = span {φ_{ab}}` with
`φ_{ab} = Σ_i ⟨a|B^i|b⟩ |i⟩`. Source: arXiv:1708.00362v2, proof of `prop:HBsturct`
(lines 1896–1915). -/
def physicalSubspace (B : α → Matrix β₁ β₂ ℂ) : Submodule ℂ (α → ℂ) :=
  Submodule.span ℂ (Set.range fun p : β₁ × β₂ ↦ fun i ↦ B i p.1 p.2)

/-- **The physical subspace of a gauge-field tensor contains every one-site factor.** For any
matrix `W`, the vector `i ↦ tr(B^i W)` lies in `ℋ`; with `W` the product of the other matrices of
a word, this is the Schmidt decomposition step showing that only vectors of `ℋ` appear at one
gauge-field site. Source: arXiv:1708.00362v2, proof of `prop:HBsturct` (lines 1916–1929). -/
theorem trace_mul_mem_span [Fintype β₁] [Fintype β₂] (W : Matrix β₂ β₁ ℂ) :
    (fun i ↦ (B i * W).trace) ∈ physicalSubspace B := by
  have h : (fun i ↦ (B i * W).trace) = ∑ p : β₁ × β₂, W p.2 p.1 • fun i ↦ B i p.1 p.2 := by
    funext i
    simp only [trace, diag, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h]
  exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

/-- **`𝓡` acts on `φ_{ab}` through the right virtual index:** if `Σ_j 𝓡_{ij} B^j = B^i X`, then
`𝓡 φ_{ab} = Σ_c X_{cb} φ_{ac}`. Source: arXiv:1708.00362v2, proof of `prop:HBsturct`
(lines 1902–1915). -/
theorem mulVec_bondVector_of_right [Fintype α] [Fintype β₂] {R : Matrix α α ℂ} {X : Matrix β₂ β₂ ℂ}
    (hR : ∀ i, ∑ j, R i j • B j = B i * X) (a : β₁) (b : β₂) :
    R *ᵥ (fun i ↦ B i a b) = ∑ c, X c b • fun i ↦ B i a c := by
  funext i
  have h := congrFun (congrFun (hR i) a) b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at h
  simp only [mulVec, dotProduct, h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **`𝓛` acts on `φ_{ab}` through the left virtual index:** if `Σ_j 𝓛_{ij} B^j = W B^i`, then
`𝓛 φ_{ab} = Σ_c W_{ac} φ_{cb}`; in the source `W = Y⁻¹`. Source: arXiv:1708.00362v2, proof of
`prop:HBsturct` (lines 1902–1915). -/
theorem mulVec_bondVector_of_left [Fintype α] [Fintype β₁] {L : Matrix α α ℂ} {W : Matrix β₁ β₁ ℂ}
    (hL : ∀ i, ∑ j, L i j • B j = W * B i) (a : β₁) (b : β₂) :
    L *ᵥ (fun i ↦ B i a b) = ∑ c, W a c • fun i ↦ B i c b := by
  funext i
  have h := congrFun (congrFun (hL i) a) b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at h
  simp only [mulVec, dotProduct, h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- **`𝓡` preserves the physical subspace.** Source: arXiv:1708.00362v2, proof of `prop:HBsturct`
(lines 1902–1915). -/
theorem mulVec_mem_physicalSubspace_of_right [Fintype α] [Fintype β₂] {R : Matrix α α ℂ}
    {X : Matrix β₂ β₂ ℂ} (hR : ∀ i, ∑ j, R i j • B j = B i * X) {v : α → ℂ}
    (hv : v ∈ physicalSubspace B) : R *ᵥ v ∈ physicalSubspace B := by
  refine (Submodule.span_le (p := (physicalSubspace B).comap R.mulVecLin)).2 ?_ hv
  rintro _ ⟨⟨a, b⟩, rfl⟩
  change R *ᵥ (fun i ↦ B i a b) ∈ physicalSubspace B
  rw [mulVec_bondVector_of_right hR]
  exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, c), rfl⟩)

/-- **`𝓛` preserves the physical subspace.** Source: arXiv:1708.00362v2, proof of
`prop:HBsturct` (lines 1902–1915). -/
theorem mulVec_mem_physicalSubspace_of_left [Fintype α] [Fintype β₁] {L : Matrix α α ℂ}
    {W : Matrix β₁ β₁ ℂ} (hL : ∀ i, ∑ j, L i j • B j = W * B i) {v : α → ℂ}
    (hv : v ∈ physicalSubspace B) : L *ᵥ v ∈ physicalSubspace B := by
  refine (Submodule.span_le (p := (physicalSubspace B).comap L.mulVecLin)).2 ?_ hv
  rintro _ ⟨⟨a, b⟩, rfl⟩
  change L *ᵥ (fun i ↦ B i a b) ∈ physicalSubspace B
  rw [mulVec_bondVector_of_left hL]
  exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨(c, b), rfl⟩)

/-- **`𝓡` and `𝓛` commute on the physical subspace.** If `Σ_j 𝓡_{ij} B^j = B^i X` and
`Σ_j 𝓛_{ij} B^j = W B^i`, then `𝓛 𝓡 v = 𝓡 𝓛 v` for every `v ∈ ℋ`. On the complement of this
subspace the source does not show commutation. Source: arXiv:1708.00362v2, proof of
`prop:HBsturct` (lines 1932–1935). -/
theorem mulVec_comm_of_mem_physicalSubspace [Fintype α] [Fintype β₁] [Fintype β₂]
    {R L : Matrix α α ℂ} {X : Matrix β₂ β₂ ℂ} {W : Matrix β₁ β₁ ℂ}
    (hR : ∀ i, ∑ j, R i j • B j = B i * X) (hL : ∀ i, ∑ j, L i j • B j = W * B i) {v : α → ℂ}
    (hv : v ∈ physicalSubspace B) : L *ᵥ (R *ᵥ v) = R *ᵥ (L *ᵥ v) := by
  refine LinearMap.eqOn_span (f := L.mulVecLin ∘ₗ R.mulVecLin) (g := R.mulVecLin ∘ₗ L.mulVecLin)
    ?_ hv
  rintro _ ⟨⟨a, b⟩, rfl⟩
  change L *ᵥ (R *ᵥ fun i ↦ B i a b) = R *ᵥ (L *ᵥ fun i ↦ B i a b)
  rw [mulVec_bondVector_of_right hR, mulVec_bondVector_of_left hL, mulVec_sum, mulVec_sum]
  simp only [mulVec_smul, mulVec_bondVector_of_right hR, mulVec_bondVector_of_left hL,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]

end PhysicalSubspace

end MPS

end LGT
