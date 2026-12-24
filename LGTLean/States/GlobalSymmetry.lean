/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import TNLean.MPS.Transfer.ReductionExistence
import TNLean.MPS.Tensor.Gauge.OnSiteSymmetry
import LGTLean.States.BNTExpansionUnitary

/-!
# Matrix product states of matter with a global symmetry: a normal tensor

Theorem `thm:GlobalSymmVirtTrans` of Kull, Molnár, Zohar and Cirac: if the matrix product vectors
of a tensor `A` of matter are invariant under the global action `Θ(g)^{⊗N}` of a group for every
length `N` (Definition `def:OneDofGlobalSymm`), then the physical action becomes a virtual one,

* `Σ_{i'} Θ(g)_{i i'} A^{i'} = X(g)⁻¹ A^i X(g)` (`eq:AGlobalSymm`),

and `g ↦ X(g)` is a projective representation. This file proves it for a normal tensor `A`,
the canonical form with one block, for any group and any representation `Θ`:

* the virtual matrix `X(g)` comes from TNLean's reduction theorem for a normal target
  (`MPSTensor.exists_isReduction_of_isNormal_of_sameMPV₂Pos`, the equality case of
  arXiv:1706.07329v2, Proposition 20): the twisted tensor `Θ(g) · A` generates the same vectors
  as `A` and has the same bond dimension, so the reduction is a similarity;
* `X(g) X(h)` and `X(gh)` both conjugate `A` into `Θ(gh) · A`, so they are proportional by the
  uniqueness of the gauge of a normal tensor (`MPSTensor.gauge_phase_unique_of_isNormal`): this
  is the last step of the source's proof (lines 1591–1606), with `M` ranging over all matrices.

For the source's normal tensors (`IsNormalTensor`) in canonical form II and a unitary `Θ`, the
virtual matrices can be chosen unitary: `Θ(g) · A` is again left-canonical (`prop:KrusMix`,
line 498), so the gauge between two left-canonical tensors is a multiple of a unitary
(`LGT.MPS.exists_conjTranspose_mul_self_eq_smul_one_of_isLeftCanonical`).

For one normal block no phase and no permutation arises, for any group: the twisted tensor has
the same vectors as `A` at every length, so the phase of the gauge is one. The source's
hypothesis that `G` is a connected Lie group (line 1247) is used only to remove the permutation
`Π(g)` of blocks (`lem:PiIsRep`, lines 1551–1589) and the phases of the blocks, which do not occur
here. The canonical form with several blocks, for a connected group, is in
`LGTLean/States/GlobalSymmetryCF.lean`.

**Scope restriction (normal tensors):** the source states Theorem `thm:GlobalSymmVirtTrans` for
a tensor in canonical form II, `A = ⊕_j ⊕_q μ_{j,q} A_j`, and a connected Lie group. This file
proves it for a normal tensor, the canonical form with one block (the weight cancels), and any
group; the source's statement is proved in `LGTLean/States/GlobalSymmetryCF.lean`. See
`docs/paper-gaps/kmzc17_global_symmetry_virtual.tex`.

The global symmetry is TNLean's `MPSTensor.IsOnSiteSymmetric A Θ`: `Θ(g) · A` generates the same
matrix product vectors as `A` at every length, which is `Θ(g)^{⊗N} ψ^N_A = ψ^N_A`
(`MPSTensor.mpv_twistedTensor`).

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, Definition `def:OneDofGlobalSymm`
(line 624), Theorem `thm:GlobalSymmVirtTrans` (lines 1246–1264, proof at lines 1530–1607,
`lem:PiIsRep` at lines 1551–1589), `prop:KrusMix` (line 498).

## Main results

* `LGT.MPS.exists_gl_of_twisted_sameMPV` — `Θ · A = X⁻¹ A X` for a single operator `Θ` whose
  twist has the vectors of a normal tensor `A`.
* `LGT.MPS.exists_projectiveRepresentation_of_global_invariant` — Theorem
  `thm:GlobalSymmVirtTrans` for a normal tensor: `Θ(g) · A = X(g)⁻¹ A X(g)` with `X` a projective
  representation.
* `LGT.MPS.exists_unitary_projectiveRepresentation_of_global_invariant` — the same for a normal
  tensor in canonical form II and a unitary `Θ`, with `X(g)` unitary.
-/

open Matrix MPTensor MPSTensor

namespace LGT

namespace MPS

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

section Single

omit [Fintype α] [DecidableEq α] in
/-- **The virtual action of a single physical operator.** If the tensor `Θ · A`,
`(Θ · A)^i = Σ_{i'} Θ_{i i'} A^{i'}`, generates the same matrix product vectors as a normal tensor
`A` at every positive length, then `Θ · A = X⁻¹ A X` for an invertible `X`. Source:
arXiv:1708.00362v2, `eq:preGroupProp` (line 1534) for one block, where no permutation and no
phase arise. -/
theorem exists_gl_of_twisted_sameMPV [Finite α] {A B : MPTensor α (Fin D)} (hA : Kraus.IsNormal A)
    (hB : SameMPV₂Pos B A) :
    ∃ X : GL (Fin D) ℂ, ∀ i, B i = (↑X⁻¹ : Matrix (Fin D) (Fin D) ℂ) * A i * X := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact ⟨1, fun i ↦ Subsingleton.elim _ _⟩
  have : NeZero D := ⟨hD.ne'⟩
  obtain ⟨V, W, hVW, hw⟩ := exists_isReduction_of_isNormal_of_sameMPV₂Pos A B hA hB
  have hWV : W * V = 1 := mul_eq_one_comm.mp hVW
  refine ⟨⟨V, W, hVW, hWV⟩, fun i ↦ ?_⟩
  have hi := hw [i]
  simp only [Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one] at hi
  change B i = W * A i * V
  rw [← hi, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hWV, Matrix.one_mul, Matrix.mul_assoc, hWV,
    Matrix.mul_one]

end Single

section Group

variable {G : Type} [Group G]

/-- **The virtual matrices compose projectively.** If `Θ(g) · A = X(g)⁻¹ A X(g)` for every `g`
and `A` is normal, then `X(g) X(h) = ω(g, h) X(gh)` for a nonzero scalar `ω(g, h)`: both sides
conjugate `A` into `Θ(gh) · A`, and the gauge of a normal tensor is unique up to a scalar.
Source: arXiv:1708.00362v2, proof of `thm:GlobalSymmVirtTrans`, lines 1536–1544 and 1591–1606. -/
theorem exists_unit_mul_eq_smul_of_twisted_eq {A : MPTensor α (Fin D)} (hA : Kraus.IsNormal A)
    (Θ : G →* Matrix α α ℂ) (X : G → GL (Fin D) ℂ)
    (hX : ∀ g i, twistedTensor A Θ g i =
      (↑(X g)⁻¹ : Matrix (Fin D) (Fin D) ℂ) * A i * (X g : Matrix (Fin D) (Fin D) ℂ))
    (g h : G) :
    ∃ u : Units ℂ, (X g : Matrix (Fin D) (Fin D) ℂ) * (X h : Matrix (Fin D) (Fin D) ℂ) =
      (u : ℂ) • (X (g * h) : Matrix (Fin D) (Fin D) ℂ) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact ⟨1, Subsingleton.elim _ _⟩
  have : NeZero D := ⟨hD.ne'⟩
  have hrel : ∀ i,
      (↑(X g * X h)⁻¹ : Matrix (Fin D) (Fin D) ℂ) * A i * (X g * X h : Matrix (Fin D) (Fin D) ℂ) =
        (1 : ℂ) • ((↑(X (g * h))⁻¹ : Matrix (Fin D) (Fin D) ℂ) * A i *
          (X (g * h) : Matrix (Fin D) (Fin D) ℂ)) := by
    intro i
    rw [one_smul, ← hX, congrFun (MPSTensor.twistedTensor_mul A Θ g h) i,
      show twistedTensor (twistedTensor A Θ h) Θ g i = ∑ k, Θ g i k • twistedTensor A Θ h k
        from rfl]
    simp only [hX]
    have hconj :
        (↑(X g * X h)⁻¹ : Matrix (Fin D) (Fin D) ℂ) * A i * (X g * X h : Matrix (Fin D) (Fin D) ℂ) =
        (↑(X h)⁻¹ : Matrix (Fin D) (Fin D) ℂ) * twistedTensor A Θ g i *
          (X h : Matrix (Fin D) (Fin D) ℂ) := by
      rw [hX, _root_.mul_inv_rev]
      simp only [Units.val_mul, Matrix.mul_assoc]
    rw [hconj]
    simp only [twistedTensor, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨-, u, hu⟩ := gauge_phase_unique_of_isNormal hA hrel
  exact ⟨u, by simpa only [Units.val_mul] using hu⟩

/-- **Theorem `thm:GlobalSymmVirtTrans` for a normal tensor.** Let `Θ` be a representation of a
group `G` on the physical space and `A` a normal tensor whose matrix product vectors are
invariant under `Θ(g)^{⊗N}` for every `g` and every length `N` (`def:OneDofGlobalSymm`). Then
there is a projective representation `X` of `G` on the bond space with
`Σ_{i'} Θ(g)_{i i'} A^{i'} = X(g)⁻¹ A^i X(g)` (`eq:AGlobalSymm`). Neither unitarity nor
connectedness is used. Source: arXiv:1708.00362v2, `thm:GlobalSymmVirtTrans`, lines 1246–1264,
for one block. -/
theorem exists_projectiveRepresentation_of_global_invariant {A : MPTensor α (Fin D)}
    (hA : Kraus.IsNormal A) (Θ : G →* Matrix α α ℂ) (hsym : IsOnSiteSymmetric A Θ) :
    ∃ (ω : ScalarCocycle G) (X : ProjectiveRepresentation (D := D) ω),
      ∀ g i, twistedTensor A Θ g i =
        (↑(X.X g)⁻¹ : Matrix (Fin D) (Fin D) ℂ) * A i * (X.X g : Matrix (Fin D) (Fin D) ℂ) := by
  choose X hX using fun g ↦
    exists_gl_of_twisted_sameMPV hA fun N _ σ ↦ (hsym g N σ).symm
  choose ω hω using fun p : G × G ↦ exists_unit_mul_eq_smul_of_twisted_eq hA Θ X hX p.1 p.2
  exact ⟨ω, ⟨X, fun g h ↦ hω (g, h)⟩, hX⟩

/-- **Theorem `thm:GlobalSymmVirtTrans` for a normal tensor, with unitarity.** If moreover `A` is
a normal tensor in the source's sense (`IsNormalTensor`: irreducible, with primitive transfer map
of spectral radius one) in canonical form II (left-canonical, `Σ_i (A^i)† A^i = 1`), and every
`Θ(g)` is unitary, the virtual matrices `X(g)` can be chosen unitary. Source:
arXiv:1708.00362v2, `thm:GlobalSymmVirtTrans`, lines 1246–1264, for one block; `def:CFII`
(line 404) and the unitarity of the representations (line 463). -/
theorem exists_unitary_projectiveRepresentation_of_global_invariant {A : MPTensor α (Fin D)}
    (hA : IsNormalTensor A) (hLC : IsLeftCanonical A) (Θ : G →* Matrix α α ℂ)
    (hΘ : ∀ g, Θ g ∈ unitaryGroup α ℂ) (hsym : IsOnSiteSymmetric A Θ) :
    ∃ (ω : ScalarCocycle G) (X : ProjectiveRepresentation (D := D) ω),
      (∀ g i, twistedTensor A Θ g i =
        (↑(X.X g)⁻¹ : Matrix (Fin D) (Fin D) ℂ) * A i * (X.X g : Matrix (Fin D) (Fin D) ℂ)) ∧
      ∀ g, (X.X g : Matrix (Fin D) (Fin D) ℂ) ∈ unitaryGroup (Fin D) ℂ := by
  have hAn : Kraus.IsNormal A := hA.isNormal
  have hU : ∀ g, ∃ U : GL (Fin D) ℂ, (U : Matrix (Fin D) (Fin D) ℂ) ∈ unitaryGroup (Fin D) ℂ ∧
      ∀ i, twistedTensor A Θ g i =
        (↑U⁻¹ : Matrix (Fin D) (Fin D) ℂ) * A i * (U : Matrix (Fin D) (Fin D) ℂ) := by
    intro g
    obtain ⟨V, hV⟩ := exists_gl_of_twisted_sameMPV hAn fun N _ σ ↦ (hsym g N σ).symm
    have hTLC : IsLeftCanonical (twistedTensor A Θ g) := by
      change ∑ i, (twistedTensor A Θ g i)ᴴ * twistedTensor A Θ g i = 1
      have h := sum_conjTranspose_twist_mul_twist A (mem_unitaryGroup_iff'.mp (hΘ g)) 1
      simp only [Matrix.mul_one] at h
      simp only [twistedTensor]
      exact h.trans hLC
    obtain ⟨c, hc, hVV⟩ := exists_conjTranspose_mul_self_eq_smul_one_of_isLeftCanonical hA hLC
      hTLC V 1 (by simp) fun i ↦ by rw [one_smul, hV]
    obtain ⟨U, hUu, hUV⟩ := exists_unitary_conj_eq_of_conjTranspose_mul_self_eq_smul_one V hc hVV
    exact ⟨U, hUu, fun i ↦ by rw [hUV, hV]⟩
  choose X hXu hX using hU
  choose ω hω using fun p : G × G ↦ exists_unit_mul_eq_smul_of_twisted_eq hAn Θ X hX p.1 p.2
  exact ⟨ω, ⟨X, fun g h ↦ hω (g, h)⟩, hX, hXu⟩

end Group

end MPS

end LGT
