/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CompactFourier
import LGTLean.Realization.SU2PeterWeylDense

/-!
# `L²(SU(2))` as the link space: the Peter–Weyl basis and the regular representations

The sources identify the link space of an `SU(2)` lattice gauge theory in the representation
basis with the square-integrable functions on the group, through the non-Abelian Fourier
transform `⟨g | j m n⟩ = √(2j + 1) D^j_{mn}(g)` (arXiv:1409.3085v2, equation `Fourier`, lines
92–98 and 690–697; arXiv:1511.08426, equation `FTrans`, lines 188–193, and line 232 for `SU(2)`
with Euler angles, with the Haar measure normalized to mass one in place of `8π²`), under which
the left and right group actions on the link (arXiv:1409.3085v2, lines 103–110) become the left
and right translations of functions.

The invariance of the Haar measure, the regular representations, the Peter–Weyl basis and the
unitary Fourier transform are those of every compact group
(`LGTLean/Realization/CompactRegularRep.lean`, `LGTLean/Realization/CompactFourier.lean`). This file
applies them to `SU(2)` with the Wigner matrices.

* **The spins are the irreducible representations of `SU(2)`** (`LGT.SU2Irreps.wignerFamily`): the
  Wigner matrices `D^{K/2}`, `K = 0, 1, 2, …`, are continuous, unitary, irreducible and pairwise
  inequivalent, and every continuous irreducible representation of `SU(2)` is equivalent to one of
  them. Irreducibility and inequivalence are Schur's lemma
  (`LGTLean/Realization/SU2Schur.lean`); completeness follows from the density of the matrix
  coefficients, proved in `LGTLean/Realization/SU2PeterWeylDense.lean` from the Clebsch–Gordan
  series and the Stone–Weierstrass theorem, without the Peter–Weyl theorem.
* **The Peter–Weyl basis of `L²(SU(2))`** is therefore
  `LGT.SU2Irreps.wignerFamily.peterWeylBasis LGT.SU2Irreps.haarSU2`: the functions
  `g ↦ √(K + 1) D^{K/2}_{ab}(g)`, indexed by `Σ K, Fin (K + 1) × Fin (K + 1)`, are a Hilbert basis.
  The basis vector `⟨K, a, b⟩` is the image of the orthonormal state `|K/2, a, b⟩` of the link space
  in the monomial basis (`LGT.SU2Irreps.linkL2_linkBasis`).
* **The map of the link space intertwines the translations** (`LGT.SU2Irreps.linkL2_leftHom`,
  `LGT.SU2Irreps.linkL2_rightHom`): `W(L_h Ψ) = λ_h (W Ψ)` and `W(R_h Ψ) = ρ_h (W Ψ)`, the
  statements of `LGT.SU2Irreps.linkFunction_leftHom` and `LGT.SU2Irreps.linkFunction_rightHom`
  in `L²`. Here the link space carries the representation matrices of
  `LGT.SU2Irreps.irrep` in the monomial basis, which are not unitary; for the unitary matrices
  `D^{K/2}` the statements are `LGT.CompactGroup.IrrepFamily.linkL2_leftHom` and
  `LGT.CompactGroup.IrrepFamily.linkL2_rightHom`.

The family `LGT.SU2Irreps.wignerFamily` mentions no gauge theory and moves to QICLean with
`LGT.SU2Irreps`.

## Main definitions

* `LGT.SU2Irreps.wignerFamily` — the irreducible representations of `SU(2)`, by the doubled spin.

## Main results

* `LGT.SU2Irreps.linkL2_linkBasis` — the orthonormal basis `|K/2, a, b⟩` of the link space
  (`LGT.SU2Irreps.linkBasis`) goes to the Peter–Weyl basis.
* `LGT.SU2Irreps.linkL2_leftHom`, `LGT.SU2Irreps.linkL2_rightHom` — intertwining.

## References

* E. Zohar, M. Burrello, arXiv:1409.3085v2, lines 92–110 and 680–697.
* E. Zohar, J. I. Cirac, arXiv:1511.08426, lines 188–193 and 232.
* I. Kull, A. Molnár, E. Zohar, J. I. Cirac, arXiv:1708.00362v2, lines 909–919.
-/

open Matrix MeasureTheory

noncomputable section

namespace LGT

namespace SU2Irreps

open CompactGroup

/-! ### The translations -/

/-- **The map of the link space into `L²(SU(2))` intertwines the left translations**:
`W(L_h Ψ) = λ_h (W Ψ)`, where `L_h` acts on the blocks by `Ψ_J ↦ D_J(h⁻¹)ᵀ Ψ_J`
(`LGT.RepBasis.leftHom`). Source: arXiv:1409.3085v2, lines 103–110 and equation `Fourier`
(lines 92–98); arXiv:1708.00362v2, lines 913–919. -/
theorem linkL2_leftHom (h : SU2) (Ψ : RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :
    linkL2 haarSU2 (RepBasis.leftHom (irrep doublet) h Ψ) =
      leftRegular haarSU2 h (linkL2 haarSU2 Ψ) := by
  rw [linkL2_apply, linkL2_apply, leftRegular_toLp]
  congr 1
  ext g
  exact linkFunction_leftHom h Ψ g

/-- **The map of the link space into `L²(SU(2))` intertwines the right translations**:
`W(R_h Ψ) = ρ_h (W Ψ)`, where `R_h` acts on the blocks by `Ψ_J ↦ Ψ_J D_J(h)ᵀ`
(`LGT.RepBasis.rightHom`). Source: arXiv:1409.3085v2, lines 103–110 and equation `Fourier`
(lines 92–98); arXiv:1708.00362v2, lines 913–919. -/
theorem linkL2_rightHom (h : SU2) (Ψ : RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :
    linkL2 haarSU2 (RepBasis.rightHom (irrep doublet) h Ψ) =
      rightRegular haarSU2 h (linkL2 haarSU2 Ψ) := by
  rw [linkL2_apply, linkL2_apply, rightRegular_toLp]
  congr 1
  ext g
  exact linkFunction_rightHom h Ψ g

/-! ### The irreducible representations of `SU(2)` -/

/-- **A function in `L²(SU(2))` orthogonal to every matrix coefficient vanishes**, by the density of
the matrix coefficients (`LGT.SU2Irreps.orthogonal_range_linkL2`). -/
theorem orthogonal_span_coeffFun :
    (Submodule.span ℂ (Set.range fun x : Σ K : ℕ, Fin (K + 1) × Fin (K + 1) ↦
      ContinuousMap.toLp 2 haarSU2 ℂ (coeffFun x.1 x.2.1 x.2.2)))ᗮ = ⊥ := by
  refine eq_bot_iff.2 ((Submodule.orthogonal_le ?_).trans (orthogonal_range_linkL2 haarSU2).le)
  rintro _ ⟨Ψ, rfl⟩
  have h : linkFunction Ψ ∈ coeffSpan := range_linkFunction ▸ LinearMap.mem_range_self _ Ψ
  rw [linkL2_apply]
  have h' := Submodule.mem_map_of_mem
    (f := (ContinuousMap.toLp 2 haarSU2 ℂ : C(SU2, ℂ) →L[ℂ] Lp ℂ 2 haarSU2).toLinearMap) h
  rw [coeffSpan, Submodule.map_span, ← Set.range_comp] at h'
  exact h'

/-- **The Wigner representations of `SU(2)` are irreducible.** -/
theorem isIrreducible_wignerHom (k : ℕ) :
    (mulVecRepresentation (wignerHom k)).IsIrreducible :=
  isIrreducible_of_forall_commute (wignerHom k) (wignerHom_mem_unitaryGroup k)
    (mem_range_scalar_of_forall_wignerHom k)

/-- **The irreducible representations of `SU(2)` are the spins** `j = K / 2`: the Wigner matrices
`D^{K/2}` are continuous unitary irreducible representations, pairwise inequivalent, and every
continuous irreducible unitary representation of `SU(2)` is equivalent to one of them. This is the
family over which the sources sum in the Fourier transform of `SU(2)` (arXiv:1409.3085v2, lines
680–697; arXiv:1511.08426, line 232). -/
def wignerFamily : IrrepFamily SU2 fun k : ℕ ↦ Fin (k + 1) where
  rep := wignerHom
  continuous_rep := continuous_wignerHom
  unitary := wignerHom_mem_unitaryGroup
  irreducible := isIrreducible_wignerHom
  inequivalent J K hJK := isEmpty_equiv_of_forall_intertwine (wignerHom J) (wignerHom K)
    fun _ h ↦ eq_zero_of_forall_wigner_mul_eq hJK.symm h
  complete _ σ hσ _ hirr := exists_equiv_of_orthogonal_eq_bot haarSU2 wignerHom continuous_wignerHom
    wignerHom_mem_unitaryGroup isIrreducible_wignerHom orthogonal_span_coeffFun σ hσ hirr

/-- The irreducible representation of doubled spin `k` at `g` is the Wigner matrix `D^{k/2}(g)`. -/
@[simp]
theorem wignerFamily_rep (k : ℕ) (g : SU2) : wignerFamily.rep k g = wigner k g :=
  rfl

/-! ### The Peter–Weyl basis -/

/-- The normalization `√(dim j)` of the compact group is `√(2j + 1)`. -/
theorem compact_sqrtDim (K : ℕ) :
    CompactGroup.sqrtDim (fun k : ℕ ↦ Fin (k + 1)) K = sqrtDim K := by
  simp [CompactGroup.sqrtDim, sqrtDim]

/-- **The representation state `|j a b⟩` goes to the Peter–Weyl basis vector**
`√(2j + 1) D^j_{ab}`: the vector `⟨K, a, b⟩` of the orthonormal basis `LGT.SU2Irreps.linkBasis`
of the link space, the state `|K/2, a, b⟩` of arXiv:1409.3085v2, lines 92–98, has the Fourier
transform `⟨g | j a b⟩ = √(2j + 1) D^j_{ab}(g)` of arXiv:1409.3085v2, equation `Fourier`
(lines 92–98), and arXiv:1511.08426, equation `FTrans` (lines 188–193). -/
theorem linkL2_linkBasis (k : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :
    linkL2 haarSU2 (linkBasis k) = wignerFamily.peterWeylBasis haarSU2 k := by
  obtain ⟨K, a, b⟩ := k
  rw [IrrepFamily.coe_peterWeylBasis, linkL2_apply, IrrepFamily.repState, linkBasis_apply,
    linkFunction_single]
  congr 1
  ext g
  change _ = CompactGroup.sqrtDim _ K * wigner K g a b
  rw [compact_sqrtDim]
  have ha : ((monoNorm K a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos K a).ne'
  have hb : ((monoNorm K b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos K b).ne'
  rw [blockFunction_apply_eq_sum, Finset.sum_eq_single (a, b)]
  · simp only [toOrthonormal_apply, Matrix.single_apply_same, Complex.ofReal_div]
    field_simp
  · rintro ⟨c, d⟩ _ hcd
    rw [toOrthonormal_apply, Matrix.single_apply_of_ne, mul_zero, mul_zero, zero_mul]
    rintro ⟨rfl, rfl⟩
    exact hcd rfl
  · simp

end SU2Irreps

end LGT

end
