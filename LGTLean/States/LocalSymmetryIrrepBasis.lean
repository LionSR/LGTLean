/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.LocalSinglets
import LGTLean.States.LocalSymmetryCF

/-!
# A matter tensor with a local symmetry has only trivial components

Corollary `cor:decomposeTheta` of Kull, Molnár, Zohar and Cirac. Write the physical space of a
matter tensor `A` in a basis `{|j, m⟩}` adapted to a decomposition of `Θ` into irreducible
representations, `Θ(g)|j, m⟩ = Σ_n D^j(g)_{n m} |j, n⟩` (`eq:IrrepBasis`), and let
`Ã^{j,m} = Σ_i ⟨j, m|i⟩ A^i` be the tensor in that basis (`rem:changeOfBasis`). If the matrix
product vectors of `A` have a local symmetry (`def:OneDofSymm`), then `Ã^{j,m} ≠ 0` only for the
`j` with `D^j(g) = 𝟙_{1×1}` for all `g`.

In matrix form the basis change is a matrix `U` (rows `(j, m)`, the source's `⟨j, m|i⟩`) with
`U Θ(g) = (⊕_j D^j(g)) U`. The proof is the source's: Theorem `thm:TrivTensorTrans`
(`LGT.MPS.IsBNTExpansion.copySum_twisted_eq_of_site_invariant`) gives
`Σ_{i'} Θ(g)_{i i'} A^{i'} = A^i`, so `Σ_n D^j(g)_{m n} Ã^{j,n} = Ã^{j,m}`: every vector of
entries `(Ã^{j,m}_{αβ})_m` is fixed by the irreducible `D^j`; a nonzero one spans an invariant
line, hence the whole space, so `D^j` is one-dimensional and trivial
(`LGT.MPS.eq_one_of_sum_smul_eq`). The single-site invariance used by Theorem
`thm:TrivTensorTrans` follows from the local symmetry by taking the identity at every other site
(`LGT.MPS.slice_mem_fixedSubmodule_of_local_invariant`).

The hypotheses are weaker than the source's: `G` is any monoid, `Θ` any homomorphism into the
matrices, and `U` any matrix with `U Θ(g) = (⊕_j D^j(g)) U` and every `D^j` irreducible; it need
be neither unitary nor invertible (the source's basis is orthonormal, `G` finite or compact Lie
with unitary representations, lines 446 and 463). The existence of such a `U`, invertible, is
`Matrix.exists_mul_eq_fromBlocks_mul` and its variants in `LGTLean.States.CompleteReducibility`.
The canonical form is that of `LGTLean.States.LocalSymmetryCF`, with nonzero weights and at least
one basis tensor (the library's conventions; `docs/paper-gaps/kmzc17_local_symmetry_normal.tex`).

Source: arXiv:1708.00362v2, Corollary `cor:decomposeTheta` (line 774, proof at lines 1656–1660),
Theorem `thm:TrivTensorTrans` (line 757), Definition `def:OneDofSymm` (line 615),
`eq:IrrepBasis` (line 484) and Remark `rem:changeOfBasis` (line 491).

## Main results

* `LGT.MPS.eq_one_of_sum_smul_eq` — a family fixed by an irreducible family of matrices is zero
  unless the family is the one-dimensional identity.
* `LGT.MPS.irrepComponent_trivial_of_twisted_eq` — the components of a tensor fixed by `Θ` in an
  irreducible-representation basis.
* `LGT.MPS.IsBNTExpansion.copySum_twisted_eq_of_local_invariant` — Theorem `thm:TrivTensorTrans`
  under the local symmetry of Definition `def:OneDofSymm`.
* `LGT.MPS.IsBNTExpansion.irrepComponent_trivial_of_local_invariant` — Corollary
  `cor:decomposeTheta`.
-/

open Matrix QuantumCircuit

namespace LGT

namespace MPS

section Irreducible

variable {G β γ : Type*} {n : ℕ}

/-- **Fixed vectors of an irreducible family.** If an irreducible family `D(g)` of `n × n`
matrices fixes a family of matrices, `Σ_{m'} D(g)_{m m'} F_{m'} = F_m`, and some `F_m` is
nonzero, then `n = 1` and every `D(g)` is the identity. Source: arXiv:1708.00362v2, proof of
`cor:decomposeTheta`, lines 1656–1660. -/
theorem eq_one_of_sum_smul_eq {D : G → Matrix (Fin n) (Fin n) ℂ} (hD : IsIrreducibleAction D)
    {F : Fin n → Matrix β γ ℂ} (hF : ∀ g m, ∑ m', D g m m' • F m' = F m) {m : Fin n}
    (hm : F m ≠ 0) : n = 1 ∧ ∀ g, D g = 1 := by
  obtain ⟨a, b, hab⟩ : ∃ a b, F m a b ≠ 0 := by
    by_contra h
    exact hm (Matrix.ext fun a b ↦ by_contra fun hne ↦ h ⟨a, b, hne⟩)
  let v : Fin n → ℂ := fun m ↦ F m a b
  have hv : v ≠ 0 := fun h ↦ hab (congr_fun h m)
  have hfix (g : G) : D g *ᵥ v = v := by
    funext m
    have := congr_fun (congr_fun (hF g m) a) b
    simpa [v, mulVec, dotProduct, Matrix.sum_apply] using this
  have hinv : IsInvariantSubmodule D (ℂ ∙ v) := by
    intro g w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [mulVec_smul, hfix]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  have htop : (ℂ ∙ v) = ⊤ := by
    rcases hD _ hinv with h | h
    · exact absurd (Submodule.span_singleton_eq_bot.1 h) hv
    · exact h
  refine ⟨?_, fun g ↦ ?_⟩
  · have := finrank_span_singleton (K := ℂ) hv
    rw [htop, finrank_top, Module.finrank_fin_fun] at this
    exact this
  · have hall (w : Fin n → ℂ) : D g *ᵥ w = w := by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (htop ▸ Submodule.mem_top : w ∈ ℂ ∙ v)
      rw [mulVec_smul, hfix]
    ext i j
    have := congr_fun (hall (Pi.single j 1)) i
    simpa [mulVec_single, Matrix.one_apply, Pi.single_apply] using this

end Irreducible

section IrrepBasis

variable {G : Type*} {α β ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

/-- In a block-diagonal basis the action on the component `(j, m)` involves only the block
`j`. -/
theorem sum_blockDiagonal'_smul {β : Type*} (D : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℂ)
    (F : (Σ j, Fin (n j)) → Matrix β β ℂ) (j : ι) (m : Fin (n j)) :
    ∑ q, blockDiagonal' D ⟨j, m⟩ q • F q = ∑ m', D j m m' • F ⟨j, m'⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single j]
  · simp only [blockDiagonal'_apply_eq]
  · intro k _ hk
    exact Finset.sum_eq_zero fun m' _ ↦ by
      rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hk), zero_smul]
  · simp

/-- The tensor `Ã^q = Σ_i U_{q i} A^i` in a new basis of the physical space is fixed by any
`M` with `U Θ = M U` when `A` is fixed by `Θ`. Source: arXiv:1708.00362v2, proof of
`cor:decomposeTheta`, lines 1656–1660, with `rem:changeOfBasis` (line 491). -/
theorem sum_smul_basisChange_eq {κ : Type*} [Fintype κ] {Θ : Matrix α α ℂ} {M : Matrix κ κ ℂ}
    {U : Matrix κ α ℂ} (hU : U * Θ = M * U) {T : α → Matrix β β ℂ}
    (hT : ∀ i, ∑ j, Θ i j • T j = T i) (p : κ) :
    ∑ q, M p q • ∑ i, U q i • T i = ∑ i, U p i • T i := by
  calc ∑ q, M p q • ∑ i, U q i • T i = ∑ i, (M * U) p i • T i := by
        simp only [Finset.smul_sum, smul_smul, mul_apply, Finset.sum_smul]
        exact Finset.sum_comm
    _ = ∑ i', U p i' • ∑ i, Θ i' i • T i := by
        rw [← hU]
        simp only [mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm
    _ = _ := by simp only [hT]

/-- **The components of a fixed tensor in an irreducible-representation basis.** Let `A` be
fixed by every `Θ(g)`, `Σ_{i'} Θ(g)_{i i'} A^{i'} = A^i`, and let `U Θ(g) = (⊕_j D^j(g)) U` with
every `D^j` irreducible. Then `Ã^{j,m} = Σ_i U_{(j,m), i} A^i` is nonzero only if `D^j` is the
one-dimensional identity. Source: arXiv:1708.00362v2, `cor:decomposeTheta`, line 774 (proof at
lines 1656–1660). -/
theorem irrepComponent_trivial_of_twisted_eq {Θ : G → Matrix α α ℂ}
    {D : ∀ j, G → Matrix (Fin (n j)) (Fin (n j)) ℂ} {U : Matrix (Σ j, Fin (n j)) α ℂ}
    (hU : ∀ g, U * Θ g = blockDiagonal' (fun j ↦ D j g) * U) (hD : ∀ j, IsIrreducibleAction (D j))
    {T : α → Matrix β β ℂ} (hT : ∀ g i, ∑ j, Θ g i j • T j = T i) (j : ι) (m : Fin (n j))
    (hm : ∑ i, U ⟨j, m⟩ i • T i ≠ 0) :
    n j = 1 ∧ ∀ g, D j g = 1 := by
  refine eq_one_of_sum_smul_eq (hD j) (F := fun m ↦ ∑ i, U ⟨j, m⟩ i • T i) (fun g m ↦ ?_) hm
  rw [← sum_blockDiagonal'_smul (fun j ↦ D j g) (fun q ↦ ∑ i, U q i • T i) j m]
  exact sum_smul_basisChange_eq (hU g) (hT g) _

end IrrepBasis

namespace IsBNTExpansion

variable {G : Type*} [Monoid G] {d : ℕ} {P : MPSTensor.SectorDecomposition (Fin d)}
  {A : (p : Σ j, Fin (P.copies j)) → MPTensor (Fin d) (Fin (P.basisDim p.1))}

/-- **Theorem `thm:TrivTensorTrans` under a local symmetry.** If the matrix product vectors of
a tensor in canonical form, `A = ⊕_j ⊕_q μ_{j,q} e^{iφ_{j,q}} V_{j,q}⁻¹ A_j V_{j,q}`, satisfy
`Θ(g₁) ⊗ ⋯ ⊗ Θ(g_N) ψ^N = ψ^N` for all lengths `N` and all `g₁, …, g_N` (Definition
`def:OneDofSymm`), then `Σ_{i'} Θ(g)_{i i'} A^{i'} = A^i` for every `g`. Source:
arXiv:1708.00362v2, `thm:TrivTensorTrans` (line 757) and `def:OneDofSymm` (line 615). -/
theorem copySum_twisted_eq_of_local_invariant (hE : IsBNTExpansion P A)
    (Θ : G →* Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ (N : ℕ) (g : Fin N → G), piKronecker (fun k ↦ Θ (g k)) *ᵥ
      (fun σ ↦ MPTensor.mpv (copySum P A) σ) = fun σ ↦ MPTensor.mpv (copySum P A) σ)
    (g : G) (i : Fin d) :
    ∑ j, Θ g i j • copySum P A j = copySum P A i := by
  refine hE.copySum_twisted_eq_of_site_invariant (Θ g) (fun L σ ↦ ?_) i
  have := (LinearMap.mem_commonFixedSubmodule_iff.1
    (slice_mem_fixedSubmodule_of_local_invariant Θ _ (h (L + 1)) 0 σ)) g
  have := congr_fun this (σ 0)
  simpa [Matrix.mulVecLin_apply, mulVec, dotProduct] using this

/-- **Corollary `cor:decomposeTheta`.** Let the matrix product vectors of a tensor `A` in
canonical form have a local symmetry under `Θ` (Definition `def:OneDofSymm`, all lengths), and
let `U Θ(g) = (⊕_j D^j(g)) U` with every `D^j` irreducible, so that the rows `(j, m)` of `U`
give the irreducible-representation basis of `eq:IrrepBasis`. Then the tensor
`Ã^{j,m} = Σ_i U_{(j,m), i} A^i` in that basis is nonzero only for `j` with `D^j(g) = 𝟙_{1×1}`
for all `g`. Source: arXiv:1708.00362v2, `cor:decomposeTheta`, line 774 (proof at
lines 1656–1660). -/
theorem irrepComponent_trivial_of_local_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} (hE : IsBNTExpansion P A) (Θ : G →* Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ (N : ℕ) (g : Fin N → G), piKronecker (fun k ↦ Θ (g k)) *ᵥ
      (fun σ ↦ MPTensor.mpv (copySum P A) σ) = fun σ ↦ MPTensor.mpv (copySum P A) σ)
    {D : ∀ j, G → Matrix (Fin (n j)) (Fin (n j)) ℂ} {U : Matrix (Σ j, Fin (n j)) (Fin d) ℂ}
    (hU : ∀ g, U * Θ g = blockDiagonal' (fun j ↦ D j g) * U) (hD : ∀ j, IsIrreducibleAction (D j))
    (j : ι) (m : Fin (n j)) (hm : ∑ i, U ⟨j, m⟩ i • copySum P A i ≠ 0) :
    n j = 1 ∧ ∀ g, D j g = 1 :=
  irrepComponent_trivial_of_twisted_eq (Θ := fun g ↦ Θ g) hU hD
    (hE.copySum_twisted_eq_of_local_invariant Θ h) j m hm

end IsBNTExpansion

end MPS

end LGT
