/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.BasisOfNormalTensors

/-!
# A canonical form with gauges, reduced to the left-canonical presentation

Kull, Molnár, Zohar and Cirac write a tensor in canonical form in terms of a basis of normal
tensors `A_j` as (`eq:BNTexpansion`, line 433)

  `A^i = ⊕_j ⊕_q μ_{j,q} V_{j,q}⁻¹ A_j^i V_{j,q}`,

with a gauge `V_{j,q}` on every copy; the phase `e^{iφ}` of `def:BNT` (line 424) is absorbed into
the weight `μ_{j,q}`. The canonical-form theorems of this library are proved for TNLean's
presentation `MPSTensor.IsLeftCanonicalBNTPresentation`, which has all `V_{j,q} = 1`. This file
reduces the general form to it.

The data are a sector decomposition `P` (basis tensors `B_j`, multiplicities `r_j`, weights
`μ_{j,q}`) and a tensor `A_{j,q}` for every copy. `copySum P A` is the direct sum
`⊕_j ⊕_q μ_{j,q} A_{j,q}` of `def:CF` (line 396), and `IsLeftCanonicalBNTExpansion P A` says that
the `B_j` are a left-canonical basis of normal tensors of the `A_{j,q}` in the sense of
`def:BNT`, the `(j, q)` copy being a phase and gauge transform `e^{iφ_{j,q}} V_{j,q}⁻¹ B_j V_{j,q}`
of `B_j`. The block-diagonal gauge `W = ⊕_j ⊕_q V_{j,q}` (`copyDiagonalGL`) then conjugates
`copySum P A` into the tensor of the sector decomposition with weights `μ_{j,q} e^{iφ_{j,q}}`
(`LGT.MPS.mulWeights`), whose copies are exactly the basis tensors, and that sector
decomposition is a left-canonical presentation. So the matrix product vectors are those of the
presentation, and every statement proved for the presentation transfers; a virtual matrix
`⊕_j ⊕_q X_j` of the presentation becomes `⊕_j ⊕_q V_{j,q}⁻¹ X_j V_{j,q}`.

The basis tensors are left-canonical as in `eq:BsBlockStructure` (lines 840–845), where the
source takes the `B_j` in canonical form II; the copies `A_{j,q}` are arbitrary phase and gauge
transforms of them. The weights are nonzero (the library's convention) and there is at least one
basis tensor.

`copyDiagonal` and its lemmas mention no gauge theory; they belong in TNLean next to
`SectorDecomposition.toTensor`.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, `def:CF` (line 396), `def:CFII`
(line 403), `def:BNT` (line 424), `eq:BNTexpansion` (line 433) and `eq:BsBlockStructure`
(lines 840–845).

## Main results

* `LGT.MPS.copySum_conj` — `⊕_j ⊕_q μ_{j,q} V_{j,q}⁻¹ A_{j,q} V_{j,q}` is
  `W⁻¹ (⊕_j ⊕_q μ_{j,q} A_{j,q}) W` with `W = ⊕_j ⊕_q V_{j,q}`.
* `LGT.MPS.IsLeftCanonicalBNTExpansion.exists_reduction` — the reduction to the left-canonical
  presentation.
* `LGT.MPS.IsLeftCanonicalBNTExpansion.exists_presentation_mpv_eq` — the matrix product vectors
  of a canonical form with gauges are those of a left-canonical presentation with the same basis.
* `LGT.MPS.IsBNTExpansion.exists_leftCanonical`,
  `LGT.MPS.IsBNTExpansion.exists_presentation_mpv_eq` — for a basis of normal tensors in any
  gauge (`IsBNTExpansion`), the basis tensors are gauged to left-canonical ones first.
-/

open Matrix MPTensor MPSTensor

namespace LGT

namespace MPS

variable {α : Type*}

section CopyDiagonal

variable {P : SectorDecomposition α}

/-- **The block-diagonal matrix `⊕_j ⊕_q Y_{j,q}`** over the copies of a sector decomposition,
with the block structure of `P.toTensor`: the matrix `Y_{j,q}` sits on the copy `q` of the basis
tensor `j`. Source: arXiv:1708.00362v2, `eq:BNTexpansion` (line 433). -/
noncomputable def copyDiagonal (P : SectorDecomposition α)
    (Y : (p : Σ j, Fin (P.copies j)) → Matrix (Fin (P.basisDim p.1)) (Fin (P.basisDim p.1)) ℂ) :
    Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ :=
  reindex finSigmaFinEquiv finSigmaFinEquiv
    (blockDiagonal' fun s ↦ (Y (P.flatIndexEquiv.symm s) :
      Matrix (Fin (P.flatDim s)) (Fin (P.flatDim s)) ℂ))

/-- `⊕_j ⊕_q Y_{j,q}` is multiplicative. -/
theorem copyDiagonal_mul
    (Y Z : (p : Σ j, Fin (P.copies j)) →
      Matrix (Fin (P.basisDim p.1)) (Fin (P.basisDim p.1)) ℂ) :
    copyDiagonal P Y * copyDiagonal P Z = copyDiagonal P fun p ↦ Y p * Z p := by
  rw [copyDiagonal, copyDiagonal, copyDiagonal, ← Matrix.coe_reindexLinearEquiv ℂ ℂ,
    Matrix.reindexLinearEquiv_mul]
  exact congrArg _ (blockDiagonal'_mul
    (fun s ↦ (Y (P.flatIndexEquiv.symm s) : Matrix (Fin (P.flatDim s)) (Fin (P.flatDim s)) ℂ))
    fun s ↦ (Z (P.flatIndexEquiv.symm s) : Matrix (Fin (P.flatDim s)) (Fin (P.flatDim s)) ℂ)).symm

/-- `⊕_j ⊕_q 1 = 1`. -/
theorem copyDiagonal_one : copyDiagonal P (fun _ ↦ 1) = 1 := by
  have h1 : (blockDiagonal' fun s ↦ (1 : Matrix (Fin (P.flatDim s)) (Fin (P.flatDim s)) ℂ)) = 1 :=
    blockDiagonal'_one
  rw [copyDiagonal]
  erw [h1]
  rw [Matrix.reindex_apply, submatrix_one_equiv]

/-- A linear combination of block-diagonal matrices is block diagonal. -/
theorem sum_smul_blockDiagonal' {ι K : Type*} [Fintype ι] [DecidableEq K]
    {n : K → Type*} (c : ι → ℂ)
    (f : ι → (s : K) → Matrix (n s) (n s) ℂ) :
    ∑ j, c j • blockDiagonal' (f j) = blockDiagonal' fun s ↦ ∑ j, c j • f j s := by
  ext ⟨s, x⟩ ⟨t, y⟩
  by_cases h : s = t
  · subst h
    simp [blockDiagonal'_apply_eq, Matrix.sum_apply]
  · simp [blockDiagonal'_apply_ne _ _ _ h, Matrix.sum_apply]

/-- `⊕_j ⊕_q` is linear: `Σ_k c_k (⊕_j ⊕_q Y^k_{j,q}) = ⊕_j ⊕_q Σ_k c_k Y^k_{j,q}`. -/
theorem sum_smul_copyDiagonal {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (Y : ι → (p : Σ j, Fin (P.copies j)) →
      Matrix (Fin (P.basisDim p.1)) (Fin (P.basisDim p.1)) ℂ) :
    ∑ k, c k • copyDiagonal P (Y k) = copyDiagonal P fun p ↦ ∑ k, c k • Y k p := by
  simp only [copyDiagonal, ← Matrix.coe_reindexLinearEquiv ℂ ℂ, ← LinearEquiv.map_smul,
    ← map_sum]
  exact congrArg _ (sum_smul_blockDiagonal' c fun k s ↦ (Y k (P.flatIndexEquiv.symm s) :
    Matrix (Fin (P.flatDim s)) (Fin (P.flatDim s)) ℂ))

/-- `⊕_j ⊕_q c Y_{j,q} = c (⊕_j ⊕_q Y_{j,q})`. -/
theorem copyDiagonal_smul (c : ℂ)
    (Y : (p : Σ j, Fin (P.copies j)) → Matrix (Fin (P.basisDim p.1)) (Fin (P.basisDim p.1)) ℂ) :
    copyDiagonal P (fun p ↦ c • Y p) = c • copyDiagonal P Y := by
  rw [copyDiagonal, copyDiagonal, ← Matrix.coe_reindexLinearEquiv ℂ ℂ,
    ← LinearEquiv.map_smul]
  exact congrArg _ (blockDiagonal'_smul c
    fun s ↦ (Y (P.flatIndexEquiv.symm s) : Matrix (Fin (P.flatDim s)) (Fin (P.flatDim s)) ℂ))

/-- `(⊕_j ⊕_q Y_{j,q})† = ⊕_j ⊕_q Y_{j,q}†`. -/
theorem copyDiagonal_conjTranspose
    (Y : (p : Σ j, Fin (P.copies j)) → Matrix (Fin (P.basisDim p.1)) (Fin (P.basisDim p.1)) ℂ) :
    (copyDiagonal P Y)ᴴ = copyDiagonal P fun p ↦ (Y p)ᴴ := by
  rw [copyDiagonal, copyDiagonal, conjTranspose_reindex]
  exact congrArg _ (blockDiagonal'_conjTranspose
    fun s ↦ (Y (P.flatIndexEquiv.symm s) : Matrix (Fin (P.flatDim s)) (Fin (P.flatDim s)) ℂ))

/-- **The invertible matrix `⊕_j ⊕_q V_{j,q}`** of invertible matrices `V_{j,q}`, the
block-diagonal gauge of `eq:BNTexpansion` (arXiv:1708.00362v2, line 433). -/
noncomputable def copyDiagonalGL (P : SectorDecomposition α)
    (V : (p : Σ j, Fin (P.copies j)) → GL (Fin (P.basisDim p.1)) ℂ) :
    GL (Fin P.totalDim) ℂ where
  val := copyDiagonal P fun p ↦ (V p : Matrix _ _ ℂ)
  inv := copyDiagonal P fun p ↦ (↑(V p)⁻¹ : Matrix _ _ ℂ)
  val_inv := by simp only [copyDiagonal_mul, Units.mul_inv, copyDiagonal_one]
  inv_val := by simp only [copyDiagonal_mul, Units.inv_mul, copyDiagonal_one]

/-- The matrix of `copyDiagonalGL`. -/
@[simp] theorem coe_copyDiagonalGL (V : (p : Σ j, Fin (P.copies j)) → GL (Fin (P.basisDim p.1)) ℂ) :
    (copyDiagonalGL P V : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) =
      copyDiagonal P fun p ↦ (V p : Matrix _ _ ℂ) :=
  rfl

/-- The inverse of `copyDiagonalGL`. -/
@[simp] theorem coe_copyDiagonalGL_inv
    (V : (p : Σ j, Fin (P.copies j)) → GL (Fin (P.basisDim p.1)) ℂ) :
    (↑(copyDiagonalGL P V)⁻¹ : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) =
      copyDiagonal P fun p ↦ (↑(V p)⁻¹ : Matrix _ _ ℂ) :=
  rfl

/-- `copyDiagonalGL` is multiplicative. -/
theorem copyDiagonalGL_mul (V W : (p : Σ j, Fin (P.copies j)) → GL (Fin (P.basisDim p.1)) ℂ) :
    copyDiagonalGL P V * copyDiagonalGL P W = copyDiagonalGL P fun p ↦ V p * W p :=
  Units.ext (copyDiagonal_mul _ _)

end CopyDiagonal

section CopySum

/-- **The direct sum `⊕_j ⊕_q μ_{j,q} A_{j,q}`** of a tensor `A_{j,q}` for every copy of a
sector decomposition, weighted by its weights: a tensor in canonical form in the sense of
`def:CF` (arXiv:1708.00362v2, line 396), with the normal tensors grouped by their basis tensor as
in `eq:BNTexpansion` (line 433). -/
noncomputable def copySum (P : SectorDecomposition α)
    (A : (p : Σ j, Fin (P.copies j)) → MPTensor α (Fin (P.basisDim p.1))) :
    MPTensor α (Fin P.totalDim) :=
  fun i ↦ copyDiagonal P fun p ↦ P.weight p.1 p.2 • A p i

/-- With every copy equal to its basis tensor, `copySum` is the tensor of the sector
decomposition: `eq:BNTexpansion` with `V_{j,q} = 1` (arXiv:1708.00362v2, line 433). -/
theorem copySum_copyTensor (P : SectorDecomposition α) : copySum P (copyTensor P) = P.toTensor :=
  rfl

/-- **Assembling a right transformation law over the copies.** If every copy satisfies
`Σ_{i'} 𝓡_{i i'} A_{j,q}^{i'} = A_{j,q}^i Y_{j,q}`, then
`Σ_{i'} 𝓡_{i i'} A^{i'} = A^i (⊕_j ⊕_q Y_{j,q})` for `A = ⊕_j ⊕_q μ_{j,q} A_{j,q}`.
Source: arXiv:1708.00362v2, `eq:XStruct1` (line 870). -/
theorem sum_smul_copySum_eq_mul_copyDiagonal [Fintype α] {P : SectorDecomposition α}
    {A : (p : Σ j, Fin (P.copies j)) → MPTensor α (Fin (P.basisDim p.1))} (R : Matrix α α ℂ)
    (Y : (p : Σ j, Fin (P.copies j)) → Matrix (Fin (P.basisDim p.1)) (Fin (P.basisDim p.1)) ℂ)
    (h : ∀ p i, ∑ i', R i i' • A p i' = A p i * Y p) (i : α) :
    ∑ i', R i i' • copySum P A i' = copySum P A i * copyDiagonal P Y := by
  simp only [copySum, sum_smul_copyDiagonal, copyDiagonal_mul]
  congr 1
  funext p
  rw [Matrix.smul_mul, ← h p i, Finset.smul_sum]
  simp only [smul_comm (R i _) (P.weight p.1 p.2)]

/-- **Assembling a left transformation law over the copies.** If every copy satisfies
`Σ_{i'} 𝓛_{i i'} A_{j,q}^{i'} = Y_{j,q} A_{j,q}^i`, then
`Σ_{i'} 𝓛_{i i'} A^{i'} = (⊕_j ⊕_q Y_{j,q}) A^i` for `A = ⊕_j ⊕_q μ_{j,q} A_{j,q}`.
Source: arXiv:1708.00362v2, `eq:XStruct1` (line 870). -/
theorem sum_smul_copySum_eq_copyDiagonal_mul [Fintype α] {P : SectorDecomposition α}
    {A : (p : Σ j, Fin (P.copies j)) → MPTensor α (Fin (P.basisDim p.1))} (L : Matrix α α ℂ)
    (Y : (p : Σ j, Fin (P.copies j)) → Matrix (Fin (P.basisDim p.1)) (Fin (P.basisDim p.1)) ℂ)
    (h : ∀ p i, ∑ i', L i i' • A p i' = Y p * A p i) (i : α) :
    ∑ i', L i i' • copySum P A i' = copyDiagonal P Y * copySum P A i := by
  simp only [copySum, sum_smul_copyDiagonal, copyDiagonal_mul]
  congr 1
  funext p
  rw [Matrix.mul_smul, ← h p i, Finset.smul_sum]
  simp only [smul_comm (L i _) (P.weight p.1 p.2)]

/-- **Changing the basis tensors.** The sector decomposition with the basis tensors `B'_j` in
place of those of `P`, and the same multiplicities and weights: a gauge of the basis tensors
(`def:BNT`, arXiv:1708.00362v2, line 424). -/
def withBasis (P : SectorDecomposition α)
    (B' : (j : Fin P.basisCount) → MPTensor α (Fin (P.basisDim j))) : SectorDecomposition α where
  basisCount := P.basisCount
  basisDim := P.basisDim
  basis := B'
  sectors := P.sectors

/-- **Multiplying the weights copy by copy.** The sector decomposition with the same basis
tensors and multiplicities and the weights `μ_{j,q} ζ_{j,q}`: the phase `e^{iφ}` of `def:BNT`
absorbed into the weight, as in `eq:BNTexpansion` (arXiv:1708.00362v2, lines 424–433). -/
def mulWeights (P : SectorDecomposition α)
    (ζ : (Σ j, Fin (P.copies j)) → ℂ) (hζ : ∀ p, ζ p ≠ 0) : SectorDecomposition α where
  basisCount := P.basisCount
  basisDim := P.basisDim
  basis := P.basis
  sectors :=
    { copies := P.copies
      copies_pos := P.copies_pos
      weight := fun j q ↦ P.weight j q * ζ ⟨j, q⟩
      weight_ne_zero := fun j q ↦ mul_ne_zero (P.weight_ne_zero j q) (hζ ⟨j, q⟩) }

/-- **A gauge on every copy is the block-diagonal gauge `⊕_j ⊕_q V_{j,q}`.** The direct sum
`⊕_j ⊕_q μ_{j,q} V_{j,q}⁻¹ A_{j,q} V_{j,q}` is `W⁻¹ (⊕_j ⊕_q μ_{j,q} A_{j,q}) W` with
`W = ⊕_j ⊕_q V_{j,q}`. Source: arXiv:1708.00362v2, `eq:BNTexpansion` (line 433). -/
theorem copySum_conj (P : SectorDecomposition α)
    (A : (p : Σ j, Fin (P.copies j)) → MPTensor α (Fin (P.basisDim p.1)))
    (V : (p : Σ j, Fin (P.copies j)) → GL (Fin (P.basisDim p.1)) ℂ) (i : α) :
    copySum P (fun p i ↦ (↑(V p)⁻¹ : Matrix _ _ ℂ) * A p i * (V p : Matrix _ _ ℂ)) i =
      (↑(copyDiagonalGL P V)⁻¹ : Matrix _ _ ℂ) * copySum P A i *
        (copyDiagonalGL P V : Matrix _ _ ℂ) := by
  rw [coe_copyDiagonalGL_inv, coe_copyDiagonalGL, copySum, copySum, copyDiagonal_mul,
    copyDiagonal_mul]
  congr 1
  funext p
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **The phases absorbed into the weights.** The direct sum `⊕_j ⊕_q μ_{j,q} ζ_{j,q} B_j` of
the basis tensors scaled by `ζ_{j,q}` is the tensor of the sector decomposition with weights
`μ_{j,q} ζ_{j,q}`. Source: arXiv:1708.00362v2, `def:BNT` (line 424) and `eq:BNTexpansion`
(line 433). -/
theorem copySum_smul_basis (P : SectorDecomposition α) (ζ : (Σ j, Fin (P.copies j)) → ℂ)
    (hζ : ∀ p, ζ p ≠ 0) :
    copySum P (fun p i ↦ ζ p • P.basis p.1 i) = (mulWeights P ζ hζ).toTensor := by
  funext i
  change copyDiagonal P (fun p ↦ P.weight p.1 p.2 • ζ p • P.basis p.1 i) =
    copyDiagonal P fun p ↦ (P.weight p.1 p.2 * ζ p) • P.basis p.1 i
  simp only [smul_smul]

end CopySum

section Covariance

variable {D : ℕ}

/-- The inverse of a gauge transform: `(V⁻¹ X V)⁻¹ = V⁻¹ X⁻¹ V`. -/
theorem conj_inv (V X : GL (Fin D) ℂ) : (V⁻¹ * X * V)⁻¹ = V⁻¹ * X⁻¹ * V := by
  simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]

/-- A physical action commutes with a gauge, and a gauge cancels from an identity:
`Σ_k c_k G B_k G⁻¹ = G M G⁻¹` if and only if `Σ_k c_k B_k = M`. -/
theorem sum_smul_gauge_eq_gauge_iff {ι : Type*} [Fintype ι] (G : GL (Fin D) ℂ)
    (c : ι → ℂ) (B : ι → Matrix (Fin D) (Fin D) ℂ) (M : Matrix (Fin D) (Fin D) ℂ) :
    ∑ k, c k • ((G : Matrix _ _ ℂ) * B k * (↑G⁻¹ : Matrix _ _ ℂ)) =
        (G : Matrix _ _ ℂ) * M * (↑G⁻¹ : Matrix _ _ ℂ) ↔ ∑ k, c k • B k = M := by
  have hs : ∑ k, c k • ((G : Matrix _ _ ℂ) * B k * (↑G⁻¹ : Matrix _ _ ℂ)) =
      (G : Matrix _ _ ℂ) * (∑ k, c k • B k) * (↑G⁻¹ : Matrix _ _ ℂ) := by
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hs]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h' := congrArg (fun Y ↦ (↑G⁻¹ : Matrix _ _ ℂ) * Y * (G : Matrix _ _ ℂ)) h
  simpa only [Matrix.mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, Matrix.mul_one] using h'

variable [Fintype α]

/-- **A right transformation law is covariant under a phase and a gauge.** If
`Σ_{i'} 𝓡_{i i'} B^{i'} = B^i X`, then `A = ζ V⁻¹ B V` satisfies
`Σ_{i'} 𝓡_{i i'} A^{i'} = A^i (V⁻¹ X V)`. Source: arXiv:1708.00362v2, `def:BNT` (line 424) and
`eq:BLRTGroupransformation` (line 851). -/
theorem sum_smul_phase_conj_eq_mul (R : Matrix α α ℂ) (B : MPTensor α (Fin D))
    (X : Matrix (Fin D) (Fin D) ℂ) (V : GL (Fin D) ℂ) (ζ : ℂ)
    (h : ∀ i, ∑ i', R i i' • B i' = B i * X) (i : α) :
    ∑ i', R i i' • (ζ • ((↑V⁻¹ : Matrix _ _ ℂ) * B i' * (V : Matrix _ _ ℂ))) =
      ζ • ((↑V⁻¹ : Matrix _ _ ℂ) * B i * (V : Matrix _ _ ℂ)) *
        ((↑V⁻¹ : Matrix _ _ ℂ) * X * (V : Matrix _ _ ℂ)) := by
  have hs : ∑ i', R i i' • (ζ • ((↑V⁻¹ : Matrix _ _ ℂ) * B i' * (V : Matrix _ _ ℂ))) =
      ζ • ((↑V⁻¹ : Matrix _ _ ℂ) * (∑ i', R i i' • B i') * (V : Matrix _ _ ℂ)) := by
    simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul,
      smul_comm (R i _) ζ]
  rw [hs, h i, Matrix.smul_mul]
  simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left]

/-- **A left transformation law is covariant under a phase and a gauge.** If
`Σ_{i'} 𝓛_{i i'} B^{i'} = Y B^i`, then `A = ζ V⁻¹ B V` satisfies
`Σ_{i'} 𝓛_{i i'} A^{i'} = (V⁻¹ Y V) A^i`. Source: arXiv:1708.00362v2, `def:BNT` (line 424) and
`eq:BLRTGroupransformation` (line 851). -/
theorem sum_smul_phase_conj_eq_mul_left (L : Matrix α α ℂ) (B : MPTensor α (Fin D))
    (Y : Matrix (Fin D) (Fin D) ℂ) (V : GL (Fin D) ℂ) (ζ : ℂ)
    (h : ∀ i, ∑ i', L i i' • B i' = Y * B i) (i : α) :
    ∑ i', L i i' • (ζ • ((↑V⁻¹ : Matrix _ _ ℂ) * B i' * (V : Matrix _ _ ℂ))) =
      ((↑V⁻¹ : Matrix _ _ ℂ) * Y * (V : Matrix _ _ ℂ)) *
        (ζ • ((↑V⁻¹ : Matrix _ _ ℂ) * B i * (V : Matrix _ _ ℂ))) := by
  have hs : ∑ i', L i i' • (ζ • ((↑V⁻¹ : Matrix _ _ ℂ) * B i' * (V : Matrix _ _ ℂ))) =
      ζ • ((↑V⁻¹ : Matrix _ _ ℂ) * (∑ i', L i i' • B i') * (V : Matrix _ _ ℂ)) := by
    simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul,
      smul_comm (L i _) ζ]
  rw [hs, h i, Matrix.mul_smul]
  simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left]

end Covariance

section Expansion

variable [Fintype α] {P : SectorDecomposition α}
  {A : (p : Σ j, Fin (P.copies j)) → MPTensor α (Fin (P.basisDim p.1))}

/-- **A canonical form written in a basis of normal tensors**,
`A^i = ⊕_j ⊕_q μ_{j,q} A_{j,q}^i` with `A_{j,q} = e^{iφ_{j,q}} V_{j,q}⁻¹ B_j V_{j,q}`: the
expansion `eq:BNTexpansion` of arXiv:1708.00362v2 (line 433) of the tensor `copySum P A` in the
basis of normal tensors `B_j` of `P` (`def:BNT`, line 424). -/
structure IsBNTExpansion (P : SectorDecomposition α)
    (A : (p : Σ j, Fin (P.copies j)) → MPTensor α (Fin (P.basisDim p.1))) : Prop where
  /-- There is a basis tensor: the canonical form has at least one block (the library's
  convention, `MPSTensor.IsBNTSectorPresentation`). -/
  basisCount_pos : 0 < P.basisCount
  /-- The basis tensors are a basis of normal tensors of the copies (`def:BNT`, line 424). -/
  isBNT : IsBNT A P.basis
  /-- The copy `(j, q)` is a phase and gauge transform of the basis tensor `B_j`
  (`eq:BNTexpansion`, line 433). -/
  isPhaseGaugeOf : ∀ p, IsPhaseGaugeOf (A p) (P.basis p.1)

/-- **A canonical form written in a left-canonical basis of normal tensors**: the expansion
`eq:BNTexpansion` of arXiv:1708.00362v2 (line 433), with the basis tensors `B_j` in the gauge of
`eq:BsBlockStructure` (lines 840–845), where they are taken in canonical form II. -/
structure IsLeftCanonicalBNTExpansion (P : SectorDecomposition α)
    (A : (p : Σ j, Fin (P.copies j)) → MPTensor α (Fin (P.basisDim p.1))) : Prop
    extends IsBNTExpansion P A where
  /-- The basis tensors are left-canonical, `Σ_i (B_j^i)† B_j^i = 1`: the trace preservation of
  canonical form II (`def:CFII`, line 403) in which `eq:BsBlockStructure` takes them. -/
  basis_left_canonical : ∀ j, IsLeftCanonical (P.basis j)

namespace IsBNTExpansion

/-- **The gauges and phases of a canonical form.** Every copy is
`A_{j,q} = ζ_{j,q} V_{j,q}⁻¹ B_j V_{j,q}` with an invertible `V_{j,q}` and `|ζ_{j,q}| = 1`.
Source: arXiv:1708.00362v2, `def:BNT` (line 424) and `eq:BNTexpansion` (line 433). -/
theorem exists_gauge_phase (h : IsBNTExpansion P A) :
    ∃ (V : (p : Σ j, Fin (P.copies j)) → GL (Fin (P.basisDim p.1)) ℂ)
      (ζ : (Σ j, Fin (P.copies j)) → ℂ), (∀ p, ζ p * star (ζ p) = 1) ∧
      ∀ p i, A p i =
        ζ p • ((↑(V p)⁻¹ : Matrix _ _ ℂ) * P.basis p.1 i * (V p : Matrix _ _ ℂ)) := by
  choose hdim X ζ hζ hX using h.isPhaseGaugeOf
  refine ⟨fun p ↦ (X p)⁻¹, ζ, hζ, fun p i ↦ ?_⟩
  simp only [hX p i, cast_eq, inv_inv]

/-- **A gauge of the basis tensors keeps the expansion.** If `B'_j = G_j B_j G_j⁻¹` are normal,
the `B'_j` are a basis of normal tensors of the same copies, and every copy is a phase and gauge
transform of its `B'_j`. Source: arXiv:1708.00362v2, `def:BNT` (line 424) and
`eq:BNTexpansion` (line 433). -/
theorem withBasis_of_gaugeEquiv (h : IsBNTExpansion P A)
    (B' : (j : Fin P.basisCount) → MPTensor α (Fin (P.basisDim j)))
    (hB' : ∀ j, IsNormalTensor (B' j)) (hG : ∀ j, GaugeEquiv (P.basis j) (B' j)) :
    IsBNTExpansion (MPS.withBasis P B') A := by
  have hU : ∀ j, UnitGaugePhaseEquiv (P.basis j) (B' j) := fun j ↦ by
    obtain ⟨X, hX⟩ := hG j
    exact ⟨X, 1, by simp, fun i ↦ by rw [hX i, one_smul]⟩
  have hiff : ∀ p j, IsPhaseGaugeOf (A p) (B' j) ↔ IsPhaseGaugeOf (A p) (P.basis j) :=
    fun p j ↦ ⟨fun h' ↦ h'.trans rfl (unitGaugePhaseEquiv_symm (hU j)),
      fun h' ↦ h'.trans rfl (hU j)⟩
  refine ⟨h.basisCount_pos, ⟨hB', fun p ↦ ?_⟩, fun p ↦ (hiff p p.1).2 (h.isPhaseGaugeOf p)⟩
  obtain ⟨j, hj, huniq⟩ := h.isBNT.existsUnique p
  exact ⟨j, (hiff p j).2 hj, fun j' hj' ↦ huniq j' ((hiff p j').1 hj')⟩

/-- **Every canonical form has a left-canonical basis.** The basis tensors of a canonical form
written in a basis of normal tensors can be gauged, `B'_j = G_j B_j G_j⁻¹`, to left-canonical
normal tensors, with the same copies: canonical form II for the basis (`def:CFII`, line 403),
reached by the trace-preserving Perron gauge of a normal tensor
(`MPTensor.IsNormalTensor.exists_tpGauge`). Source: arXiv:1708.00362v2, `def:CFII` (line 403),
`prop:wlogCF` (line 410), `def:BNT` (line 424) and `eq:BNTexpansion` (line 433). -/
theorem exists_leftCanonical (h : IsBNTExpansion P A) :
    ∃ (B' : (j : Fin P.basisCount) → MPTensor α (Fin (P.basisDim j))),
      (∀ j, GaugeEquiv (P.basis j) (B' j)) ∧
        IsLeftCanonicalBNTExpansion (MPS.withBasis P B') A := by
  choose σ _ _ hLC hG hPrim hIrr using fun j ↦ (h.isBNT.basis_normal j).exists_tpGauge
  have hN : ∀ j, IsNormalTensor (Kraus.tpGauge (P.basis j) (σ j)) := fun j ↦
    have : NeZero (P.basisDim j) := ⟨(h.isBNT.basis_normal j).bondDim_ne_zero⟩
    isNormalTensor_of_isIrreducibleFamily_leftCanonical _ (hIrr j) (hPrim j) (hLC j)
  exact ⟨fun j ↦ Kraus.tpGauge (P.basis j) (σ j), hG,
    { toIsBNTExpansion := h.withBasis_of_gaugeEquiv _ hN hG
      basis_left_canonical := hLC }⟩

end IsBNTExpansion

omit [Fintype α] in
/-- `copySum` does not involve the basis tensors: over `withBasis P B'` it has the matrix product
vectors of `copySum` over `P` (arXiv:1708.00362v2, `eq:BNTexpansion`, line 433). -/
theorem copySum_withBasis (P : SectorDecomposition α)
    (B' : (j : Fin P.basisCount) → MPTensor α (Fin (P.basisDim j)))
    (A : (p : Σ j, Fin (P.copies j)) → MPTensor α (Fin (P.basisDim p.1))) (N : ℕ)
    (σ : Fin N → α) : mpv (copySum (withBasis P B') A) σ = mpv (copySum P A) σ :=
  rfl

namespace IsLeftCanonicalBNTExpansion

/-- **The basis tensors of a canonical form with gauges form a left-canonical presentation.**
The uniqueness of `def:BNT` (arXiv:1708.00362v2, line 424) gives the eventual linear independence
of TNLean's presentation (`LGT.MPS.IsBNT.exists_eventually_linearIndependent`). -/
theorem isLeftCanonicalBNTPresentation (h : IsLeftCanonicalBNTExpansion P A) :
    IsLeftCanonicalBNTPresentation P where
  basisCount_pos := h.basisCount_pos
  sameMPV₂Pos := fun _ _ _ ↦ rfl
  basis_normal := h.isBNT.basis_normal
  eventually_li := h.isBNT.exists_eventually_linearIndependent fun j ↦
    ⟨⟨j, ⟨0, P.copies_pos j⟩⟩, h.isPhaseGaugeOf _⟩
  basis_left_canonical := h.basis_left_canonical

/-- **Reduction of a canonical form with gauges to the left-canonical presentation.** For a
canonical form `A = ⊕_j ⊕_q μ_{j,q} e^{iφ_{j,q}} V_{j,q}⁻¹ B_j V_{j,q}` there are phases
`ζ_{j,q} = e^{iφ_{j,q}}` and gauges `V_{j,q}` such that the sector decomposition `P'` with the
basis tensors `B_j` and the weights `μ_{j,q} ζ_{j,q}` is a left-canonical presentation and the
block-diagonal gauge `W = ⊕_j ⊕_q V_{j,q}` conjugates its tensor into `A`:
`A^i = W⁻¹ B'^i W`. Source: arXiv:1708.00362v2, `def:BNT` (line 424), `eq:BNTexpansion`
(line 433) and `eq:BsBlockStructure` (lines 840–845). -/
theorem exists_reduction (h : IsLeftCanonicalBNTExpansion P A) :
    ∃ (V : (p : Σ j, Fin (P.copies j)) → GL (Fin (P.basisDim p.1)) ℂ)
      (ζ : (Σ j, Fin (P.copies j)) → ℂ) (hζ : ∀ p, ζ p ≠ 0), (∀ p, ζ p * star (ζ p) = 1) ∧
      (∀ p i, A p i =
        ζ p • ((↑(V p)⁻¹ : Matrix _ _ ℂ) * P.basis p.1 i * (V p : Matrix _ _ ℂ))) ∧
      IsLeftCanonicalBNTPresentation (mulWeights P ζ hζ) ∧
      ∀ i, copySum P A i = (↑(copyDiagonalGL P V)⁻¹ : Matrix _ _ ℂ) *
        copySum P (fun p i ↦ ζ p • P.basis p.1 i) i * (copyDiagonalGL P V : Matrix _ _ ℂ) := by
  obtain ⟨V, ζ, hζ, hA⟩ := h.exists_gauge_phase
  have hne : ∀ p, ζ p ≠ 0 := fun p hp ↦ by simpa [hp] using hζ p
  have hP := h.isLeftCanonicalBNTPresentation
  refine ⟨V, ζ, hne, hζ, hA, ?_, fun i ↦ ?_⟩
  · exact
      { basisCount_pos := hP.basisCount_pos
        sameMPV₂Pos := fun _ _ _ ↦ rfl
        basis_normal := hP.basis_normal
        eventually_li := hP.eventually_li
        basis_left_canonical := hP.basis_left_canonical }
  · rw [← copySum_conj]
    refine congrArg (copySum P · i) (funext fun p ↦ funext fun i ↦ ?_)
    rw [hA p i, Matrix.mul_smul, Matrix.smul_mul]

/-- **The matrix product vectors of a canonical form with gauges** are those of a left-canonical
presentation with the same basis tensors and multiplicities, the weights multiplied by the
phases of the copies. Source: arXiv:1708.00362v2, `eq:BNTexpansion` and the expansion of the
matrix product vector below it (lines 433–437). -/
theorem exists_presentation_mpv_eq (h : IsLeftCanonicalBNTExpansion P A) :
    ∃ (ζ : (Σ j, Fin (P.copies j)) → ℂ) (hζ : ∀ p, ζ p ≠ 0),
      IsLeftCanonicalBNTPresentation (mulWeights P ζ hζ) ∧
      ∀ (N : ℕ) (σ : Fin N → α), mpv (copySum P A) σ = mpv (mulWeights P ζ hζ).toTensor σ := by
  obtain ⟨V, ζ, hne, -, -, hP, hconj⟩ := h.exists_reduction
  refine ⟨ζ, hne, hP, fun N σ ↦ ?_⟩
  rw [← copySum_smul_basis P ζ hne, mpv_eq_pow_mul_of_gaugePhase _ (copySum P A)
    (copyDiagonalGL P V)⁻¹ 1 (fun i ↦ by rw [hconj i, one_smul, inv_inv]) N σ, one_pow,
    one_mul]
  rfl

end IsLeftCanonicalBNTExpansion

/-- **The matrix product vectors of a canonical form in any basis of normal tensors** are those
of a left-canonical presentation whose basis tensors are gauges `B'_j = G_j B_j G_j⁻¹` of the
basis tensors `B_j`, with the same multiplicities and the weights multiplied by the phases of
the copies. Source: arXiv:1708.00362v2, `def:CFII` (line 403), `def:BNT` (line 424) and
`eq:BNTexpansion` with the expansion of the matrix product vector below it (lines 433–437). -/
theorem IsBNTExpansion.exists_presentation_mpv_eq (h : IsBNTExpansion P A) :
    ∃ (B' : (j : Fin P.basisCount) → MPTensor α (Fin (P.basisDim j)))
      (ζ : (Σ j, Fin (P.copies j)) → ℂ) (hζ : ∀ p, ζ p ≠ 0),
      (∀ j, GaugeEquiv (P.basis j) (B' j)) ∧
      IsLeftCanonicalBNTPresentation (mulWeights (withBasis P B') ζ hζ) ∧
      ∀ (N : ℕ) (σ : Fin N → α),
        mpv (copySum P A) σ = mpv (mulWeights (withBasis P B') ζ hζ).toTensor σ := by
  obtain ⟨B', hG, hE⟩ := h.exists_leftCanonical
  obtain ⟨ζ, hζ, hP, hmpv⟩ := hE.exists_presentation_mpv_eq
  exact ⟨B', ζ, hζ, hG, hP, fun N σ ↦ (copySum_withBasis P B' A N σ).symm.trans (hmpv N σ)⟩

/-- **The left-canonical presentation is a canonical form with all `V_{j,q} = 1`.** Source:
arXiv:1708.00362v2, `eq:BNTexpansion` (line 433) and `eq:BsBlockStructure` (lines 840–845). -/
theorem isLeftCanonicalBNTExpansion_copyTensor
    (h : IsLeftCanonicalBNTPresentation P) : IsLeftCanonicalBNTExpansion P (copyTensor P) where
  basisCount_pos := h.basisCount_pos
  basis_left_canonical := h.basis_left_canonical
  isBNT := (hasBNTSectorData_iff_isBNT P h.basis_normal).1 h.eventually_li
  isPhaseGaugeOf _ := isPhaseGaugeOf_self _

end Expansion

end MPS

end LGT
