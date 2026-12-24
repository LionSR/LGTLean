/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.BNTExpansion
import LGTLean.States.PureGaugeSymmetry
import TNLean.MPS.CanonicalForm.BlockSeparation.PostBlockedRepresentativeSpan

/-!
# Matrix product states of a gauge field in canonical form with a local symmetry

Let `B = ⊕_j ⊕_q μ_{j,q} B_j` be a tensor in canonical form, presented by a basis of normal
tensors `B_j` with nonzero weights (`eq:BsBlockStructure`). If `𝓡(g)` on one site and `𝓛(g)` on
the next fix the matrix product vectors of `B` for every length, then every block transforms
by its own virtual action:

* `Σ_{i'} 𝓡(g)_{i i'} B_j^{i'} = B_j^i X_j(g)` and `Σ_{i'} 𝓛(g)_{i i'} B_j^{i'} = X_j(g)⁻¹ B_j^i`,

and hence `𝓡(g) · B = B X(g)` and `𝓛(g) · B = X(g)⁻¹ B` with `X(g) = ⊕_j ⊕_q X_j(g)`
(`eq:XStruct1`, `copyBlockDiagonal`). Each `X_j` is a projective representation with the
multiplier of `𝓡`, so `X` is one too, and all are unitary when `𝓡(g)` is unitary.

The proof has two steps. First, the two-site identity `eq:RLB` holds block by block:
`(𝓡 · B_j)^i (𝓛 · B_j)^k = B_j^i B_j^k` for every `j`. This is the separation argument of
`lem:BAAAA_CFequ` with the pair of sites as the marked slot: the invariance at length `n + 2`
gives `Σ_j c_j(n + 2) tr(Δ_j B_j^w) = 0` for all words `w` of length `n`, with
`c_j(N) = Σ_q μ_{j,q}^N`; the word tuples `(B_j^w)_j` span `⊕_j M_{D_j}` for large `n`, and
`c_j(n + 2) ≠ 0` for some large `n`. Second, the normal case
(`LGT.MPS.exists_projective_of_twist_mul_twist_eq`) splits each two-site identity.

The source's proof of `thm:InvFieldTensor` instead applies Theorem 1 to the blocked tensor `BB`
("`BB` is in CF if `B` is in CF", line 1697), passes to the reversed pair `𝓛 ⊗ 𝓡` and invokes
`thm:GlobalSymmUnitary`, which is false as printed
(`docs/paper-gaps/kmzc17_global_symmetry_q_blocks.tex`), and then removes a block permutation
`Π` (line 1761). Here no permutation arises: the two-site identity is separated block by block
before any splitting, and the blocked tensors `B_jB_j` are never required to form a basis of
normal tensors. So the blocks are not permuted, also when some of them have equal weights: the
source's claim that `Π` is trivial is correct for the local symmetry.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, `eq:BsBlockStructure`
(lines 840–845), Lemma `thm:InvFieldTensor` (line 1665, proof at lines 1696–1834), Theorem
`thm:OnlyFieldGaugeGroup` (line 848, `eq:XStruct1` at line 870, proof at lines 1838–1892) and
Lemma `lem:BAAAA_CFequ` (line 1367, proof at lines 1400–1443).

The canonical form is taken in two ways. The theorems on `P.toTensor` take TNLean's
presentation `IsLeftCanonicalBNTPresentation`, which is the source's `eq:BsBlockStructure`
`B = ⊕_j ⊕_q μ_{j,q} B_j`: its eventual linear independence of the vectors `ψ^N_{B_j}` is the
uniqueness of the basis element in `def:BNT` (line 424),
`LGT.MPS.isLeftCanonicalBNTPresentation_iff`.
The theorems in the namespace `LGT.MPS.IsLeftCanonicalBNTExpansion` take the general expansion
`eq:BNTexpansion` (line 433), `A = ⊕_j ⊕_q μ_{j,q} A_{j,q}` with copies
`A_{j,q} = e^{iφ_{j,q}} V_{j,q}⁻¹ B_j V_{j,q}`, and are derived from the former by the reduction
`LGT.MPS.IsLeftCanonicalBNTExpansion.exists_reduction`: the gauge `⊕_j ⊕_q V_{j,q}` conjugates `A`
into the presentation with weights `μ_{j,q} e^{iφ_{j,q}}`. The virtual matrix of `A` is then
`X = ⊕_j ⊕_q V_{j,q}⁻¹ X_j V_{j,q}`, a projective representation similar to the unitary
`⊕_j ⊕_q X_j`; it is unitary when the `V_{j,q}` are, which is not shown here from canonical form
II of the copies (see `LGTLean/States/BNTExpansionUnitary.lean`). In both, the basis
tensors are left-canonical, `Σ_i (B_j^i)† B_j^i = 1`: the trace preservation of canonical
form II in which `eq:BsBlockStructure` takes them; the positive fixed point of canonical
form II is not used. The weights are nonzero and there is a basis tensor, the library's
conventions. See `docs/paper-gaps/kmzc17_gauge_symmetry_normal.tex`.

The hypotheses are otherwise weaker than the source's: the invariance is required with `𝓡` on
the first site and `𝓛` on the second only; the representation property and unitarity are used
only for the multiplier and the unitarity of `X`.

`copyBlockDiagonal` and its lemmas mention no gauge theory; they belong in TNLean next to
`SectorDecomposition.toTensor`, with `LGT.MPS.copyDiagonal`.

## Main results

* `LGT.MPS.basis_twist_mul_twist_eq_of_pair_invariant` — `eq:RLB` for every block.
* `LGT.MPS.toTensor_exists_gl_of_pair_invariant` — Lemma `thm:InvFieldTensor` for a canonical
  form, with `X = ⊕_j ⊕_q X_j`.
* `LGT.MPS.toTensor_exists_projective_of_gauge_invariant` — Theorem `thm:OnlyFieldGaugeGroup`
  for a canonical form.
* `LGT.MPS.toTensor_exists_unitary_projectiveRepresentation_of_gauge_invariant` — the same with
  unitary representations: `X_j` and `X = ⊕_j ⊕_q X_j` unitary projective representations with
  the multiplier of `𝓡`.
* `LGT.MPS.basis_exists_projective_of_gauge_invariant`,
  `LGT.MPS.basis_exists_unitary_projectiveRepresentation_of_gauge_invariant` — the block-by-block
  statements.
* `LGT.MPS.IsLeftCanonicalBNTExpansion.copySum_exists_gl_of_pair_invariant`,
  `LGT.MPS.IsLeftCanonicalBNTExpansion.copySum_exists_projective_of_gauge_invariant` and the
  unitary form `copySum_exists_unitary_projectiveRepresentation_of_gauge_invariant` — the same
  for a canonical form with gauges `V_{j,q}`, with `X = ⊕_j ⊕_q V_{j,q}⁻¹ X_j V_{j,q}`, and the
  block-by-block statements in the same namespace.
-/

open Matrix

namespace LGT

namespace MPS

open MPTensor MPSTensor

section Trace

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The trace of a two-site product with `𝓡` on the first site and `𝓛` on the second, against a
matrix `W`, expanded in the letters. -/
theorem trace_twist_mul_twist_mul (B : α → Matrix β β ℂ) (R L : Matrix α α ℂ) (i k : α)
    (W : Matrix β β ℂ) :
    trace ((∑ j, R i j • B j) * (∑ l, L k l • B l) * W) =
      ∑ j, ∑ l, R i j * L k l * trace (B j * B l * W) := by
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end Trace

variable {α : Type*} [Fintype α] {P : SectorDecomposition α}

/-- **The two-site identity `eq:RLB` for every block.** If `𝓡` on the first site and `𝓛` on the
second fix the matrix product vector of a canonical form `B = ⊕_j ⊕_q μ_{j,q} B_j` on the chain
of `n + 2` sites for every `n`, then `(𝓡 · B_j)^i (𝓛 · B_j)^k = B_j^i B_j^k` for every block `j`.
The proof is the separation argument of `lem:BAAAA_CFequ` (lines 1400–1443) with the two sites
as the marked slot. Source: arXiv:1708.00362v2, `eq:RLB` (line 1698). -/
theorem basis_twist_mul_twist_eq_of_pair_invariant (hCF : IsLeftCanonicalBNTPresentation P)
    (R L : Matrix α α ℂ)
    (h : ∀ (n : ℕ) (i k : α) (w : Fin n → α),
      ∑ j, ∑ l, R i j * L k l * mpv P.toTensor (Fin.cons j (Fin.cons l w)) =
        mpv P.toTensor (Fin.cons i (Fin.cons k w)))
    (b : Fin P.basisCount) (i k : α) :
    (∑ j, R i j • P.basis b j) * (∑ l, L k l • P.basis b l) = P.basis b i * P.basis b k := by
  classical
  obtain ⟨L₀, hSpan⟩ := hCF.eventuallyRepresentativeWordTupleSpan
  obtain ⟨M, hM, hcoeff⟩ : ∃ M ≥ L₀ + 2, P.coeff M b ≠ 0 := by
    have := P.coeff_not_eventually_zero b
    rw [Filter.not_eventually] at this
    exact Filter.frequently_atTop.mp this (L₀ + 2)
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 + 1 := ⟨M - 2, by omega⟩
  let Δ : (j : Fin P.basisCount) → Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ :=
    fun j ↦ P.coeff (n + 1 + 1) j •
      ((∑ j', R i j' • P.basis j j') * (∑ l, L k l • P.basis j l) - P.basis j i * P.basis j k)
  have hΔ := block_matrices_eq_zero_of_wordTupleSpanTop_trace P.basis (hSpan n (by omega)) Δ
    (fun w ↦ ?_) b
  · exact sub_eq_zero.mp ((smul_eq_zero.mp hΔ).resolve_left hcoeff)
  have hw := h n i k w
  simp only [P.mpv_toTensor_eq_sum_coeff] at hw
  simp only [mpv_eq, coeff_eq, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
    Kraus.evalWord_cons] at hw
  simp only [Δ, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.sub_mul,
    Matrix.trace_sub, mul_sub, Finset.sum_sub_distrib, trace_twist_mul_twist_mul]
  rw [sub_eq_zero]
  simp only [Matrix.mul_assoc]
  refine Eq.trans ?_ hw
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Lemma `thm:InvFieldTensor` for a canonical form, block by block.** If `𝓡 ⊗ 𝓛` on two
neighbouring sites fixes the matrix product vectors of a canonical form, then every block
satisfies `𝓡 · B_j = B_j X_j` and `𝓛 · B_j = X_j⁻¹ B_j` for an invertible `X_j`. Source:
arXiv:1708.00362v2, `thm:InvFieldTensor`, line 1665. -/
theorem basis_exists_gl_of_pair_invariant (hCF : IsLeftCanonicalBNTPresentation P)
    (R L : Matrix α α ℂ)
    (h : ∀ (n : ℕ) (i k : α) (w : Fin n → α),
      ∑ j, ∑ l, R i j * L k l * mpv P.toTensor (Fin.cons j (Fin.cons l w)) =
        mpv P.toTensor (Fin.cons i (Fin.cons k w)))
    (b : Fin P.basisCount) :
    ∃ X : GL (Fin (P.basisDim b)) ℂ, (∀ i, ∑ j, R i j • P.basis b j = P.basis b i * X) ∧
      ∀ i, ∑ j, L i j • P.basis b j = (↑X⁻¹ : Matrix _ _ ℂ) * P.basis b i := by
  obtain ⟨p, hp, hInj⟩ := hCF.exists_common_basis_isNBlkInjective
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact exists_gl_of_mul_eq_mul (hInj b)
    (basis_twist_mul_twist_eq_of_pair_invariant hCF R L h b)

/-- **Theorem `thm:OnlyFieldGaugeGroup` for a canonical form, block by block.** If `𝓡` has
multiplier `γ` and `𝓡(g) ⊗ 𝓛(g)` on two neighbouring sites fixes the matrix product vectors of a
canonical form for every `g`, then every block transforms by a projective representation `X_j`
with multiplier `γ`. Source: arXiv:1708.00362v2, `thm:OnlyFieldGaugeGroup`, line 848, and the
multiplier computation at lines 1859–1891. -/
theorem basis_exists_projective_of_gauge_invariant (hCF : IsLeftCanonicalBNTPresentation P)
    {G : Type*} [Group G] (γ : G × G → ℂ)
    (R L : G → Matrix α α ℂ) (hR : ∀ g h, R g * R h = γ (g, h) • R (g * h))
    (hsym : ∀ (g : G) (n : ℕ) (i k : α) (w : Fin n → α),
      ∑ j, ∑ l, R g i j * L g k l * mpv P.toTensor (Fin.cons j (Fin.cons l w)) =
        mpv P.toTensor (Fin.cons i (Fin.cons k w))) :
    ∃ X : (b : Fin P.basisCount) → G → GL (Fin (P.basisDim b)) ℂ,
      (∀ b g i, ∑ j, R g i j • P.basis b j = P.basis b i * X b g) ∧
      (∀ b g i, ∑ j, L g i j • P.basis b j = (↑(X b g)⁻¹ : Matrix _ _ ℂ) * P.basis b i) ∧
      ∀ b g h, (X b g : Matrix (Fin (P.basisDim b)) (Fin (P.basisDim b)) ℂ) * X b h =
        γ (g, h) • (X b (g * h) : Matrix (Fin (P.basisDim b)) (Fin (P.basisDim b)) ℂ) := by
  obtain ⟨p, hp, hInj⟩ := hCF.exists_common_basis_isNBlkInjective
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  choose X hXR hXL hX using fun b ↦ exists_projective_of_twist_mul_twist_eq γ R L hR (hInj b)
    fun g ↦ basis_twist_mul_twist_eq_of_pair_invariant hCF (R g) (L g) (hsym g) b
  exact ⟨X, hXR, hXL, hX⟩

/-- **Theorem `thm:OnlyFieldGaugeGroup` for a canonical form, block by block, with
unitarity.** For a unitary projective representation `𝓡` with multiplier `γ`, every block
transforms by a unitary projective representation `X_j` with multiplier `γ`; unitarity comes
from the left-canonical form of `B_j` (canonical form II, `def:CFII`, line 404). Source:
arXiv:1708.00362v2, `thm:OnlyFieldGaugeGroup`, line 848. -/
theorem basis_exists_unitary_projectiveRepresentation_of_gauge_invariant [DecidableEq α]
    (hCF : IsLeftCanonicalBNTPresentation P) {G : Type} [Group G] (γ : ScalarCocycle G)
    (R L : G → Matrix α α ℂ) (hR : ∀ g h, R g * R h = (γ (g, h) : ℂ) • R (g * h))
    (hRu : ∀ g, R g ∈ Matrix.unitaryGroup α ℂ)
    (hsym : ∀ (g : G) (n : ℕ) (i k : α) (w : Fin n → α),
      ∑ j, ∑ l, R g i j * L g k l * mpv P.toTensor (Fin.cons j (Fin.cons l w)) =
        mpv P.toTensor (Fin.cons i (Fin.cons k w))) :
    ∃ X : (b : Fin P.basisCount) → ProjectiveRepresentation (D := P.basisDim b) γ,
      (∀ b g i, ∑ j, R g i j • P.basis b j = P.basis b i * ((X b).X g : Matrix _ _ ℂ)) ∧
      (∀ b g i, ∑ j, L g i j • P.basis b j = (↑((X b).X g)⁻¹ : Matrix _ _ ℂ) * P.basis b i) ∧
      ∀ b g, ((X b).X g : Matrix _ _ ℂ) ∈ Matrix.unitaryGroup (Fin (P.basisDim b)) ℂ := by
  obtain ⟨p, hp, hInj⟩ := hCF.exists_common_basis_isNBlkInjective
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hTP : ∀ b, ∑ i, (P.basis b i)ᴴ * P.basis b i = (1 : ℂ) • 1 := fun b ↦ by
    rw [one_smul]; exact hCF.basis_left_canonical b
  choose X hXR hXL hX using fun b ↦
    exists_unitary_projectiveRepresentation_of_twist_mul_twist_eq γ R L hR hRu (hInj b)
      one_ne_zero (hTP b)
      fun g ↦ basis_twist_mul_twist_eq_of_pair_invariant hCF (R g) (L g) (hsym g) b
  exact ⟨X, hXR, hXL, hX⟩

section Assembled

/-- **The virtual matrix `⊕_j ⊕_q Y_j`** with the block structure of `P.toTensor`
(`eq:XStruct1`): the matrix `Y_j` is repeated on every copy `q` of the basis tensor `j`, the
matrix `copyDiagonal` of the copy matrices `Y_{j,q} = Y_j`. Source: arXiv:1708.00362v2,
`eq:XStruct1` (line 870). -/
noncomputable def copyBlockDiagonal (P : SectorDecomposition α)
    (Y : (j : Fin P.basisCount) → Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ) :
    Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ :=
  copyDiagonal P fun p ↦ Y p.1

omit [Fintype α] in
/-- `⊕_j ⊕_q Y_j` is multiplicative. -/
theorem copyBlockDiagonal_mul
    (Y Z : (j : Fin P.basisCount) → Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ) :
    copyBlockDiagonal P Y * copyBlockDiagonal P Z = copyBlockDiagonal P fun j ↦ Y j * Z j :=
  copyDiagonal_mul _ _

omit [Fintype α] in
/-- `⊕_j ⊕_q 1 = 1`. -/
theorem copyBlockDiagonal_one : copyBlockDiagonal P (fun _ ↦ 1) = 1 :=
  copyDiagonal_one

omit [Fintype α] in
/-- `⊕_j ⊕_q c Y_j = c (⊕_j ⊕_q Y_j)`. -/
theorem copyBlockDiagonal_smul (c : ℂ)
    (Y : (j : Fin P.basisCount) → Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ) :
    copyBlockDiagonal P (fun j ↦ c • Y j) = c • copyBlockDiagonal P Y :=
  copyDiagonal_smul c _

omit [Fintype α] in
/-- `(⊕_j ⊕_q Y_j)† = ⊕_j ⊕_q Y_j†`. -/
theorem copyBlockDiagonal_conjTranspose
    (Y : (j : Fin P.basisCount) → Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ) :
    (copyBlockDiagonal P Y)ᴴ = copyBlockDiagonal P fun j ↦ (Y j)ᴴ :=
  copyDiagonal_conjTranspose _

/-- The invertible matrix `⊕_j ⊕_q X_j` of invertible matrices `X_j`. -/
noncomputable def copyBlockDiagonalGL (P : SectorDecomposition α)
    (X : (j : Fin P.basisCount) → GL (Fin (P.basisDim j)) ℂ) : GL (Fin P.totalDim) ℂ where
  val := copyBlockDiagonal P fun j ↦ (X j : Matrix _ _ ℂ)
  inv := copyBlockDiagonal P fun j ↦ (↑(X j)⁻¹ : Matrix _ _ ℂ)
  val_inv := by simp only [copyBlockDiagonal_mul, Units.mul_inv, copyBlockDiagonal_one]
  inv_val := by simp only [copyBlockDiagonal_mul, Units.inv_mul, copyBlockDiagonal_one]

omit [Fintype α] in
/-- The matrix of `copyBlockDiagonalGL`. -/
@[simp] theorem coe_copyBlockDiagonalGL (X : (j : Fin P.basisCount) → GL (Fin (P.basisDim j)) ℂ) :
    (copyBlockDiagonalGL P X : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) =
      copyBlockDiagonal P fun j ↦ (X j : Matrix _ _ ℂ) :=
  rfl

omit [Fintype α] in
/-- The inverse of `copyBlockDiagonalGL`. -/
@[simp] theorem coe_copyBlockDiagonalGL_inv
    (X : (j : Fin P.basisCount) → GL (Fin (P.basisDim j)) ℂ) :
    (↑(copyBlockDiagonalGL P X)⁻¹ : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) =
      copyBlockDiagonal P fun j ↦ (↑(X j)⁻¹ : Matrix _ _ ℂ) :=
  rfl

/-- **Assembling the right transformation law.** If every basis tensor satisfies
`Σ_{i'} 𝓡_{i i'} B_j^{i'} = B_j^i Y_j`, then `Σ_{i'} 𝓡_{i i'} B^{i'} = B^i (⊕_j ⊕_q Y_j)`.
Source: arXiv:1708.00362v2, `eq:XStruct1` (line 870). -/
theorem sum_smul_toTensor_eq_mul_copyBlockDiagonal (R : Matrix α α ℂ)
    (Y : (j : Fin P.basisCount) → Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ)
    (h : ∀ j i, ∑ i', R i i' • P.basis j i' = P.basis j i * Y j) (i : α) :
    ∑ i', R i i' • P.toTensor i' = P.toTensor i * copyBlockDiagonal P Y :=
  sum_smul_copySum_eq_mul_copyDiagonal (A := copyTensor P) R _ (fun p ↦ h p.1) i

/-- **Assembling the left transformation law.** If every basis tensor satisfies
`Σ_{i'} 𝓛_{i i'} B_j^{i'} = Y_j B_j^i`, then `Σ_{i'} 𝓛_{i i'} B^{i'} = (⊕_j ⊕_q Y_j) B^i`.
Source: arXiv:1708.00362v2, `eq:XStruct1` (line 870). -/
theorem sum_smul_toTensor_eq_copyBlockDiagonal_mul (L : Matrix α α ℂ)
    (Y : (j : Fin P.basisCount) → Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ)
    (h : ∀ j i, ∑ i', L i i' • P.basis j i' = Y j * P.basis j i) (i : α) :
    ∑ i', L i i' • P.toTensor i' = copyBlockDiagonal P Y * P.toTensor i :=
  sum_smul_copySum_eq_copyDiagonal_mul (A := copyTensor P) L _ (fun p ↦ h p.1) i

end Assembled

section Theorem2

/-- **Lemma `thm:InvFieldTensor` for a canonical form.** If `𝓡 ⊗ 𝓛` on two neighbouring sites
fixes the matrix product vectors of a canonical form `B = ⊕_j ⊕_q μ_{j,q} B_j`, then
`𝓡 · B = B X` and `𝓛 · B = X⁻¹ B` with `X = ⊕_j ⊕_q X_j`, where `𝓡 · B_j = B_j X_j` and
`𝓛 · B_j = X_j⁻¹ B_j`. No unitarity is used. The source writes `X = ⊕_j ⊕_q x_j X_j` with
phases `x_j`; here they are absorbed into `X_j`. Source: arXiv:1708.00362v2,
`thm:InvFieldTensor`, line 1665, `eq:BLRTransformation`. -/
theorem toTensor_exists_gl_of_pair_invariant (hCF : IsLeftCanonicalBNTPresentation P)
    (R L : Matrix α α ℂ)
    (h : ∀ (n : ℕ) (i k : α) (w : Fin n → α),
      ∑ j, ∑ l, R i j * L k l * mpv P.toTensor (Fin.cons j (Fin.cons l w)) =
        mpv P.toTensor (Fin.cons i (Fin.cons k w))) :
    ∃ X : (b : Fin P.basisCount) → GL (Fin (P.basisDim b)) ℂ,
      (∀ b i, ∑ j, R i j • P.basis b j = P.basis b i * X b) ∧
      (∀ b i, ∑ j, L i j • P.basis b j = (↑(X b)⁻¹ : Matrix _ _ ℂ) * P.basis b i) ∧
      (∀ i, ∑ j, R i j • P.toTensor j = P.toTensor i * copyBlockDiagonalGL P X) ∧
      ∀ i, ∑ j, L i j • P.toTensor j =
        (↑(copyBlockDiagonalGL P X)⁻¹ : Matrix _ _ ℂ) * P.toTensor i := by
  choose X hXR hXL using basis_exists_gl_of_pair_invariant hCF R L h
  refine ⟨X, hXR, hXL, ?_, ?_⟩
  · rw [coe_copyBlockDiagonalGL]
    exact sum_smul_toTensor_eq_mul_copyBlockDiagonal R _ hXR
  · rw [coe_copyBlockDiagonalGL_inv]
    exact sum_smul_toTensor_eq_copyBlockDiagonal_mul L _ hXL

omit [Fintype α] in
/-- The multiplier law of `⊕_j ⊕_q X_j(g)` from the multiplier laws of the blocks. -/
theorem copyBlockDiagonalGL_mul {G : Type*} [Group G] (γ : G × G → ℂ)
    (X : (b : Fin P.basisCount) → G → GL (Fin (P.basisDim b)) ℂ)
    (hX : ∀ b g h, (X b g : Matrix (Fin (P.basisDim b)) (Fin (P.basisDim b)) ℂ) * X b h =
        γ (g, h) • (X b (g * h) : Matrix (Fin (P.basisDim b)) (Fin (P.basisDim b)) ℂ))
    (g h : G) :
    (copyBlockDiagonalGL P (fun b ↦ X b g) : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) *
        (copyBlockDiagonalGL P (fun b ↦ X b h) : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) =
      γ (g, h) •
        (copyBlockDiagonalGL P (fun b ↦ X b (g * h)) : Matrix _ _ ℂ) := by
  simp only [coe_copyBlockDiagonalGL, copyBlockDiagonal_mul, hX, copyBlockDiagonal_smul]

/-- **Theorem `thm:OnlyFieldGaugeGroup` for a canonical form.** Let `𝓡` have multiplier `γ`
and let `𝓡(g) ⊗ 𝓛(g)` on two neighbouring sites fix the matrix product vectors of a canonical
form `B = ⊕_j ⊕_q μ_{j,q} B_j` for every `g`. Then `𝓡(g) · B = B X(g)` and
`𝓛(g) · B = X(g)⁻¹ B` (`eq:BLRTGroupransformation`) with `X(g) = ⊕_j ⊕_q X_j(g)`
(`eq:XStruct1`), where every block transforms by `X_j`, and `X` and every `X_j` have the
multiplier `γ`. Source: arXiv:1708.00362v2, `thm:OnlyFieldGaugeGroup`, line 848. -/
theorem toTensor_exists_projective_of_gauge_invariant (hCF : IsLeftCanonicalBNTPresentation P)
    {G : Type*} [Group G] (γ : G × G → ℂ)
    (R L : G → Matrix α α ℂ) (hR : ∀ g h, R g * R h = γ (g, h) • R (g * h))
    (hsym : ∀ (g : G) (n : ℕ) (i k : α) (w : Fin n → α),
      ∑ j, ∑ l, R g i j * L g k l * mpv P.toTensor (Fin.cons j (Fin.cons l w)) =
        mpv P.toTensor (Fin.cons i (Fin.cons k w))) :
    ∃ X : (b : Fin P.basisCount) → G → GL (Fin (P.basisDim b)) ℂ,
      (∀ b g i, ∑ j, R g i j • P.basis b j = P.basis b i * X b g) ∧
      (∀ b g i, ∑ j, L g i j • P.basis b j = (↑(X b g)⁻¹ : Matrix _ _ ℂ) * P.basis b i) ∧
      (∀ b g h, (X b g : Matrix (Fin (P.basisDim b)) (Fin (P.basisDim b)) ℂ) * X b h =
        γ (g, h) • (X b (g * h) : Matrix (Fin (P.basisDim b)) (Fin (P.basisDim b)) ℂ)) ∧
      (∀ g i, ∑ j, R g i j • P.toTensor j =
        P.toTensor i * copyBlockDiagonalGL P (fun b ↦ X b g)) ∧
      (∀ g i, ∑ j, L g i j • P.toTensor j =
        (↑(copyBlockDiagonalGL P fun b ↦ X b g)⁻¹ : Matrix _ _ ℂ) * P.toTensor i) ∧
      ∀ g h,
        (copyBlockDiagonalGL P (fun b ↦ X b g) : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) *
          (copyBlockDiagonalGL P (fun b ↦ X b h) : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) =
        γ (g, h) •
        (copyBlockDiagonalGL P (fun b ↦ X b (g * h)) : Matrix _ _ ℂ) := by
  obtain ⟨X, hXR, hXL, hX⟩ := basis_exists_projective_of_gauge_invariant hCF γ R L hR hsym
  refine ⟨X, hXR, hXL, hX, fun g ↦ ?_, fun g ↦ ?_, copyBlockDiagonalGL_mul γ X hX⟩
  · rw [coe_copyBlockDiagonalGL]
    exact sum_smul_toTensor_eq_mul_copyBlockDiagonal (R g) _ fun b ↦ hXR b g
  · rw [coe_copyBlockDiagonalGL_inv]
    exact sum_smul_toTensor_eq_copyBlockDiagonal_mul (L g) _ fun b ↦ hXL b g

/-- **Theorem `thm:OnlyFieldGaugeGroup` for a canonical form, with unitarity.** For a unitary
projective representation `𝓡` with multiplier `γ` and any `𝓛` such that `𝓡(g) ⊗ 𝓛(g)` on two
neighbouring sites fixes the matrix product vectors of a canonical form, there are unitary
projective representations `X_j` with multiplier `γ`, one for each block, by which the blocks
transform, and `X(g) = ⊕_j ⊕_q X_j(g)` is a unitary projective representation with multiplier
`γ` with `𝓡(g) · B = B X(g)` and `𝓛(g) · B = X(g)⁻¹ B`. Source: arXiv:1708.00362v2,
`thm:OnlyFieldGaugeGroup`, line 848 (the projective representations of the source are unitary,
lines 457–463). -/
theorem toTensor_exists_unitary_projectiveRepresentation_of_gauge_invariant [DecidableEq α]
    (hCF : IsLeftCanonicalBNTPresentation P) {G : Type} [Group G] (γ : ScalarCocycle G)
    (R L : G → Matrix α α ℂ) (hR : ∀ g h, R g * R h = (γ (g, h) : ℂ) • R (g * h))
    (hRu : ∀ g, R g ∈ Matrix.unitaryGroup α ℂ)
    (hsym : ∀ (g : G) (n : ℕ) (i k : α) (w : Fin n → α),
      ∑ j, ∑ l, R g i j * L g k l * mpv P.toTensor (Fin.cons j (Fin.cons l w)) =
        mpv P.toTensor (Fin.cons i (Fin.cons k w))) :
    ∃ (X : (b : Fin P.basisCount) → ProjectiveRepresentation (D := P.basisDim b) γ)
      (Y : ProjectiveRepresentation (D := P.totalDim) γ),
      (∀ b g i, ∑ j, R g i j • P.basis b j = P.basis b i * ((X b).X g : Matrix _ _ ℂ)) ∧
      (∀ b g i, ∑ j, L g i j • P.basis b j = (↑((X b).X g)⁻¹ : Matrix _ _ ℂ) * P.basis b i) ∧
      (∀ b g, ((X b).X g : Matrix _ _ ℂ) ∈ Matrix.unitaryGroup (Fin (P.basisDim b)) ℂ) ∧
      (∀ g, Y.X g = copyBlockDiagonalGL P fun b ↦ (X b).X g) ∧
      (∀ g i, ∑ j, R g i j • P.toTensor j = P.toTensor i * (Y.X g : Matrix _ _ ℂ)) ∧
      (∀ g i, ∑ j, L g i j • P.toTensor j = (↑(Y.X g)⁻¹ : Matrix _ _ ℂ) * P.toTensor i) ∧
      ∀ g, (Y.X g : Matrix _ _ ℂ) ∈ Matrix.unitaryGroup (Fin P.totalDim) ℂ := by
  obtain ⟨X, hXR, hXL, hXu⟩ :=
    basis_exists_unitary_projectiveRepresentation_of_gauge_invariant hCF γ R L hR hRu hsym
  let Y : ProjectiveRepresentation (D := P.totalDim) γ :=
    ⟨fun g ↦ copyBlockDiagonalGL P fun b ↦ (X b).X g,
      copyBlockDiagonalGL_mul (fun p ↦ (γ p : ℂ)) (fun b ↦ (X b).X) fun b ↦ (X b).map_mul'⟩
  refine ⟨X, Y, hXR, hXL, hXu, fun _ ↦ rfl,
    fun g ↦ sum_smul_toTensor_eq_mul_copyBlockDiagonal (R g) _ fun b ↦ hXR b g,
    fun g ↦ sum_smul_toTensor_eq_copyBlockDiagonal_mul (L g) _ fun b ↦ hXL b g, fun g ↦ ?_⟩
  rw [Matrix.mem_unitaryGroup_iff']
  change (copyBlockDiagonal P fun b ↦ ((X b).X g : Matrix _ _ ℂ))ᴴ *
    copyBlockDiagonal P (fun b ↦ ((X b).X g : Matrix _ _ ℂ)) = 1
  rw [copyBlockDiagonal_conjTranspose, copyBlockDiagonal_mul]
  have hu : ∀ b, ((X b).X g : Matrix (Fin (P.basisDim b)) (Fin (P.basisDim b)) ℂ)ᴴ *
      ((X b).X g : Matrix (Fin (P.basisDim b)) (Fin (P.basisDim b)) ℂ) = 1 :=
    fun b ↦ by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hXu b g)
  simp only [hu, copyBlockDiagonal_one]

end Theorem2

section Gauges

/-! ### A canonical form with gauges

The statements above for a canonical form `copySum P A = ⊕_j ⊕_q μ_{j,q} A_{j,q}` with
`A_{j,q} = e^{iφ_{j,q}} V_{j,q}⁻¹ B_j V_{j,q}` (`eq:BNTexpansion`), derived from the left-canonical
presentation through `LGT.MPS.IsLeftCanonicalBNTExpansion.exists_reduction`. The basis tensors
transform as before; the virtual matrix of the canonical form is
`⊕_j ⊕_q V_{j,q}⁻¹ X_j V_{j,q}`. -/

variable {A : (p : Σ j, Fin (P.copies j)) → MPTensor α (Fin (P.basisDim p.1))}

namespace IsLeftCanonicalBNTExpansion

/-- **The two-site identity `eq:RLB` for every block of a canonical form with gauges.** If `𝓡` on
the first site and `𝓛` on the second fix the matrix product vector of
`A = ⊕_j ⊕_q μ_{j,q} e^{iφ_{j,q}} V_{j,q}⁻¹ B_j V_{j,q}` on the chain of `n + 2` sites for every
`n`, then `(𝓡 · B_j)^i (𝓛 · B_j)^k = B_j^i B_j^k` for every basis tensor `B_j`. Source:
arXiv:1708.00362v2, `eq:RLB` (line 1698) and `eq:BNTexpansion` (line 433). -/
theorem basis_twist_mul_twist_eq_of_pair_invariant (hE : IsLeftCanonicalBNTExpansion P A)
    (R L : Matrix α α ℂ)
    (h : ∀ (n : ℕ) (i k : α) (w : Fin n → α),
      ∑ j, ∑ l, R i j * L k l * mpv (copySum P A) (Fin.cons j (Fin.cons l w)) =
        mpv (copySum P A) (Fin.cons i (Fin.cons k w)))
    (b : Fin P.basisCount) (i k : α) :
    (∑ j, R i j • P.basis b j) * (∑ l, L k l • P.basis b l) = P.basis b i * P.basis b k := by
  obtain ⟨ζ, hζ, hP, hmpv⟩ := hE.exists_presentation_mpv_eq
  simp only [hmpv] at h
  exact _root_.LGT.MPS.basis_twist_mul_twist_eq_of_pair_invariant hP R L h b i k

/-- **Lemma `thm:InvFieldTensor` for a canonical form with gauges, block by block.** If
`𝓡 ⊗ 𝓛` on two neighbouring sites fixes the matrix product vectors of a canonical form
`⊕_j ⊕_q μ_{j,q} e^{iφ_{j,q}} V_{j,q}⁻¹ B_j V_{j,q}`, then every basis tensor satisfies
`𝓡 · B_j = B_j X_j` and `𝓛 · B_j = X_j⁻¹ B_j` for an invertible `X_j`. Source:
arXiv:1708.00362v2, `thm:InvFieldTensor` (line 1665) and `eq:BNTexpansion` (line 433). -/
theorem basis_exists_gl_of_pair_invariant (hE : IsLeftCanonicalBNTExpansion P A)
    (R L : Matrix α α ℂ)
    (h : ∀ (n : ℕ) (i k : α) (w : Fin n → α),
      ∑ j, ∑ l, R i j * L k l * mpv (copySum P A) (Fin.cons j (Fin.cons l w)) =
        mpv (copySum P A) (Fin.cons i (Fin.cons k w)))
    (b : Fin P.basisCount) :
    ∃ X : GL (Fin (P.basisDim b)) ℂ, (∀ i, ∑ j, R i j • P.basis b j = P.basis b i * X) ∧
      ∀ i, ∑ j, L i j • P.basis b j = (↑X⁻¹ : Matrix _ _ ℂ) * P.basis b i := by
  obtain ⟨ζ, hζ, hP, hmpv⟩ := hE.exists_presentation_mpv_eq
  simp only [hmpv] at h
  exact _root_.LGT.MPS.basis_exists_gl_of_pair_invariant hP R L h b

/-- **Theorem `thm:OnlyFieldGaugeGroup` for a canonical form with gauges, block by block.** If
`𝓡` has multiplier `γ` and `𝓡(g) ⊗ 𝓛(g)` on two neighbouring sites fixes the matrix product
vectors of a canonical form `⊕_j ⊕_q μ_{j,q} e^{iφ_{j,q}} V_{j,q}⁻¹ B_j V_{j,q}` for every `g`,
then every basis tensor transforms by a projective representation `X_j` with multiplier `γ`.
Source: arXiv:1708.00362v2, `thm:OnlyFieldGaugeGroup` (line 848) and `eq:BNTexpansion`
(line 433). -/
theorem basis_exists_projective_of_gauge_invariant (hE : IsLeftCanonicalBNTExpansion P A)
    {G : Type*} [Group G] (γ : G × G → ℂ)
    (R L : G → Matrix α α ℂ) (hR : ∀ g h, R g * R h = γ (g, h) • R (g * h))
    (hsym : ∀ (g : G) (n : ℕ) (i k : α) (w : Fin n → α),
      ∑ j, ∑ l, R g i j * L g k l * mpv (copySum P A) (Fin.cons j (Fin.cons l w)) =
        mpv (copySum P A) (Fin.cons i (Fin.cons k w))) :
    ∃ X : (b : Fin P.basisCount) → G → GL (Fin (P.basisDim b)) ℂ,
      (∀ b g i, ∑ j, R g i j • P.basis b j = P.basis b i * X b g) ∧
      (∀ b g i, ∑ j, L g i j • P.basis b j = (↑(X b g)⁻¹ : Matrix _ _ ℂ) * P.basis b i) ∧
      ∀ b g h, (X b g : Matrix (Fin (P.basisDim b)) (Fin (P.basisDim b)) ℂ) * X b h =
        γ (g, h) • (X b (g * h) : Matrix (Fin (P.basisDim b)) (Fin (P.basisDim b)) ℂ) := by
  obtain ⟨ζ, hζ, hP, hmpv⟩ := hE.exists_presentation_mpv_eq
  simp only [hmpv] at hsym
  exact _root_.LGT.MPS.basis_exists_projective_of_gauge_invariant hP γ R L hR hsym

/-- **Theorem `thm:OnlyFieldGaugeGroup` for a canonical form with gauges, block by block, with
unitarity.** For a unitary projective representation `𝓡` with multiplier `γ`, every basis
tensor transforms by a unitary projective representation `X_j` with multiplier `γ`. Source:
arXiv:1708.00362v2, `thm:OnlyFieldGaugeGroup` (line 848) and `eq:BNTexpansion` (line 433). -/
theorem basis_exists_unitary_projectiveRepresentation_of_gauge_invariant [DecidableEq α]
    (hE : IsLeftCanonicalBNTExpansion P A) {G : Type} [Group G] (γ : ScalarCocycle G)
    (R L : G → Matrix α α ℂ) (hR : ∀ g h, R g * R h = (γ (g, h) : ℂ) • R (g * h))
    (hRu : ∀ g, R g ∈ Matrix.unitaryGroup α ℂ)
    (hsym : ∀ (g : G) (n : ℕ) (i k : α) (w : Fin n → α),
      ∑ j, ∑ l, R g i j * L g k l * mpv (copySum P A) (Fin.cons j (Fin.cons l w)) =
        mpv (copySum P A) (Fin.cons i (Fin.cons k w))) :
    ∃ X : (b : Fin P.basisCount) → ProjectiveRepresentation (D := P.basisDim b) γ,
      (∀ b g i, ∑ j, R g i j • P.basis b j = P.basis b i * ((X b).X g : Matrix _ _ ℂ)) ∧
      (∀ b g i, ∑ j, L g i j • P.basis b j = (↑((X b).X g)⁻¹ : Matrix _ _ ℂ) * P.basis b i) ∧
      ∀ b g, ((X b).X g : Matrix _ _ ℂ) ∈ Matrix.unitaryGroup (Fin (P.basisDim b)) ℂ := by
  obtain ⟨ζ, hζ, hP, hmpv⟩ := hE.exists_presentation_mpv_eq
  simp only [hmpv] at hsym
  exact _root_.LGT.MPS.basis_exists_unitary_projectiveRepresentation_of_gauge_invariant hP γ R L
    hR hRu hsym

/-- **Lemma `thm:InvFieldTensor` for a canonical form with gauges.** If `𝓡 ⊗ 𝓛` on two
neighbouring sites fixes the matrix product vectors of the canonical form
`A = ⊕_j ⊕_q μ_{j,q} A_{j,q}` with `A_{j,q} = ζ_{j,q} V_{j,q}⁻¹ B_j V_{j,q}`, then
`𝓡 · B_j = B_j X_j`, `𝓛 · B_j = X_j⁻¹ B_j`, and `𝓡 · A = A X`, `𝓛 · A = X⁻¹ A` with
`X = ⊕_j ⊕_q V_{j,q}⁻¹ X_j V_{j,q}`. Source: arXiv:1708.00362v2, `thm:InvFieldTensor`
(line 1665), `eq:BLRTransformation` and `eq:BNTexpansion` (line 433). -/
theorem copySum_exists_gl_of_pair_invariant (hE : IsLeftCanonicalBNTExpansion P A)
    (R L : Matrix α α ℂ)
    (h : ∀ (n : ℕ) (i k : α) (w : Fin n → α),
      ∑ j, ∑ l, R i j * L k l * mpv (copySum P A) (Fin.cons j (Fin.cons l w)) =
        mpv (copySum P A) (Fin.cons i (Fin.cons k w))) :
    ∃ (X : (b : Fin P.basisCount) → GL (Fin (P.basisDim b)) ℂ)
      (V : (p : Σ j, Fin (P.copies j)) → GL (Fin (P.basisDim p.1)) ℂ)
      (ζ : (Σ j, Fin (P.copies j)) → ℂ), (∀ p, ζ p * star (ζ p) = 1) ∧
      (∀ p i, A p i =
        ζ p • ((↑(V p)⁻¹ : Matrix _ _ ℂ) * P.basis p.1 i * (V p : Matrix _ _ ℂ))) ∧
      (∀ b i, ∑ j, R i j • P.basis b j = P.basis b i * X b) ∧
      (∀ b i, ∑ j, L i j • P.basis b j = (↑(X b)⁻¹ : Matrix _ _ ℂ) * P.basis b i) ∧
      (∀ i, ∑ j, R i j • copySum P A j =
        copySum P A i * copyDiagonalGL P fun p ↦ (V p)⁻¹ * X p.1 * V p) ∧
      ∀ i, ∑ j, L i j • copySum P A j =
        (↑(copyDiagonalGL P fun p ↦ (V p)⁻¹ * X p.1 * V p)⁻¹ : Matrix _ _ ℂ) *
          copySum P A i := by
  obtain ⟨V, ζ, -, hζ, hA, -⟩ := hE.exists_reduction
  choose X hXR hXL using hE.basis_exists_gl_of_pair_invariant R L h
  refine ⟨X, V, ζ, hζ, hA, hXR, hXL, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [coe_copyDiagonalGL]
    refine sum_smul_copySum_eq_mul_copyDiagonal R _ (fun p i ↦ ?_) i
    simp only [hA, Units.val_mul]
    exact sum_smul_phase_conj_eq_mul R _ _ (V p) (ζ p) (hXR p.1) i
  · rw [coe_copyDiagonalGL_inv]
    refine sum_smul_copySum_eq_copyDiagonal_mul L _ (fun p i ↦ ?_) i
    simp only [hA, conj_inv, Units.val_mul]
    exact sum_smul_phase_conj_eq_mul_left L _ _ (V p) (ζ p) (hXL p.1) i

/-- **Theorem `thm:OnlyFieldGaugeGroup` for a canonical form with gauges.** Let `𝓡` have
multiplier `γ` and let `𝓡(g) ⊗ 𝓛(g)` on two neighbouring sites fix the matrix product vectors of
the canonical form `A = ⊕_j ⊕_q μ_{j,q} A_{j,q}`, `A_{j,q} = ζ_{j,q} V_{j,q}⁻¹ B_j V_{j,q}`, for
every `g`. Then every basis tensor transforms by a projective representation `X_j` with
multiplier `γ`, and `𝓡(g) · A = A X(g)`, `𝓛(g) · A = X(g)⁻¹ A` with
`X(g) = ⊕_j ⊕_q V_{j,q}⁻¹ X_j(g) V_{j,q}` (`eq:XStruct1` in the gauge of the copies), a
projective representation with multiplier `γ`. Source: arXiv:1708.00362v2,
`thm:OnlyFieldGaugeGroup` (line 848) and `eq:BNTexpansion` (line 433). -/
theorem copySum_exists_projective_of_gauge_invariant (hE : IsLeftCanonicalBNTExpansion P A)
    {G : Type*} [Group G] (γ : G × G → ℂ)
    (R L : G → Matrix α α ℂ) (hR : ∀ g h, R g * R h = γ (g, h) • R (g * h))
    (hsym : ∀ (g : G) (n : ℕ) (i k : α) (w : Fin n → α),
      ∑ j, ∑ l, R g i j * L g k l * mpv (copySum P A) (Fin.cons j (Fin.cons l w)) =
        mpv (copySum P A) (Fin.cons i (Fin.cons k w))) :
    ∃ (X : (b : Fin P.basisCount) → G → GL (Fin (P.basisDim b)) ℂ)
      (V : (p : Σ j, Fin (P.copies j)) → GL (Fin (P.basisDim p.1)) ℂ)
      (ζ : (Σ j, Fin (P.copies j)) → ℂ), (∀ p, ζ p * star (ζ p) = 1) ∧
      (∀ p i, A p i =
        ζ p • ((↑(V p)⁻¹ : Matrix _ _ ℂ) * P.basis p.1 i * (V p : Matrix _ _ ℂ))) ∧
      (∀ b g i, ∑ j, R g i j • P.basis b j = P.basis b i * X b g) ∧
      (∀ b g i, ∑ j, L g i j • P.basis b j = (↑(X b g)⁻¹ : Matrix _ _ ℂ) * P.basis b i) ∧
      (∀ b g h, (X b g : Matrix (Fin (P.basisDim b)) (Fin (P.basisDim b)) ℂ) * X b h =
        γ (g, h) • (X b (g * h) : Matrix (Fin (P.basisDim b)) (Fin (P.basisDim b)) ℂ)) ∧
      (∀ g i, ∑ j, R g i j • copySum P A j =
        copySum P A i * copyDiagonalGL P fun p ↦ (V p)⁻¹ * X p.1 g * V p) ∧
      (∀ g i, ∑ j, L g i j • copySum P A j =
        (↑(copyDiagonalGL P fun p ↦ (V p)⁻¹ * X p.1 g * V p)⁻¹ : Matrix _ _ ℂ) *
          copySum P A i) ∧
      ∀ g h,
        (copyDiagonalGL P (fun p ↦ (V p)⁻¹ * X p.1 g * V p) :
          Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) *
          (copyDiagonalGL P (fun p ↦ (V p)⁻¹ * X p.1 h * V p) : Matrix _ _ ℂ) =
        γ (g, h) • (copyDiagonalGL P (fun p ↦ (V p)⁻¹ * X p.1 (g * h) * V p) :
          Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) := by
  obtain ⟨V, ζ, -, hζ, hA, -⟩ := hE.exists_reduction
  obtain ⟨X, hXR, hXL, hX⟩ := hE.basis_exists_projective_of_gauge_invariant γ R L hR hsym
  refine ⟨X, V, ζ, hζ, hA, hXR, hXL, hX, fun g i ↦ ?_, fun g i ↦ ?_, fun g h ↦ ?_⟩
  · rw [coe_copyDiagonalGL]
    refine sum_smul_copySum_eq_mul_copyDiagonal (R g) _ (fun p i ↦ ?_) i
    simp only [hA, Units.val_mul]
    exact sum_smul_phase_conj_eq_mul (R g) _ _ (V p) (ζ p) (fun i ↦ hXR p.1 g i) i
  · rw [coe_copyDiagonalGL_inv]
    refine sum_smul_copySum_eq_copyDiagonal_mul (L g) _ (fun p i ↦ ?_) i
    simp only [hA, conj_inv, Units.val_mul]
    exact sum_smul_phase_conj_eq_mul_left (L g) _ _ (V p) (ζ p) (fun i ↦ hXL p.1 g i) i
  · rw [← Units.val_mul, copyDiagonalGL_mul, coe_copyDiagonalGL, coe_copyDiagonalGL,
      ← copyDiagonal_smul]
    congr 1
    funext p
    simp only [Units.val_mul, Matrix.mul_assoc, Units.mul_inv_cancel_left]
    rw [← Matrix.mul_smul, ← Matrix.smul_mul, ← hX p.1 g h]
    simp only [Matrix.mul_assoc]

/-- **Theorem `thm:OnlyFieldGaugeGroup` for a canonical form with gauges, with unitarity.** For
a unitary projective representation `𝓡` with multiplier `γ` and any `𝓛` such that
`𝓡(g) ⊗ 𝓛(g)` on two neighbouring sites fixes the matrix product vectors of the canonical form
`A = ⊕_j ⊕_q μ_{j,q} A_{j,q}`, `A_{j,q} = ζ_{j,q} V_{j,q}⁻¹ B_j V_{j,q}`, every basis tensor
transforms by a unitary projective representation `X_j` with multiplier `γ`, and
`X(g) = ⊕_j ⊕_q V_{j,q}⁻¹ X_j(g) V_{j,q}` is a projective representation with multiplier `γ`
with `𝓡(g) · A = A X(g)` and `𝓛(g) · A = X(g)⁻¹ A`. `X(g)` is similar to the unitary
`⊕_j ⊕_q X_j(g)` by `⊕_j ⊕_q V_{j,q}`; it is unitary when the gauges are. Source:
arXiv:1708.00362v2, `thm:OnlyFieldGaugeGroup` (line 848), `eq:BNTexpansion` (line 433). -/
theorem copySum_exists_unitary_projectiveRepresentation_of_gauge_invariant [DecidableEq α]
    (hE : IsLeftCanonicalBNTExpansion P A) {G : Type} [Group G] (γ : ScalarCocycle G)
    (R L : G → Matrix α α ℂ) (hR : ∀ g h, R g * R h = (γ (g, h) : ℂ) • R (g * h))
    (hRu : ∀ g, R g ∈ Matrix.unitaryGroup α ℂ)
    (hsym : ∀ (g : G) (n : ℕ) (i k : α) (w : Fin n → α),
      ∑ j, ∑ l, R g i j * L g k l * mpv (copySum P A) (Fin.cons j (Fin.cons l w)) =
        mpv (copySum P A) (Fin.cons i (Fin.cons k w))) :
    ∃ (X : (b : Fin P.basisCount) → ProjectiveRepresentation (D := P.basisDim b) γ)
      (V : (p : Σ j, Fin (P.copies j)) → GL (Fin (P.basisDim p.1)) ℂ)
      (ζ : (Σ j, Fin (P.copies j)) → ℂ) (Y : ProjectiveRepresentation (D := P.totalDim) γ),
      (∀ p, ζ p * star (ζ p) = 1) ∧
      (∀ p i, A p i =
        ζ p • ((↑(V p)⁻¹ : Matrix _ _ ℂ) * P.basis p.1 i * (V p : Matrix _ _ ℂ))) ∧
      (∀ b g i, ∑ j, R g i j • P.basis b j = P.basis b i * ((X b).X g : Matrix _ _ ℂ)) ∧
      (∀ b g i, ∑ j, L g i j • P.basis b j = (↑((X b).X g)⁻¹ : Matrix _ _ ℂ) * P.basis b i) ∧
      (∀ b g, ((X b).X g : Matrix _ _ ℂ) ∈ Matrix.unitaryGroup (Fin (P.basisDim b)) ℂ) ∧
      (∀ g, Y.X g = copyDiagonalGL P fun p ↦ (V p)⁻¹ * (X p.1).X g * V p) ∧
      (∀ g i, ∑ j, R g i j • copySum P A j = copySum P A i * (Y.X g : Matrix _ _ ℂ)) ∧
      ∀ g i, ∑ j, L g i j • copySum P A j = (↑(Y.X g)⁻¹ : Matrix _ _ ℂ) * copySum P A i := by
  obtain ⟨V, ζ, -, hζ, hA, -⟩ := hE.exists_reduction
  obtain ⟨X, hXR, hXL, hXu⟩ :=
    hE.basis_exists_unitary_projectiveRepresentation_of_gauge_invariant γ R L hR hRu hsym
  have hmul : ∀ g h,
      (copyDiagonalGL P (fun p ↦ (V p)⁻¹ * (X p.1).X g * V p) :
        Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) *
        (copyDiagonalGL P (fun p ↦ (V p)⁻¹ * (X p.1).X h * V p) : Matrix _ _ ℂ) =
      (γ (g, h) : ℂ) • (copyDiagonalGL P (fun p ↦ (V p)⁻¹ * (X p.1).X (g * h) * V p) :
        Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) := fun g h ↦ by
    rw [← Units.val_mul, copyDiagonalGL_mul, coe_copyDiagonalGL, coe_copyDiagonalGL,
      ← copyDiagonal_smul]
    congr 1
    funext p
    simp only [Units.val_mul, Matrix.mul_assoc, Units.mul_inv_cancel_left]
    rw [← Matrix.mul_smul, ← Matrix.smul_mul, ← (X p.1).map_mul g h]
    simp only [Matrix.mul_assoc]
  refine ⟨X, V, ζ, ⟨fun g ↦ copyDiagonalGL P fun p ↦ (V p)⁻¹ * (X p.1).X g * V p, hmul⟩, hζ, hA,
    hXR, hXL, hXu, fun _ ↦ rfl, fun g i ↦ ?_, fun g i ↦ ?_⟩
  · change _ = _ * (copyDiagonalGL P fun p ↦ (V p)⁻¹ * (X p.1).X g * V p :
      Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ)
    rw [coe_copyDiagonalGL]
    refine sum_smul_copySum_eq_mul_copyDiagonal (R g) _ (fun p i ↦ ?_) i
    simp only [hA, Units.val_mul]
    exact sum_smul_phase_conj_eq_mul (R g) _ _ (V p) (ζ p) (fun i ↦ hXR p.1 g i) i
  · change _ = (↑(copyDiagonalGL P fun p ↦ (V p)⁻¹ * (X p.1).X g * V p)⁻¹ :
      Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) * _
    rw [coe_copyDiagonalGL_inv]
    refine sum_smul_copySum_eq_copyDiagonal_mul (L g) _ (fun p i ↦ ?_) i
    simp only [hA, conj_inv, Units.val_mul]
    exact sum_smul_phase_conj_eq_mul_left (L g) _ _ (V p) (ζ p) (fun i ↦ hXL p.1 g i) i

end IsLeftCanonicalBNTExpansion

end Gauges

end MPS

end LGT
