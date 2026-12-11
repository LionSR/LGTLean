/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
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

**Scope restriction (BNT presentation):** the canonical form is TNLean's presentation
`IsLeftCanonicalBNTPresentation`. Its left-canonical condition `Σ_i (B_j^i)† B_j^i = 1` is the
trace preservation of canonical form II, which the source assumes; the positive fixed point of
canonical form II is not used. In place of the source's uniqueness of the basis element in
`def:BNT` (line 424), it asks for the linear independence of the vectors `ψ^N_{B_j}` for large
`N`, which the source obtains from that uniqueness by a cited result (`prop:OrthogBNT`,
line 1349). The gauges `V_{j,q}` of `eq:BNTexpansion` are absent, as in the source's
`eq:BsBlockStructure`. The weights are nonzero, the library's convention. See
`docs/paper-gaps/kmzc17_gauge_symmetry_normal.tex`.

The hypotheses are otherwise weaker than the source's: the invariance is required with `𝓡` on
the first site and `𝓛` on the second only; the representation property and unitarity are used
only for the multiplier and the unitarity of `X`.

`copyBlockDiagonal` and its lemmas mention no gauge theory; they belong in TNLean next to
`SectorDecomposition.toTensor`.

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
(`eq:XStruct1`): the matrix `Y_j` is repeated on every copy `q` of the basis tensor `j`. -/
noncomputable def copyBlockDiagonal (P : SectorDecomposition α)
    (Y : (j : Fin P.basisCount) → Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ) :
    Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ :=
  reindex finSigmaFinEquiv finSigmaFinEquiv
    (blockDiagonal' fun s ↦ (Y (P.flatIndexEquiv.symm s).1 :
      Matrix (Fin (P.flatDim s)) (Fin (P.flatDim s)) ℂ))

omit [Fintype α] in
/-- `⊕_j ⊕_q Y_j` is multiplicative. -/
theorem copyBlockDiagonal_mul
    (Y Z : (j : Fin P.basisCount) → Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ) :
    copyBlockDiagonal P Y * copyBlockDiagonal P Z = copyBlockDiagonal P fun j ↦ Y j * Z j := by
  rw [copyBlockDiagonal, copyBlockDiagonal, copyBlockDiagonal,
    ← Matrix.coe_reindexLinearEquiv ℂ ℂ, Matrix.reindexLinearEquiv_mul]
  exact congrArg _ (blockDiagonal'_mul
    (fun s ↦ (Y (P.flatIndexEquiv.symm s).1 : Matrix (Fin (P.flatDim s)) (Fin (P.flatDim s)) ℂ))
    fun s ↦ (Z (P.flatIndexEquiv.symm s).1 : Matrix (Fin (P.flatDim s)) (Fin (P.flatDim s)) ℂ)).symm

omit [Fintype α] in
/-- `⊕_j ⊕_q 1 = 1`. -/
theorem copyBlockDiagonal_one : copyBlockDiagonal P (fun _ ↦ 1) = 1 := by
  have h1 : (blockDiagonal' fun s ↦ (1 : Matrix (Fin (P.flatDim s)) (Fin (P.flatDim s)) ℂ)) = 1 :=
    blockDiagonal'_one
  rw [copyBlockDiagonal]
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

omit [Fintype α] in
/-- `⊕_j ⊕_q c Y_j = c (⊕_j ⊕_q Y_j)`. -/
theorem copyBlockDiagonal_smul (c : ℂ)
    (Y : (j : Fin P.basisCount) → Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ) :
    copyBlockDiagonal P (fun j ↦ c • Y j) = c • copyBlockDiagonal P Y := by
  rw [copyBlockDiagonal, copyBlockDiagonal, ← Matrix.coe_reindexLinearEquiv ℂ ℂ,
    ← LinearEquiv.map_smul]
  exact congrArg _ (blockDiagonal'_smul c
    fun s ↦ (Y (P.flatIndexEquiv.symm s).1 : Matrix (Fin (P.flatDim s)) (Fin (P.flatDim s)) ℂ))

omit [Fintype α] in
/-- `(⊕_j ⊕_q Y_j)† = ⊕_j ⊕_q Y_j†`. -/
theorem copyBlockDiagonal_conjTranspose
    (Y : (j : Fin P.basisCount) → Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ) :
    (copyBlockDiagonal P Y)ᴴ = copyBlockDiagonal P fun j ↦ (Y j)ᴴ := by
  rw [copyBlockDiagonal, copyBlockDiagonal, conjTranspose_reindex]
  exact congrArg _ (blockDiagonal'_conjTranspose
    fun s ↦ (Y (P.flatIndexEquiv.symm s).1 : Matrix (Fin (P.flatDim s)) (Fin (P.flatDim s)) ℂ))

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

omit [Fintype α] in
/-- The letters of `P.toTensor` as a block-diagonal matrix over the flattened copies. -/
theorem toTensor_eq_reindex (i : α) :
    P.toTensor i = reindexLinearEquiv ℂ ℂ finSigmaFinEquiv finSigmaFinEquiv
      (blockDiagonal' fun s ↦ P.flatWeight s • P.flatBasis s i) :=
  rfl

/-- **Assembling the right transformation law.** If every basis tensor satisfies
`Σ_{i'} 𝓡_{i i'} B_j^{i'} = B_j^i Y_j`, then `Σ_{i'} 𝓡_{i i'} B^{i'} = B^i (⊕_j ⊕_q Y_j)`. -/
theorem sum_smul_toTensor_eq_mul_copyBlockDiagonal (R : Matrix α α ℂ)
    (Y : (j : Fin P.basisCount) → Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ)
    (h : ∀ j i, ∑ i', R i i' • P.basis j i' = P.basis j i * Y j) (i : α) :
    ∑ i', R i i' • P.toTensor i' = P.toTensor i * copyBlockDiagonal P Y := by
  simp only [toTensor_eq_reindex, copyBlockDiagonal, ← Matrix.coe_reindexLinearEquiv ℂ ℂ,
    Matrix.reindexLinearEquiv_mul, ← LinearEquiv.map_smul, ← map_sum, sum_smul_blockDiagonal']
  erw [← blockDiagonal'_mul]
  congr 2
  funext s
  simp only [smul_comm (R i _) (P.flatWeight s), ← Finset.smul_sum]
  exact (congrArg (P.flatWeight s • ·) (h (P.flatIndexEquiv.symm s).1 i)).trans
    (Matrix.smul_mul _ _ _).symm

/-- **Assembling the left transformation law.** If every basis tensor satisfies
`Σ_{i'} 𝓛_{i i'} B_j^{i'} = Y_j B_j^i`, then `Σ_{i'} 𝓛_{i i'} B^{i'} = (⊕_j ⊕_q Y_j) B^i`. -/
theorem sum_smul_toTensor_eq_copyBlockDiagonal_mul (L : Matrix α α ℂ)
    (Y : (j : Fin P.basisCount) → Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ)
    (h : ∀ j i, ∑ i', L i i' • P.basis j i' = Y j * P.basis j i) (i : α) :
    ∑ i', L i i' • P.toTensor i' = copyBlockDiagonal P Y * P.toTensor i := by
  simp only [toTensor_eq_reindex, copyBlockDiagonal, ← Matrix.coe_reindexLinearEquiv ℂ ℂ,
    Matrix.reindexLinearEquiv_mul, ← LinearEquiv.map_smul, ← map_sum, sum_smul_blockDiagonal']
  erw [← blockDiagonal'_mul]
  congr 2
  funext s
  simp only [smul_comm (L i _) (P.flatWeight s), ← Finset.smul_sum]
  exact (congrArg (P.flatWeight s • ·) (h (P.flatIndexEquiv.symm s).1 i)).trans
    (Matrix.mul_smul _ _ _).symm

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
  exact ⟨X, hXR, hXL, sum_smul_toTensor_eq_mul_copyBlockDiagonal R _ hXR,
    sum_smul_toTensor_eq_copyBlockDiagonal_mul L _ hXL⟩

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
  exact ⟨X, hXR, hXL, hX,
    fun g ↦ sum_smul_toTensor_eq_mul_copyBlockDiagonal (R g) _ fun b ↦ hXR b g,
    fun g ↦ sum_smul_toTensor_eq_copyBlockDiagonal_mul (L g) _ fun b ↦ hXL b g,
    copyBlockDiagonalGL_mul γ X hX⟩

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

end MPS

end LGT
