/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PureGaugeSymmetryCF

/-!
# Block structure of the gauge-field tensor

Let `B` be a gauge-field tensor on which the gauge transformations act by `𝓡(g) · B = B X(g)` and
`𝓛(g) · B = Y(g)⁻¹ B` (`eq:BRightGroupTrans`). Decompose the physical space as
`⊕_k ℋ_{l_k} ⊗ ℋ_{r_k}`, with `𝓡(g) = ⊕_k (1 ⊗ D^{r_k}(g))` and `𝓛(g) = ⊕_k (D^{l_k}(g) ⊗ 1)`
(`rem:LLRRareTensorProducts`), and the virtual spaces with `X = ⊕_b X^b` and `Y = ⊕_a Y^a`
(`rem:Xfreedom`, `rem:XYfreedom`), all irreducible. These are the data of `IsSectorTensor`. The
block of `B` in the physical sector `k`, the row block `a` and the column block `b` is an
elementary block for `X^b` and `Y^a` (`eq:ElementaryBblockDef`), so Proposition `prop:ElemBBlock`
applies to it, and gives

1. for every `k`, either `X^b ≅ D^{r_k}` and `(Y^a)^∨ ≅ D^{l_k}` for some `a` and `b`, or `B`
   vanishes on the sector `k`;
2. for every `a` with a nonzero row there is a `k` with `(Y^a)^∨ ≅ D^{l_k}`;
3. for every `b` with a nonzero column there is a `k` with `X^b ≅ D^{r_k}`.

Here `(Y^a)^∨(g) = (Y^a(g)⁻¹)ᵀ` is the contragredient, the complex conjugate `\overline{Y^a(g)}` of
the source for unitary `Y^a(g)` (`LGT.MPS.inv_transpose_eq_map_conj`). The rows and columns are
nonzero by normality, in three settings:

* a normal tensor `B` of a gauge field alone, with `Y = X` (Proposition `prop:BstructGeneral`);
* every basis tensor `B_j` of a canonical form with the local symmetry `def:BBSymm`, where
  `X_j(g) = T⁻¹ (⊕_a X_j^a(g)) T` in a basis `T` of the bond space of the block (`rem:Xfreedom`),
  stated as the transformation law `𝓡(g) · B_j = B_j T⁻¹ (⊕_a X_j^a(g)) T`, which determines
  `X_j(g)`; the law for `𝓛` follows from Theorem `thm:OnlyFieldGaugeGroup`;
* a gauge field beside matter, with `AB` and `BA` normal (Proposition `prop:RXLYconnectionNormal`):
  a row `⟨a, μ⟩` vanishing in every `B^j` vanishes in every letter `B^j A^i` of `BA`, and a column
  `⟨b, ν⟩` in every letter `A^i B^j` of `AB`. The source's items 2 and 3 cite normality of `AB` and
  of `BA` respectively; it is the other way round, and the source assumes both.

The change of virtual basis that makes `X` block diagonal preserves normality, while it may
destroy canonical form II (`rem:XshangeOfBasisOnlyAfterCF`, line 970), which is harmless because
only normality is used. Irreducible representations have positive dimension, and equality of
representations in the source (`rem:uniqueCoice`) is read as linear equivalence. The multipliers,
the group structure of `G` and unitarity are not used. See
`docs/paper-gaps/kmzc17_gauge_tensor_blocks.tex` and
`docs/paper-gaps/kmzc17_gauge_symmetry_normal.tex`.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, `rem:LLRRareTensorProducts`
(lines 922–937), `rem:Xfreedom` (lines 962–968), `eq:ElementaryBblockDef` (lines 976–993),
Proposition `prop:BstructGeneral` (line 1017, proof at lines 2006–2044), `eq:BRightGroupTrans`
(line 1126), `rem:XYfreedom` (lines 1182–1189) and Proposition `prop:RXLYconnectionNormal`
(line 1215, proof at lines 2402–2411).

The sections on block-diagonal matrices and on similarity mention no gauge theory; they belong in
QICLean.

## Main results

* `LGT.MPS.sector_block_eq_zero_or_equiv` — Proposition `prop:ElemBBlock` for the sector blocks.
* `LGT.MPS.forall_sector_eq_zero_or_exists_equiv` — item 1 of `prop:BstructGeneral` and of
  `prop:RXLYconnectionNormal`.
* `LGT.MPS.exists_sector_contragredient_equiv`, `LGT.MPS.exists_sector_equiv` — items 2 and 3 of
  `prop:BstructGeneral` for a normal tensor.
* `LGT.MPS.IsBNTExpansion.basis_exists_sector_equiv` — `prop:BstructGeneral` for every basis
  tensor of a canonical form.
* `LGT.MPS.exists_sector_contragredient_equiv₂`, `LGT.MPS.exists_sector_equiv₂` — items 2 and 3 of
  `prop:RXLYconnectionNormal`.
-/

open Matrix
open scoped Kronecker

namespace LGT

namespace MPS

section BlockDiagonal

variable {K E : Type*} [Fintype K] [DecidableEq K] {μ : K → Type*} [∀ k, Fintype (μ k)]
  [AddCommMonoid E] [Module ℂ E]

/-- **A block-diagonal operator on a sum of sectors** acts on the sector of `i` alone. Source:
arXiv:1708.00362v2, the projection to the sector `k` at lines 974–975. -/
theorem sum_blockDiagonal'_smul (M : ∀ k, Matrix (μ k) (μ k) ℂ) (B : (Σ k, μ k) → E) (k : K)
    (i : μ k) : ∑ j, blockDiagonal' M ⟨k, i⟩ j • B j = ∑ j, M k i j • B ⟨k, j⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single k]
  · simp only [blockDiagonal'_apply_eq]
  · intro k' _ hk'
    simp [blockDiagonal'_apply_ne M i _ (Ne.symm hk')]
  · simp

variable {A : Type*} [Fintype A] [DecidableEq A] {ν : A → Type*} [∀ a, Fintype (ν a)]

/-- The column block `b` of `M ⊕_c N_c` is the column block `b` of `M` times `N_b`. -/
theorem mul_blockDiagonal'_apply {m : Type*} (M : Matrix m (Σ c, ν c) ℂ)
    (N : ∀ c, Matrix (ν c) (ν c) ℂ) (i : m) (b : A) (q : ν b) :
    (M * blockDiagonal' N) i ⟨b, q⟩ = ∑ q', M i ⟨b, q'⟩ * N b q' q := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single b]
  · simp only [blockDiagonal'_apply_eq]
  · intro c _ hc
    simp [blockDiagonal'_apply_ne N _ q hc]
  · simp

/-- The row block `a` of `(⊕_c N_c) M` is `N_a` times the row block `a` of `M`. -/
theorem blockDiagonal'_mul_apply {m : Type*} (N : ∀ c, Matrix (ν c) (ν c) ℂ)
    (M : Matrix (Σ c, ν c) m ℂ) (a : A) (p : ν a) (j : m) :
    (blockDiagonal' N * M) ⟨a, p⟩ j = ∑ p', N a p p' * M ⟨a, p'⟩ j := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single a]
  · simp only [blockDiagonal'_apply_eq]
  · intro c _ hc
    simp [blockDiagonal'_apply_ne N p _ (Ne.symm hc)]
  · simp

/-- **The block-diagonal invertible matrix `⊕_a X^a`.** Source: arXiv:1708.00362v2, `rem:Xfreedom`
(lines 962–968). -/
def blockDiagonalGL [∀ a, DecidableEq (ν a)] (X : ∀ a, GL (ν a) ℂ) : GL (Σ a, ν a) ℂ where
  val := blockDiagonal' fun a ↦ (X a : Matrix (ν a) (ν a) ℂ)
  inv := blockDiagonal' fun a ↦ (↑(X a)⁻¹ : Matrix (ν a) (ν a) ℂ)
  val_inv := by simp only [← blockDiagonal'_mul, Units.mul_inv]; exact blockDiagonal'_one
  inv_val := by simp only [← blockDiagonal'_mul, Units.inv_mul]; exact blockDiagonal'_one

theorem inv_blockDiagonalGL [∀ a, DecidableEq (ν a)] (X : ∀ a, GL (ν a) ℂ) :
    (↑(blockDiagonalGL X)⁻¹ : Matrix (Σ a, ν a) (Σ a, ν a) ℂ) =
      blockDiagonal' fun a ↦ (↑(X a)⁻¹ : Matrix (ν a) (ν a) ℂ) := rfl

end BlockDiagonal

section Similarity

variable {ι m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {T : Matrix m n ℂ} {T' : Matrix n m ℂ}

/-- Words of a family conjugated by a pair of mutually inverse rectangular matrices. -/
theorem evalWord_conj (hTT' : T * T' = 1) (hT'T : T' * T = 1) (B : ι → Matrix n n ℂ)
    (w : List ι) :
    Kraus.evalWord (fun i ↦ T * B i * T') w = T * Kraus.evalWord B w * T' := by
  induction w with
  | nil => simp [Kraus.evalWord, hTT']
  | cons a w ih =>
    rw [Kraus.evalWord_cons, Kraus.evalWord_cons, ih]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T' T, hT'T, Matrix.one_mul]

/-- **Similarity preserves block injectivity**, also between two index types of the same size:
if `T T' = 1` and `T' T = 1`, the words of `T B^i T'` span all matrices when those of `B` do. -/
theorem isNBlkInjective_conj (hTT' : T * T' = 1) (hT'T : T' * T = 1) {B : ι → Matrix n n ℂ}
    {N : ℕ} (hB : Kraus.IsNBlkInjective B N) :
    Kraus.IsNBlkInjective (fun i ↦ T * B i * T') N := by
  rw [Kraus.IsNBlkInjective, eq_top_iff]
  intro M _
  have hM : M = T * (T' * M * T) * T' := by
    simp only [← Matrix.mul_assoc, hTT', Matrix.one_mul]
    rw [Matrix.mul_assoc, hTT', Matrix.mul_one]
  have hmem : T' * M * T ∈ Kraus.wordSpan B N := by rw [hB]; trivial
  rw [hM]
  refine Submodule.span_induction
    (p := fun X _ ↦ T * X * T' ∈ Kraus.wordSpan (fun i ↦ T * B i * T') N) ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨σ, rfl⟩
    rw [← evalWord_conj hTT' hT'T]
    exact Submodule.subset_span ⟨σ, rfl⟩
  · simp
  · intro x y _ _ hx hy
    simpa only [Matrix.mul_add, Matrix.add_mul] using add_mem hx hy
  · intro c x _ hx
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using Submodule.smul_mem _ c hx

end Similarity

section BlockStructure

variable {G K 𝔄 𝔅 : Type*} [Fintype K] [DecidableEq K] [Fintype 𝔄] [DecidableEq 𝔄] [Fintype 𝔅]
  [DecidableEq 𝔅] {l r : K → ℕ} {y : 𝔄 → ℕ} {x : 𝔅 → ℕ}
  {Dl : ∀ k, G → Matrix (Fin (l k)) (Fin (l k)) ℂ} {Dr : ∀ k, G → Matrix (Fin (r k)) (Fin (r k)) ℂ}
  {Ya : ∀ a, G → GL (Fin (y a)) ℂ} {Xb : ∀ b, G → Matrix (Fin (x b)) (Fin (x b)) ℂ}
  {B : (Σ k, Fin (l k) × Fin (r k)) → Matrix (Σ a, Fin (y a)) (Σ b, Fin (x b)) ℂ}

/-- `𝓡(g) = ⊕_k (1 ⊗ D^{r_k}(g))` on `⊕_k ℋ_{l_k} ⊗ ℋ_{r_k}`. Source: arXiv:1708.00362v2,
`rem:LLRRareTensorProducts` (lines 922–937). -/
def sectorRight (l : K → ℕ) (Dr : ∀ k, G → Matrix (Fin (r k)) (Fin (r k)) ℂ) (g : G) :
    Matrix (Σ k, Fin (l k) × Fin (r k)) (Σ k, Fin (l k) × Fin (r k)) ℂ :=
  blockDiagonal' fun k ↦ (1 : Matrix (Fin (l k)) (Fin (l k)) ℂ) ⊗ₖ Dr k g

/-- `𝓛(g) = ⊕_k (D^{l_k}(g) ⊗ 1)` on `⊕_k ℋ_{l_k} ⊗ ℋ_{r_k}`. Source: arXiv:1708.00362v2,
`rem:LLRRareTensorProducts` (lines 922–937). -/
def sectorLeft (r : K → ℕ) (Dl : ∀ k, G → Matrix (Fin (l k)) (Fin (l k)) ℂ) (g : G) :
    Matrix (Σ k, Fin (l k) × Fin (r k)) (Σ k, Fin (l k) × Fin (r k)) ℂ :=
  blockDiagonal' fun k ↦ Dl k g ⊗ₖ (1 : Matrix (Fin (r k)) (Fin (r k)) ℂ)

/-- **A gauge-field tensor with decomposed physical and virtual spaces**: `𝓡(g) · B = B X(g)` and
`𝓛(g) · B = Y(g)⁻¹ B` with `𝓡 = ⊕_k (1 ⊗ D^{r_k})`, `𝓛 = ⊕_k (D^{l_k} ⊗ 1)`, `X = ⊕_b X^b` and
`Y = ⊕_a Y^a`, all irreducible. Source: arXiv:1708.00362v2, `eq:BRightGroupTrans` (line 1126),
`rem:LLRRareTensorProducts` (lines 922–937), `rem:Xfreedom` (lines 962–968) and `rem:XYfreedom`
(lines 1182–1189). -/
structure IsSectorTensor (Dl : ∀ k, G → Matrix (Fin (l k)) (Fin (l k)) ℂ)
    (Dr : ∀ k, G → Matrix (Fin (r k)) (Fin (r k)) ℂ) (Ya : ∀ a, G → GL (Fin (y a)) ℂ)
    (Xb : ∀ b, G → Matrix (Fin (x b)) (Fin (x b)) ℂ)
    (B : (Σ k, Fin (l k) × Fin (r k)) → Matrix (Σ a, Fin (y a)) (Σ b, Fin (x b)) ℂ) : Prop where
  /-- The `D^{l_k}` are irreducible. -/
  left_irreducible : ∀ k, IsIrreducibleAction (Dl k)
  /-- The `D^{r_k}` are irreducible. -/
  right_irreducible : ∀ k, IsIrreducibleAction (Dr k)
  /-- The `Y^a` are irreducible. -/
  row_irreducible : ∀ a, IsIrreducibleAction fun g ↦ (Ya a g : Matrix (Fin (y a)) (Fin (y a)) ℂ)
  /-- The `X^b` are irreducible. -/
  column_irreducible : ∀ b, IsIrreducibleAction (Xb b)
  /-- `𝓡(g) · B = B X(g)` and `𝓛(g) · B = Y(g)⁻¹ B`. -/
  transformsBy : ∀ g, TransformsBy (sectorRight l Dr g) (sectorLeft r Dl g) B
    (blockDiagonalGL fun a ↦ Ya a g) (blockDiagonal' fun b ↦ Xb b g)

/-- **The sector blocks of `B` are elementary blocks**: the block of `B` in the physical sector
`k`, the row block `a` and the column block `b` vanishes, or `X^b ≅ D^{r_k}` and
`(Y^a)^∨ ≅ D^{l_k}`. Normality is not used. Source: arXiv:1708.00362v2, `eq:ElementaryBblockDef`
(lines 976–993) and `prop:ElemBBlock` (line 1003), as used in item 1 of the proofs of
`prop:BstructGeneral` (lines 2036–2038) and `prop:RXLYconnectionNormal` (lines 2404–2405). -/
theorem sector_block_eq_zero_or_equiv (hB : IsSectorTensor Dl Dr Ya Xb B) (k : K) (a : 𝔄) (b : 𝔅) :
    (∀ p μ ν, B ⟨k, p⟩ ⟨a, μ⟩ ⟨b, ν⟩ = 0) ∨ IsEquivalentAction (Dr k) (Xb b) ∧
      IsEquivalentAction (Dl k) fun g ↦ (↑(Ya a g)⁻¹ : Matrix (Fin (y a)) (Fin (y a)) ℂ)ᵀ := by
  have key := eq_zero_or_equiv_of_elementaryBlock (hB.left_irreducible k) (hB.right_irreducible k)
    (hB.column_irreducible b) (hB.row_irreducible a)
    (B := fun p ↦ Matrix.of fun μ ν ↦ B ⟨k, p⟩ ⟨a, μ⟩ ⟨b, ν⟩) fun g ↦ ⟨fun p ↦ ?_, fun p ↦ ?_⟩
  · exact key.imp_left fun h p μ ν ↦ congrFun (congrFun (congrFun h p) μ) ν
  · ext μ ν
    have h := congrFun (congrFun ((hB.transformsBy g).right ⟨k, p⟩) ⟨a, μ⟩) ⟨b, ν⟩
    rw [sectorRight, sum_blockDiagonal'_smul, mul_blockDiagonal'_apply] at h
    simpa [Matrix.sum_apply, Matrix.mul_apply] using h
  · ext μ ν
    have h := congrFun (congrFun ((hB.transformsBy g).left ⟨k, p⟩) ⟨a, μ⟩) ⟨b, ν⟩
    rw [sectorLeft, sum_blockDiagonal'_smul, inv_blockDiagonalGL, blockDiagonal'_mul_apply] at h
    simpa [Matrix.sum_apply, Matrix.mul_apply] using h

/-- **Propositions `prop:BstructGeneral` and `prop:RXLYconnectionNormal`, item 1.** For every
physical sector `k`, either some virtual blocks satisfy `X^b ≅ D^{r_k}` and `(Y^a)^∨ ≅ D^{l_k}`, or
`B` vanishes on the sector `k`. Normality is not used. Source: arXiv:1708.00362v2,
`prop:BstructGeneral` (line 1017, proof at lines 2036–2038) and `prop:RXLYconnectionNormal`
(line 1215, proof at lines 2404–2405). -/
theorem forall_sector_eq_zero_or_exists_equiv (hB : IsSectorTensor Dl Dr Ya Xb B) (k : K) :
    (∀ p, B ⟨k, p⟩ = 0) ∨ ∃ a b, IsEquivalentAction (Dr k) (Xb b) ∧
      IsEquivalentAction (Dl k) fun g ↦ (↑(Ya a g)⁻¹ : Matrix (Fin (y a)) (Fin (y a)) ℂ)ᵀ := by
  by_contra! h
  obtain ⟨⟨p, hp⟩, h⟩ := h
  refine hp (Matrix.ext fun ⟨a, μ⟩ ⟨b, ν⟩ ↦ ?_)
  exact (sector_block_eq_zero_or_equiv hB k a b).resolve_right (fun h' ↦ h a b h'.1 h'.2) p μ ν

/-- A nonzero row `⟨a, μ⟩` of some `B^i` gives a physical sector `k` with `(Y^a)^∨ ≅ D^{l_k}`. -/
theorem IsSectorTensor.exists_contragredient_equiv (hB : IsSectorTensor Dl Dr Ya Xb B) {a : 𝔄}
    {μ : Fin (y a)} (h : ∃ i c, B i ⟨a, μ⟩ c ≠ 0) :
    ∃ k, IsEquivalentAction (Dl k) fun g ↦ (↑(Ya a g)⁻¹ : Matrix (Fin (y a)) (Fin (y a)) ℂ)ᵀ := by
  obtain ⟨⟨k, p⟩, ⟨b, ν⟩, h⟩ := h
  exact ⟨k, ((sector_block_eq_zero_or_equiv hB k a b).resolve_left fun h0 ↦ h (h0 p μ ν)).2⟩

/-- A nonzero column `⟨b, ν⟩` of some `B^i` gives a physical sector `k` with `X^b ≅ D^{r_k}`. -/
theorem IsSectorTensor.exists_equiv (hB : IsSectorTensor Dl Dr Ya Xb B) {b : 𝔅} {ν : Fin (x b)}
    (h : ∃ i c, B i c ⟨b, ν⟩ ≠ 0) : ∃ k, IsEquivalentAction (Dr k) (Xb b) := by
  obtain ⟨⟨k, p⟩, ⟨a, μ⟩, h⟩ := h
  exact ⟨k, ((sector_block_eq_zero_or_equiv hB k a b).resolve_left fun h0 ↦ h (h0 p μ ν)).1⟩

/-- A block-injective family has no zero row: the matrix unit `|s⟩⟨s|` is not a word. -/
theorem exists_row_ne_zero {ι n : Type*} [Finite ι] [Fintype n] [DecidableEq n]
    {C : ι → Matrix n n ℂ} {N : ℕ} (hC : Kraus.IsNBlkInjective C (N + 1)) (s : n) :
    ∃ i t, C i s t ≠ 0 := by
  by_contra! h
  have h0 : single s s (1 : ℂ) = 0 := eq_of_forall_mul_letter_eq hC fun i ↦ by
    ext u t
    by_cases hu : s = u
    · subst hu; simp [h]
    · simp [Matrix.mul_apply, hu]
  simpa using congrFun (congrFun h0 s) s

/-- A block-injective family has no zero column. -/
theorem exists_column_ne_zero {ι n : Type*} [Finite ι] [Fintype n] [DecidableEq n]
    {C : ι → Matrix n n ℂ} {N : ℕ} (hC : Kraus.IsNBlkInjective C (N + 1)) (t : n) :
    ∃ i s, C i s t ≠ 0 := by
  obtain ⟨i, s, h⟩ := exists_row_ne_zero ((Kraus.isNBlkInjective_conjTranspose_iff C _).2 hC) t
  exact ⟨i, s, fun h0 ↦ h (by simp [h0])⟩

section PureGauge

variable {Xa : ∀ a, G → GL (Fin (y a)) ℂ}
  {B : (Σ k, Fin (l k) × Fin (r k)) → Matrix (Σ a, Fin (y a)) (Σ a, Fin (y a)) ℂ} {N : ℕ}

/-- **Proposition `prop:BstructGeneral`, item 2.** For a normal tensor `B`, every virtual block
`a` has a physical sector `k` with `(X^a)^∨ ≅ D^{l_k}`. Source: arXiv:1708.00362v2,
`prop:BstructGeneral` (line 1017), item 2 of the proof (lines 2039–2040, where `Y^a` stands for
`X_j^a`). -/
theorem exists_sector_contragredient_equiv (hN : Kraus.IsNBlkInjective B (N + 1))
    (hB : IsSectorTensor Dl Dr Xa (fun a g ↦ (Xa a g : Matrix (Fin (y a)) (Fin (y a)) ℂ)) B)
    (a : 𝔄) (ha : 0 < y a) :
    ∃ k, IsEquivalentAction (Dl k) fun g ↦ (↑(Xa a g)⁻¹ : Matrix (Fin (y a)) (Fin (y a)) ℂ)ᵀ :=
  hB.exists_contragredient_equiv (exists_row_ne_zero hN ⟨a, ⟨0, ha⟩⟩)

/-- **Proposition `prop:BstructGeneral`, item 3.** For a normal tensor `B`, every virtual block
`a` has a physical sector `k` with `X^a ≅ D^{r_k}`. Source: arXiv:1708.00362v2,
`prop:BstructGeneral` (line 1017), item 3 of the proof (lines 2041–2042). -/
theorem exists_sector_equiv (hN : Kraus.IsNBlkInjective B (N + 1))
    (hB : IsSectorTensor Dl Dr Xa (fun a g ↦ (Xa a g : Matrix (Fin (y a)) (Fin (y a)) ℂ)) B)
    (a : 𝔄) (ha : 0 < y a) :
    ∃ k, IsEquivalentAction (Dr k) fun g ↦ (Xa a g : Matrix (Fin (y a)) (Fin (y a)) ℂ) :=
  hB.exists_equiv (exists_column_ne_zero hN ⟨a, ⟨0, ha⟩⟩)

end PureGauge

section Matter

variable {α : Type*} [Finite α] {A : α → Matrix (Σ b, Fin (x b)) (Σ a, Fin (y a)) ℂ} {N : ℕ}

/-- **Proposition `prop:RXLYconnectionNormal`, item 2.** If `BA` is normal, every row block `a`
has a physical sector `k` with `(Y^a)^∨ ≅ D^{l_k}`. Source: arXiv:1708.00362v2,
`prop:RXLYconnectionNormal` (line 1215), item 2 of the proof (lines 2406–2407), which cites
normality of `AB`. -/
theorem exists_sector_contragredient_equiv₂
    (hBA : Kraus.IsNBlkInjective (fun q : (Σ k, Fin (l k) × Fin (r k)) × α ↦ B q.1 * A q.2)
      (N + 1)) (hB : IsSectorTensor Dl Dr Ya Xb B) (a : 𝔄) (ha : 0 < y a) :
    ∃ k, IsEquivalentAction (Dl k) fun g ↦ (↑(Ya a g)⁻¹ : Matrix (Fin (y a)) (Fin (y a)) ℂ)ᵀ := by
  obtain ⟨q, t, h⟩ := exists_row_ne_zero hBA ⟨a, ⟨0, ha⟩⟩
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact hB.exists_contragredient_equiv ⟨q.1, c, left_ne_zero_of_mul hc⟩

/-- **Proposition `prop:RXLYconnectionNormal`, item 3.** If `AB` is normal, every column block
`b` has a physical sector `k` with `X^b ≅ D^{r_k}`. Source: arXiv:1708.00362v2,
`prop:RXLYconnectionNormal` (line 1215), item 3 of the proof (lines 2408–2409), which cites
normality of `BA`. -/
theorem exists_sector_equiv₂
    (hAB : Kraus.IsNBlkInjective (fun q : α × (Σ k, Fin (l k) × Fin (r k)) ↦ A q.1 * B q.2)
      (N + 1)) (hB : IsSectorTensor Dl Dr Ya Xb B) (b : 𝔅) (hb : 0 < x b) :
    ∃ k, IsEquivalentAction (Dr k) (Xb b) := by
  obtain ⟨q, s, h⟩ := exists_column_ne_zero hAB ⟨b, ⟨0, hb⟩⟩
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact hB.exists_equiv ⟨q.2, c, right_ne_zero_of_mul hc⟩

end Matter

section CanonicalForm

open MPTensor MPSTensor

variable {Xa : ∀ a, G → GL (Fin (y a)) ℂ}
  {P : SectorDecomposition (Σ k, Fin (l k) × Fin (r k))} {j : Fin P.basisCount}
  {C : (p : Σ j, Fin (P.copies j)) →
    MPTensor (Σ k, Fin (l k) × Fin (r k)) (Fin (P.basisDim p.1))}
  {T : Matrix (Σ a, Fin (y a)) (Fin (P.basisDim j)) ℂ}
  {T' : Matrix (Fin (P.basisDim j)) (Σ a, Fin (y a)) ℂ}

/-- **The transformation law of one block in a basis adapted to `X_j = ⊕_a X_j^a`.** Let `𝓡 ⊗ 𝓛`
fix the matrix product vectors of a canonical form, and let the basis tensor `B_j` satisfy
`𝓡 · B_j = B_j T' Z T` with `T T' = 1` and `T' T = 1`. Then `T B_j T'` transforms by `Z` on the
right under `𝓡` and by `Z⁻¹` on the left under `𝓛`: `X_j = T' Z T` by the uniqueness of the virtual
action of a normal block. Source: arXiv:1708.00362v2, `thm:OnlyFieldGaugeGroup` (line 848),
`rem:Xfreedom` (lines 962–968) and `eq:BNTexpansion` (line 430). -/
theorem IsBNTExpansion.conj_basis_transformation {α m : Type*} [Fintype α] [Fintype m]
    [DecidableEq m] {P : SectorDecomposition α} {j : Fin P.basisCount}
    {C : (p : Σ j, Fin (P.copies j)) → MPTensor α (Fin (P.basisDim p.1))}
    (hE : IsBNTExpansion P C) {R L : Matrix α α ℂ} (hsym : ∀ n, PairInvariant R L (copySum P C) n)
    {T : Matrix m (Fin (P.basisDim j)) ℂ} {T' : Matrix (Fin (P.basisDim j)) m ℂ}
    (hTT' : T * T' = 1) (hT'T : T' * T = 1) {Z : GL m ℂ}
    (hR : ∀ i, ∑ i', R i i' • P.basis j i' = P.basis j i * (T' * (Z : Matrix m m ℂ) * T)) :
    TransformsBy R L (fun i ↦ T * P.basis j i * T') Z Z := by
  obtain ⟨V, ζ, hV⟩ := hE.exists_gauge_phase
  obtain ⟨X, hX, -⟩ := hE.copySum_exists_gl_of_pair_invariant hV hsym
  obtain ⟨N, hN⟩ := hE.exists_basis_isNBlkInjective j
  exact (hX j).similar hTT' hT'T
    (eq_of_forall_letter_mul_eq hN fun i ↦ by rw [← (hX j).right, hR]) 1 fun i ↦ (one_smul _ _).symm

/-- **Proposition `prop:BstructGeneral` for a canonical form.** Let the local symmetry
`𝓡(g) ⊗ 𝓛(g)`, with `𝓡 = ⊕_k (1 ⊗ D^{r_k})` and `𝓛 = ⊕_k (D^{l_k} ⊗ 1)`, fix the matrix product
vectors of a canonical form, and let `X_j(g) = T⁻¹ (⊕_a X_j^a(g)) T` be the virtual matrix of the
basis tensor `B_j`, with all `D^{l_k}`, `D^{r_k}` and `X_j^a` irreducible. Then

1. for every `k`, either `X_j^b ≅ D^{r_k}` and `(X_j^a)^∨ ≅ D^{l_k}` for some `a` and `b`, or `B_j`
   vanishes on the sector `k`;
2. for every `a` there is a `k` with `(X_j^a)^∨ ≅ D^{l_k}`;
3. for every `a` there is a `k` with `X_j^a ≅ D^{r_k}`.

Source: arXiv:1708.00362v2, `prop:BstructGeneral` (line 1017, proof at lines 2006–2044) and
`eq:BNTexpansion` (line 430). -/
theorem IsBNTExpansion.basis_exists_sector_equiv (hE : IsBNTExpansion P C)
    (hDl : ∀ k, IsIrreducibleAction (Dl k)) (hDr : ∀ k, IsIrreducibleAction (Dr k))
    (hXa : ∀ a, IsIrreducibleAction fun g ↦ (Xa a g : Matrix (Fin (y a)) (Fin (y a)) ℂ))
    (hsym : ∀ g n, PairInvariant (sectorRight l Dr g) (sectorLeft r Dl g) (copySum P C) n)
    (hTT' : T * T' = 1) (hT'T : T' * T = 1)
    (hRj : ∀ g i, ∑ i', sectorRight l Dr g i i' • P.basis j i' = P.basis j i *
      (T' * blockDiagonal' (fun a ↦ (Xa a g : Matrix (Fin (y a)) (Fin (y a)) ℂ)) * T)) :
    (∀ k, (∀ p, P.basis j ⟨k, p⟩ = 0) ∨ ∃ a b,
      IsEquivalentAction (Dr k) (fun g ↦ (Xa b g : Matrix (Fin (y b)) (Fin (y b)) ℂ)) ∧
      IsEquivalentAction (Dl k) fun g ↦ (↑(Xa a g)⁻¹ : Matrix (Fin (y a)) (Fin (y a)) ℂ)ᵀ) ∧
    (∀ a, 0 < y a → ∃ k,
      IsEquivalentAction (Dl k) fun g ↦ (↑(Xa a g)⁻¹ : Matrix (Fin (y a)) (Fin (y a)) ℂ)ᵀ) ∧
    ∀ a, 0 < y a → ∃ k,
      IsEquivalentAction (Dr k) fun g ↦ (Xa a g : Matrix (Fin (y a)) (Fin (y a)) ℂ) := by
  have hB : IsSectorTensor Dl Dr Xa (fun a g ↦ (Xa a g : Matrix (Fin (y a)) (Fin (y a)) ℂ))
      (fun i ↦ T * P.basis j i * T') :=
    ⟨hDl, hDr, hXa, hXa, fun g ↦ hE.conj_basis_transformation (hsym g) hTT' hT'T
      (Z := blockDiagonalGL fun a ↦ Xa a g) (hRj g)⟩
  obtain ⟨N, hN⟩ := hE.exists_basis_isNBlkInjective j
  have hN' := isNBlkInjective_conj hTT' hT'T hN
  refine ⟨fun k ↦ (forall_sector_eq_zero_or_exists_equiv hB k).imp_left fun h p ↦ ?_,
    exists_sector_contragredient_equiv hN' hB, exists_sector_equiv hN' hB⟩
  calc P.basis j ⟨k, p⟩ = T' * (T * P.basis j ⟨k, p⟩ * T') * T := by
        simp only [← Matrix.mul_assoc, hT'T, Matrix.one_mul]
        rw [Matrix.mul_assoc, hT'T, Matrix.mul_one]
    _ = 0 := by rw [h p, Matrix.mul_zero, Matrix.zero_mul]

end CanonicalForm

end BlockStructure

end MPS

end LGT
