/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.GaugeTensorBlocks
import LGTLean.States.PureGaugeSymmetry

/-!
# Block structure of a normal gauge-field tensor

Let `B` be a normal tensor on which the gauge transformations act as in Theorem
`thm:OnlyFieldGaugeGroup`, `𝓡(g) · B = B X(g)` and `𝓛(g) · B = X(g)⁻¹ B`
(`eq:BLRTGroupransformation`). Decompose the physical space as `⊕_k ℋ_{l_k} ⊗ ℋ_{r_k}`, with
`𝓡(g) = ⊕_k (1 ⊗ D^{r_k}(g))` and `𝓛(g) = ⊕_k (D^{l_k}(g) ⊗ 1)` (`rem:LLRRareTensorProducts`),
and the virtual space as `⊕_a ℂ^{x_a}`, with `X(g) = ⊕_a X^a(g)` (`rem:Xfreedom`), all
irreducible. The block of `B` in the physical sector `k` and the virtual block `(a, b)` is an
elementary block for `X^b` and `X^a` (`eq:ElementaryBblockDef`), so Proposition `prop:ElemBBlock`
applies to it, and Proposition `prop:BstructGeneral` follows:

1. for every `k`, either `X^b ≅ D^{r_k}` and `(X^a)^∨ ≅ D^{l_k}` for some `a` and `b`, or `B`
   vanishes on the sector `k`;
2. for every `a` there is a `k` with `(X^a)^∨ ≅ D^{l_k}`;
3. for every `a` there is a `k` with `X^a ≅ D^{r_k}`.

Here `(X^a)^∨(g) = (X^a(g)⁻¹)ᵀ` is the contragredient, which is the complex conjugate
`\overline{X^a(g)}` of the source when `X^a(g)` is unitary
(`LGT.MPS.inv_transpose_eq_map_conj`). Items 2 and 3 use normality: a vanishing row or column of
every matrix `B^i` contradicts the words of `B` spanning all matrices.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, `rem:LLRRareTensorProducts`
(lines 922–937), `rem:Xfreedom` (lines 962–968), `eq:ElementaryBblockDef` (lines 976–993) and
Proposition `prop:BstructGeneral` (line 1017, proof at lines 2006–2044).

The source states Proposition `prop:BstructGeneral` for each block `B_j` of a tensor in canonical
form II, in the setting of Theorem `thm:OnlyFieldGaugeGroup`; that statement is in
`LGTLean/States/GaugeTensorBlockStructureCF.lean`. Here `B` is one normal tensor and the
transformation law `eq:BLRTGroupransformation` for it is a hypothesis; for a normal tensor it is
the conclusion of `LGT.MPS.exists_projective_of_gauge_invariant`. Because only normality of the
block is used, the change of virtual basis that makes `X` block diagonal (`rem:Xfreedom`) is
harmless: it preserves normality, while it may destroy canonical form II
(`rem:XshangeOfBasisOnlyAfterCF`, line 970), which the source's proof would otherwise need.
Irreducible representations have positive dimension. Equality of representations in the source
(`rem:uniqueCoice`) is read as equivalence. See `docs/paper-gaps/kmzc17_gauge_tensor_blocks.tex`.

## Main results

* `LGT.MPS.sector_block_eq_zero_or_equiv` — the sector-block form of `eq:ElementaryBblockDef`
  with Proposition `prop:ElemBBlock` applied; `…₂` is the form with separate left and right
  virtual representations, used for Proposition `prop:RXLYconnectionNormal`.
* `LGT.MPS.forall_sector_eq_zero_or_exists_equiv` — item 1 of `prop:BstructGeneral`.
* `LGT.MPS.exists_sector_contragredient_equiv` — item 2.
* `LGT.MPS.exists_sector_equiv` — item 3.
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
  rw [mul_apply, Fintype.sum_sigma, Finset.sum_eq_single b]
  · simp only [blockDiagonal'_apply_eq]
  · intro c _ hc
    simp [blockDiagonal'_apply_ne N _ q hc]
  · simp

/-- The row block `a` of `(⊕_c N_c) M` is `N_a` times the row block `a` of `M`. -/
theorem blockDiagonal'_mul_apply {m : Type*} (N : ∀ c, Matrix (ν c) (ν c) ℂ)
    (M : Matrix (Σ c, ν c) m ℂ) (a : A) (p : ν a) (j : m) :
    (blockDiagonal' N * M) ⟨a, p⟩ j = ∑ p', N a p p' * M ⟨a, p'⟩ j := by
  rw [mul_apply, Fintype.sum_sigma, Finset.sum_eq_single a]
  · simp only [blockDiagonal'_apply_eq]
  · intro c _ hc
    simp [blockDiagonal'_apply_ne N p _ (Ne.symm hc)]
  · simp

end BlockDiagonal

section BlockStructure

variable {G K A : Type*} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]
  {l r : K → ℕ} {x : A → ℕ}
  {Dl : ∀ k, G → Matrix (Fin (l k)) (Fin (l k)) ℂ} {Dr : ∀ k, G → Matrix (Fin (r k)) (Fin (r k)) ℂ}
  {Xa : ∀ a, G → GL (Fin (x a)) ℂ}
  {R L : G → Matrix (Σ k, Fin (l k) × Fin (r k)) (Σ k, Fin (l k) × Fin (r k)) ℂ}
  {X : G → GL (Σ a, Fin (x a)) ℂ}
  {B : (Σ k, Fin (l k) × Fin (r k)) → Matrix (Σ a, Fin (x a)) (Σ a, Fin (x a)) ℂ}

/-- The inverse of a block-diagonal invertible matrix is the block-diagonal matrix of the
inverses. -/
theorem inv_eq_blockDiagonal' {g : G}
    (hX : (X g : Matrix _ _ ℂ) =
      blockDiagonal' fun a ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ)) :
    (↑(X g)⁻¹ : Matrix _ _ ℂ) =
      blockDiagonal' fun a ↦ (↑(Xa a g)⁻¹ : Matrix (Fin (x a)) (Fin (x a)) ℂ) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [hX, ← blockDiagonal'_mul]
  simp only [Units.mul_inv]
  exact blockDiagonal'_one

/-- **The sector blocks of `B` are elementary blocks**, for separate left and right virtual
representations: if `𝓡(g) · B = B X(g)` and `𝓛(g) · B = Y(g)⁻¹ B` with `X = ⊕_b X^b` and
`Y = ⊕_a Y^a`, the block of `B` in the physical sector `k`, the row block `a` and the column
block `b` vanishes, or `X^b ≅ D^{r_k}` and `(Y^a)^∨ ≅ D^{l_k}`. Normality is not used. Source:
arXiv:1708.00362v2, `eq:ElementaryBblockDef` (lines 976–993) and `prop:ElemBBlock` (line 1003), as
used in item 1 of the proofs of `prop:BstructGeneral` (lines 2036–2038) and
`prop:RXLYconnectionNormal` (lines 2404–2405). -/
theorem sector_block_eq_zero_or_equiv₂ {G K 𝔄 𝔅 : Type*} [Fintype K] [DecidableEq K]
    [Fintype 𝔄] [DecidableEq 𝔄] [Fintype 𝔅] [DecidableEq 𝔅] {l r : K → ℕ} {y : 𝔄 → ℕ}
    {x : 𝔅 → ℕ} {Dl : ∀ k, G → Matrix (Fin (l k)) (Fin (l k)) ℂ}
    {Dr : ∀ k, G → Matrix (Fin (r k)) (Fin (r k)) ℂ} {Ya : ∀ a, G → GL (Fin (y a)) ℂ}
    {Xb : ∀ b, G → Matrix (Fin (x b)) (Fin (x b)) ℂ}
    {R L : G → Matrix (Σ k, Fin (l k) × Fin (r k)) (Σ k, Fin (l k) × Fin (r k)) ℂ}
    {X : G → Matrix (Σ b, Fin (x b)) (Σ b, Fin (x b)) ℂ} {Y : G → GL (Σ a, Fin (y a)) ℂ}
    {B : (Σ k, Fin (l k) × Fin (r k)) → Matrix (Σ a, Fin (y a)) (Σ b, Fin (x b)) ℂ}
    (hDl : ∀ k, IsIrreducibleAction (Dl k)) (hDr : ∀ k, IsIrreducibleAction (Dr k))
    (hXb : ∀ b, IsIrreducibleAction (Xb b))
    (hYa : ∀ a, IsIrreducibleAction fun g ↦ (Ya a g : Matrix (Fin (y a)) (Fin (y a)) ℂ))
    (hRk : ∀ g, R g = blockDiagonal' fun k ↦ (1 : Matrix (Fin (l k)) (Fin (l k)) ℂ) ⊗ₖ Dr k g)
    (hLk : ∀ g, L g = blockDiagonal' fun k ↦ Dl k g ⊗ₖ (1 : Matrix (Fin (r k)) (Fin (r k)) ℂ))
    (hX : ∀ g, X g = blockDiagonal' fun b ↦ Xb b g)
    (hY : ∀ g, (Y g : Matrix _ _ ℂ) =
      blockDiagonal' fun a ↦ (Ya a g : Matrix (Fin (y a)) (Fin (y a)) ℂ))
    (hR : ∀ g i, ∑ j, R g i j • B j = B i * X g)
    (hL : ∀ g i, ∑ j, L g i j • B j = (↑(Y g)⁻¹ : Matrix _ _ ℂ) * B i) (k : K) (a : 𝔄)
    (b : 𝔅) :
    (∀ (p : Fin (l k) × Fin (r k)) (μ : Fin (y a)) (ν : Fin (x b)),
        B ⟨k, p⟩ ⟨a, μ⟩ ⟨b, ν⟩ = 0) ∨
      (∃ (P : Matrix (Fin (r k)) (Fin (x b)) ℂ) (Q : Matrix (Fin (x b)) (Fin (r k)) ℂ),
        P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Dr k g * P = P * Xb b g) ∧
      ∃ (P : Matrix (Fin (l k)) (Fin (y a)) ℂ) (Q : Matrix (Fin (y a)) (Fin (l k)) ℂ),
        P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Dl k g * P = P * (↑(Ya a g)⁻¹ : Matrix _ _ ℂ)ᵀ := by
  set Bk : Fin (l k) × Fin (r k) → Matrix (Fin (y a)) (Fin (x b)) ℂ :=
    fun p ↦ Matrix.of fun μ ν ↦ B ⟨k, p⟩ ⟨a, μ⟩ ⟨b, ν⟩ with hBk
  have hR' : ∀ g m n, ∑ n', Dr k g n n' • Bk (m, n') = Bk (m, n) * Xb b g := by
    intro g m n
    ext μ ν
    have h := congrFun (congrFun (hR g ⟨k, (m, n)⟩) ⟨a, μ⟩) ⟨b, ν⟩
    rw [hRk, sum_blockDiagonal'_smul, sum_one_kronecker_smul, hX, mul_blockDiagonal'_apply] at h
    simpa [hBk, Matrix.sum_apply, mul_apply] using h
  have hL' : ∀ g m n, ∑ m', Dl k g m m' • Bk (m', n) =
      (↑(Ya a g)⁻¹ : Matrix _ _ ℂ) * Bk (m, n) := by
    intro g m n
    ext μ ν
    have h := congrFun (congrFun (hL g ⟨k, (m, n)⟩) ⟨a, μ⟩) ⟨b, ν⟩
    rw [hLk, sum_blockDiagonal'_smul, sum_kronecker_one_smul, inv_eq_blockDiagonal' (hY g),
      blockDiagonal'_mul_apply] at h
    simpa [hBk, Matrix.sum_apply, mul_apply] using h
  rcases eq_zero_or_equiv_of_elementaryBlock' (hDl k) (hDr k) (hXb b) (hYa a) hR' hL' with h | h
  · exact Or.inl fun p μ ν ↦ by simpa [hBk] using congrFun (congrFun (congrFun h p) μ) ν
  · exact Or.inr h

/-- **The sector blocks of `B` are elementary blocks** (`eq:ElementaryBblockDef`), and
Proposition `prop:ElemBBlock` applies to each: the block of `B` in the physical sector `k` and the
virtual block `(a, b)` vanishes, or `X^b ≅ D^{r_k}` and `(X^a)^∨ ≅ D^{l_k}`. Normality is not
used. Source: arXiv:1708.00362v2, `eq:ElementaryBblockDef` (lines 976–993) and
`prop:ElemBBlock` (line 1003), as used in item 1 of the proof of `prop:BstructGeneral`
(lines 2036–2038). -/
theorem sector_block_eq_zero_or_equiv
    (hDl : ∀ k, IsIrreducibleAction (Dl k)) (hDr : ∀ k, IsIrreducibleAction (Dr k))
    (hXa : ∀ a, IsIrreducibleAction fun g ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ))
    (hRk : ∀ g, R g = blockDiagonal' fun k ↦ (1 : Matrix (Fin (l k)) (Fin (l k)) ℂ) ⊗ₖ Dr k g)
    (hLk : ∀ g, L g = blockDiagonal' fun k ↦ Dl k g ⊗ₖ (1 : Matrix (Fin (r k)) (Fin (r k)) ℂ))
    (hX : ∀ g, (X g : Matrix _ _ ℂ) =
      blockDiagonal' fun a ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ))
    (hR : ∀ g i, ∑ j, R g i j • B j = B i * X g)
    (hL : ∀ g i, ∑ j, L g i j • B j = (↑(X g)⁻¹ : Matrix _ _ ℂ) * B i) (k : K) (a b : A) :
    (∀ (p : Fin (l k) × Fin (r k)) (μ : Fin (x a)) (ν : Fin (x b)),
        B ⟨k, p⟩ ⟨a, μ⟩ ⟨b, ν⟩ = 0) ∨
      (∃ (P : Matrix (Fin (r k)) (Fin (x b)) ℂ) (Q : Matrix (Fin (x b)) (Fin (r k)) ℂ),
        P * Q = 1 ∧ Q * P = 1 ∧
        ∀ g, Dr k g * P = P * (Xa b g : Matrix (Fin (x b)) (Fin (x b)) ℂ)) ∧
      ∃ (P : Matrix (Fin (l k)) (Fin (x a)) ℂ) (Q : Matrix (Fin (x a)) (Fin (l k)) ℂ),
        P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Dl k g * P = P * (↑(Xa a g)⁻¹ : Matrix _ _ ℂ)ᵀ :=
  sector_block_eq_zero_or_equiv₂ (Xb := fun a g ↦ (Xa a g : Matrix _ _ ℂ)) hDl hDr hXa hXa hRk
    hLk hX hX hR hL k a b

/-- **Proposition `prop:BstructGeneral`, item 1.** For every physical sector `k`, either some
virtual blocks satisfy `X^b ≅ D^{r_k}` and `(X^a)^∨ ≅ D^{l_k}`, or `B` vanishes on the sector
`k`. Normality is not used. Source: arXiv:1708.00362v2, `prop:BstructGeneral` (line 1017),
item 1 of the proof (lines 2036–2038). -/
theorem forall_sector_eq_zero_or_exists_equiv
    (hDl : ∀ k, IsIrreducibleAction (Dl k)) (hDr : ∀ k, IsIrreducibleAction (Dr k))
    (hXa : ∀ a, IsIrreducibleAction fun g ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ))
    (hRk : ∀ g, R g = blockDiagonal' fun k ↦ (1 : Matrix (Fin (l k)) (Fin (l k)) ℂ) ⊗ₖ Dr k g)
    (hLk : ∀ g, L g = blockDiagonal' fun k ↦ Dl k g ⊗ₖ (1 : Matrix (Fin (r k)) (Fin (r k)) ℂ))
    (hX : ∀ g, (X g : Matrix _ _ ℂ) =
      blockDiagonal' fun a ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ))
    (hR : ∀ g i, ∑ j, R g i j • B j = B i * X g)
    (hL : ∀ g i, ∑ j, L g i j • B j = (↑(X g)⁻¹ : Matrix _ _ ℂ) * B i) (k : K) :
    (∀ p : Fin (l k) × Fin (r k), B ⟨k, p⟩ = 0) ∨
      ∃ a b, (∃ (P : Matrix (Fin (r k)) (Fin (x b)) ℂ) (Q : Matrix (Fin (x b)) (Fin (r k)) ℂ),
        P * Q = 1 ∧ Q * P = 1 ∧
        ∀ g, Dr k g * P = P * (Xa b g : Matrix (Fin (x b)) (Fin (x b)) ℂ)) ∧
      ∃ (P : Matrix (Fin (l k)) (Fin (x a)) ℂ) (Q : Matrix (Fin (x a)) (Fin (l k)) ℂ),
        P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Dl k g * P = P * (↑(Xa a g)⁻¹ : Matrix _ _ ℂ)ᵀ := by
  by_cases h : ∀ a b, ∀ (p : Fin (l k) × Fin (r k)) (μ : Fin (x a)) (ν : Fin (x b)),
      B ⟨k, p⟩ ⟨a, μ⟩ ⟨b, ν⟩ = 0
  · exact Or.inl fun p ↦ Matrix.ext fun ⟨a, μ⟩ ⟨b, ν⟩ ↦ h a b p μ ν
  · push Not at h
    obtain ⟨a, b, p, μ, ν, hne⟩ := h
    refine Or.inr ⟨a, b, ?_⟩
    exact (sector_block_eq_zero_or_equiv hDl hDr hXa hRk hLk hX hR hL k a b).resolve_left
      fun h0 ↦ hne (h0 p μ ν)

variable {N : ℕ}

/-- **Proposition `prop:BstructGeneral`, item 2.** For a normal tensor `B`, every virtual block
`a` has a physical sector `k` with `(X^a)^∨ ≅ D^{l_k}`: otherwise the rows of the block `a` of
every matrix `B^i` vanish, and a word of `B` cannot reach the matrix unit `|a, μ⟩⟨a, μ|`. Source:
arXiv:1708.00362v2, `prop:BstructGeneral` (line 1017), item 2 of the proof (lines 2039–2040,
where `Y^a` stands for `X_j^a`). -/
theorem exists_sector_contragredient_equiv (hB : Kraus.IsNBlkInjective B (N + 1))
    (hx : ∀ a, 0 < x a)
    (hDl : ∀ k, IsIrreducibleAction (Dl k)) (hDr : ∀ k, IsIrreducibleAction (Dr k))
    (hXa : ∀ a, IsIrreducibleAction fun g ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ))
    (hRk : ∀ g, R g = blockDiagonal' fun k ↦ (1 : Matrix (Fin (l k)) (Fin (l k)) ℂ) ⊗ₖ Dr k g)
    (hLk : ∀ g, L g = blockDiagonal' fun k ↦ Dl k g ⊗ₖ (1 : Matrix (Fin (r k)) (Fin (r k)) ℂ))
    (hX : ∀ g, (X g : Matrix _ _ ℂ) =
      blockDiagonal' fun a ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ))
    (hR : ∀ g i, ∑ j, R g i j • B j = B i * X g)
    (hL : ∀ g i, ∑ j, L g i j • B j = (↑(X g)⁻¹ : Matrix _ _ ℂ) * B i) (a : A) :
    ∃ k, ∃ (P : Matrix (Fin (l k)) (Fin (x a)) ℂ) (Q : Matrix (Fin (x a)) (Fin (l k)) ℂ),
      P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Dl k g * P = P * (↑(Xa a g)⁻¹ : Matrix _ _ ℂ)ᵀ := by
  by_contra hcon
  push Not at hcon
  let μ₀ : Fin (x a) := ⟨0, hx a⟩
  have hrow : ∀ i c, B i ⟨a, μ₀⟩ c = 0 := by
    rintro ⟨k, p⟩ ⟨b, ν⟩
    rcases sector_block_eq_zero_or_equiv hDl hDr hXa hRk hLk hX hR hL k a b with
      h | ⟨-, P, Q, hPQ, hQP, h⟩
    · exact h p μ₀ ν
    · obtain ⟨g, hg⟩ := hcon k P Q hPQ hQP
      exact absurd (h g) hg
  have h0 : single (⟨a, μ₀⟩ : Σ c, Fin (x c)) (⟨a, μ₀⟩ : Σ c, Fin (x c)) (1 : ℂ) = 0 :=
    eq_of_forall_mul_letter_eq hB fun i ↦ by
      ext s t
      by_cases hs : s = ⟨a, μ₀⟩
      · subst hs
        simp [hrow]
      · simp [hs]
  simpa using congrFun (congrFun h0 ⟨a, μ₀⟩) ⟨a, μ₀⟩

/-- **Proposition `prop:BstructGeneral`, item 3.** For a normal tensor `B`, every virtual block
`a` has a physical sector `k` with `X^a ≅ D^{r_k}`: otherwise the columns of the block `a` of
every matrix `B^i` vanish. Source: arXiv:1708.00362v2, `prop:BstructGeneral` (line 1017), item 3
of the proof (lines 2041–2042). -/
theorem exists_sector_equiv (hB : Kraus.IsNBlkInjective B (N + 1)) (hx : ∀ a, 0 < x a)
    (hDl : ∀ k, IsIrreducibleAction (Dl k)) (hDr : ∀ k, IsIrreducibleAction (Dr k))
    (hXa : ∀ a, IsIrreducibleAction fun g ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ))
    (hRk : ∀ g, R g = blockDiagonal' fun k ↦ (1 : Matrix (Fin (l k)) (Fin (l k)) ℂ) ⊗ₖ Dr k g)
    (hLk : ∀ g, L g = blockDiagonal' fun k ↦ Dl k g ⊗ₖ (1 : Matrix (Fin (r k)) (Fin (r k)) ℂ))
    (hX : ∀ g, (X g : Matrix _ _ ℂ) =
      blockDiagonal' fun a ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ))
    (hR : ∀ g i, ∑ j, R g i j • B j = B i * X g)
    (hL : ∀ g i, ∑ j, L g i j • B j = (↑(X g)⁻¹ : Matrix _ _ ℂ) * B i) (b : A) :
    ∃ k, ∃ (P : Matrix (Fin (r k)) (Fin (x b)) ℂ) (Q : Matrix (Fin (x b)) (Fin (r k)) ℂ),
      P * Q = 1 ∧ Q * P = 1 ∧
        ∀ g, Dr k g * P = P * (Xa b g : Matrix (Fin (x b)) (Fin (x b)) ℂ) := by
  by_contra hcon
  push Not at hcon
  let ν₀ : Fin (x b) := ⟨0, hx b⟩
  have hcol : ∀ i c, B i c ⟨b, ν₀⟩ = 0 := by
    rintro ⟨k, p⟩ ⟨a, μ⟩
    rcases sector_block_eq_zero_or_equiv hDl hDr hXa hRk hLk hX hR hL k a b with
      h | ⟨⟨P, Q, hPQ, hQP, h⟩, -⟩
    · exact h p μ ν₀
    · obtain ⟨g, hg⟩ := hcon k P Q hPQ hQP
      exact absurd (h g) hg
  have h0 : single (⟨b, ν₀⟩ : Σ c, Fin (x c)) (⟨b, ν₀⟩ : Σ c, Fin (x c)) (1 : ℂ) = 0 :=
    eq_of_forall_letter_mul_eq hB fun i ↦ by
      ext s t
      by_cases ht : t = ⟨b, ν₀⟩
      · subst ht
        simp [hcol]
      · simp [ht]
  simpa using congrFun (congrFun h0 ⟨b, ν₀⟩) ⟨b, ν₀⟩

end BlockStructure

end MPS

end LGT
