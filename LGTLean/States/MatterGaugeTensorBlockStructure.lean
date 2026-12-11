/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.GaugeTensorBlockStructure

/-!
# Block structure of the gauge-field tensor beside matter

In a matrix product state of matter and gauge field, the matter tensor `A` has components
`A^i` (matrices `D₁ × D₂`) and the gauge-field tensor `B` components `B^j` (matrices `D₂ × D₁`).
When `AB` and `BA` are normal, Theorem `thm:VirtualGroupTrans` gives `𝓡(g) · B = B X(g)` and
`𝓛(g) · B = Y(g)⁻¹ B` (`eq:BRightGroupTrans`), with `X` on `ℂ^{D₁}` and `Y` on `ℂ^{D₂}`; unlike
the pure gauge case (Proposition `prop:BstructGeneral`), `X` and `Y` need not agree. Decompose
the physical space as `⊕_k ℋ_{l_k} ⊗ ℋ_{r_k}`, with `𝓡(g) = ⊕_k (1 ⊗ D^{r_k}(g))` and
`𝓛(g) = ⊕_k (D^{l_k}(g) ⊗ 1)`, and the virtual spaces with `X = ⊕_b X^b` and `Y = ⊕_a Y^a`
(`rem:XYfreedom`), all irreducible. Proposition `prop:RXLYconnectionNormal`:

1. for every `k`, either `X^b ≅ D^{r_k}` and `(Y^a)^∨ ≅ D^{l_k}` for some `a` and `b`, or `B`
   vanishes on the sector `k`;
2. for every `a` there is a `k` with `(Y^a)^∨ ≅ D^{l_k}`;
3. for every `b` there is a `k` with `X^b ≅ D^{r_k}`.

Here `(Y^a)^∨(g) = (Y^a(g)⁻¹)ᵀ` is the contragredient, the complex conjugate `\overline{Y^a(g)}`
of the source for unitary `Y^a(g)` (`LGT.MPS.inv_transpose_eq_map_conj`). The block of `B` in the
sector `k`, the row block `a` and the column block `b` is an elementary block for `X^b` and
`Y^a`, so Proposition `prop:ElemBBlock` applies to it (`LGT.MPS.sector_block_eq_zero_or_equiv₂`).
Items 2 and 3 use normality: a row `⟨a, μ⟩` vanishing in every `B^j` vanishes in every letter
`B^j A^i` of `BA`, and a column `⟨b, ν⟩` vanishing in every `B^j` vanishes in every letter
`A^i B^j` of `AB`.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, `eq:BRightGroupTrans`
(line 1126), `rem:XYfreedom` (lines 1182–1189) and Proposition `prop:RXLYconnectionNormal`
(line 1215, proof at lines 2402–2411).

The hypotheses are those of the source or weaker: normality of `AB` and `BA` is used only as
block injectivity, and the multipliers and the group structure are not used. Relations between
representations are linear equivalences, as for Proposition `prop:ElemBBlock`; the source's
items 2 and 3 cite normality of `AB` and of `BA` respectively, while the zero row of item 2
contradicts normality of `BA` and the zero column of item 3 that of `AB` (the source assumes
both). See `docs/paper-gaps/kmzc17_gauge_tensor_blocks.tex`.

## Main results

* `LGT.MPS.forall_sector_eq_zero_or_exists_equiv₂` — item 1 of `prop:RXLYconnectionNormal`.
* `LGT.MPS.exists_sector_contragredient_equiv₂` — item 2.
* `LGT.MPS.exists_sector_equiv₂` — item 3.
-/

open Matrix
open scoped Kronecker

namespace LGT

namespace MPS

variable {G K 𝔄 𝔅 α : Type*} [Fintype K] [DecidableEq K] [Fintype 𝔄] [DecidableEq 𝔄]
  [Fintype 𝔅] [DecidableEq 𝔅] [Finite α] {l r : K → ℕ} {y : 𝔄 → ℕ} {x : 𝔅 → ℕ}
  {Dl : ∀ k, G → Matrix (Fin (l k)) (Fin (l k)) ℂ} {Dr : ∀ k, G → Matrix (Fin (r k)) (Fin (r k)) ℂ}
  {Ya : ∀ a, G → GL (Fin (y a)) ℂ} {Xb : ∀ b, G → Matrix (Fin (x b)) (Fin (x b)) ℂ}
  {R L : G → Matrix (Σ k, Fin (l k) × Fin (r k)) (Σ k, Fin (l k) × Fin (r k)) ℂ}
  {X : G → Matrix (Σ b, Fin (x b)) (Σ b, Fin (x b)) ℂ} {Y : G → GL (Σ a, Fin (y a)) ℂ}
  {B : (Σ k, Fin (l k) × Fin (r k)) → Matrix (Σ a, Fin (y a)) (Σ b, Fin (x b)) ℂ}
  {A : α → Matrix (Σ b, Fin (x b)) (Σ a, Fin (y a)) ℂ}

/-- **Proposition `prop:RXLYconnectionNormal`, item 1.** For every physical sector `k`, either
some virtual blocks satisfy `X^b ≅ D^{r_k}` and `(Y^a)^∨ ≅ D^{l_k}`, or `B` vanishes on the
sector `k`. Normality is not used. Source: arXiv:1708.00362v2, `prop:RXLYconnectionNormal`
(line 1215), item 1 of the proof (lines 2404–2405). -/
theorem forall_sector_eq_zero_or_exists_equiv₂
    (hDl : ∀ k, IsIrreducibleAction (Dl k)) (hDr : ∀ k, IsIrreducibleAction (Dr k))
    (hXb : ∀ b, IsIrreducibleAction (Xb b))
    (hYa : ∀ a, IsIrreducibleAction fun g ↦ (Ya a g : Matrix (Fin (y a)) (Fin (y a)) ℂ))
    (hRk : ∀ g, R g = blockDiagonal' fun k ↦ (1 : Matrix (Fin (l k)) (Fin (l k)) ℂ) ⊗ₖ Dr k g)
    (hLk : ∀ g, L g = blockDiagonal' fun k ↦ Dl k g ⊗ₖ (1 : Matrix (Fin (r k)) (Fin (r k)) ℂ))
    (hX : ∀ g, X g = blockDiagonal' fun b ↦ Xb b g)
    (hY : ∀ g, (Y g : Matrix _ _ ℂ) =
      blockDiagonal' fun a ↦ (Ya a g : Matrix (Fin (y a)) (Fin (y a)) ℂ))
    (hR : ∀ g i, ∑ j, R g i j • B j = B i * X g)
    (hL : ∀ g i, ∑ j, L g i j • B j = (↑(Y g)⁻¹ : Matrix _ _ ℂ) * B i) (k : K) :
    (∀ p : Fin (l k) × Fin (r k), B ⟨k, p⟩ = 0) ∨
      ∃ a b, (∃ (P : Matrix (Fin (r k)) (Fin (x b)) ℂ) (Q : Matrix (Fin (x b)) (Fin (r k)) ℂ),
        P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Dr k g * P = P * Xb b g) ∧
      ∃ (P : Matrix (Fin (l k)) (Fin (y a)) ℂ) (Q : Matrix (Fin (y a)) (Fin (l k)) ℂ),
        P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Dl k g * P = P * (↑(Ya a g)⁻¹ : Matrix _ _ ℂ)ᵀ := by
  by_cases h : ∀ a b, ∀ (p : Fin (l k) × Fin (r k)) (μ : Fin (y a)) (ν : Fin (x b)),
      B ⟨k, p⟩ ⟨a, μ⟩ ⟨b, ν⟩ = 0
  · exact Or.inl fun p ↦ Matrix.ext fun ⟨a, μ⟩ ⟨b, ν⟩ ↦ h a b p μ ν
  · push Not at h
    obtain ⟨a, b, p, μ, ν, hne⟩ := h
    refine Or.inr ⟨a, b, ?_⟩
    exact (sector_block_eq_zero_or_equiv₂ hDl hDr hXb hYa hRk hLk hX hY hR hL k a b).resolve_left
      fun h0 ↦ hne (h0 p μ ν)

variable {N : ℕ}

/-- **Proposition `prop:RXLYconnectionNormal`, item 2.** If `BA` is normal, every row block `a`
has a physical sector `k` with `(Y^a)^∨ ≅ D^{l_k}`: otherwise the rows of the block `a` of every
matrix `B^j` vanish, hence those of every letter `B^j A^i` of `BA`, and a word of `BA` cannot
reach the matrix unit `|a, μ⟩⟨a, μ|`. Source: arXiv:1708.00362v2, `prop:RXLYconnectionNormal`
(line 1215), item 2 of the proof (lines 2406–2407), which cites normality of `AB`. -/
theorem exists_sector_contragredient_equiv₂
    (hBA : Kraus.IsNBlkInjective (fun q : (Σ k, Fin (l k) × Fin (r k)) × α ↦ B q.1 * A q.2)
      (N + 1))
    (hy : ∀ a, 0 < y a)
    (hDl : ∀ k, IsIrreducibleAction (Dl k)) (hDr : ∀ k, IsIrreducibleAction (Dr k))
    (hXb : ∀ b, IsIrreducibleAction (Xb b))
    (hYa : ∀ a, IsIrreducibleAction fun g ↦ (Ya a g : Matrix (Fin (y a)) (Fin (y a)) ℂ))
    (hRk : ∀ g, R g = blockDiagonal' fun k ↦ (1 : Matrix (Fin (l k)) (Fin (l k)) ℂ) ⊗ₖ Dr k g)
    (hLk : ∀ g, L g = blockDiagonal' fun k ↦ Dl k g ⊗ₖ (1 : Matrix (Fin (r k)) (Fin (r k)) ℂ))
    (hX : ∀ g, X g = blockDiagonal' fun b ↦ Xb b g)
    (hY : ∀ g, (Y g : Matrix _ _ ℂ) =
      blockDiagonal' fun a ↦ (Ya a g : Matrix (Fin (y a)) (Fin (y a)) ℂ))
    (hR : ∀ g i, ∑ j, R g i j • B j = B i * X g)
    (hL : ∀ g i, ∑ j, L g i j • B j = (↑(Y g)⁻¹ : Matrix _ _ ℂ) * B i) (a : 𝔄) :
    ∃ k, ∃ (P : Matrix (Fin (l k)) (Fin (y a)) ℂ) (Q : Matrix (Fin (y a)) (Fin (l k)) ℂ),
      P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Dl k g * P = P * (↑(Ya a g)⁻¹ : Matrix _ _ ℂ)ᵀ := by
  by_contra hcon
  push Not at hcon
  let μ₀ : Fin (y a) := ⟨0, hy a⟩
  have hrow : ∀ j c, B j ⟨a, μ₀⟩ c = 0 := by
    rintro ⟨k, p⟩ ⟨b, ν⟩
    rcases sector_block_eq_zero_or_equiv₂ hDl hDr hXb hYa hRk hLk hX hY hR hL k a b with
      h | ⟨-, P, Q, hPQ, hQP, h⟩
    · exact h p μ₀ ν
    · obtain ⟨g, hg⟩ := hcon k P Q hPQ hQP
      exact absurd (h g) hg
  have h0 : single (⟨a, μ₀⟩ : Σ c, Fin (y c)) (⟨a, μ₀⟩ : Σ c, Fin (y c)) (1 : ℂ) = 0 :=
    eq_of_forall_mul_letter_eq hBA fun q ↦ by
      have hB : single (⟨a, μ₀⟩ : Σ c, Fin (y c)) (⟨a, μ₀⟩ : Σ c, Fin (y c)) (1 : ℂ) * B q.1 =
          0 := by
        ext s t
        by_cases hs : s = ⟨a, μ₀⟩
        · subst hs
          simp [hrow]
        · simp [hs]
      rw [← Matrix.mul_assoc, hB, Matrix.zero_mul, Matrix.zero_mul]
  simpa using congrFun (congrFun h0 ⟨a, μ₀⟩) ⟨a, μ₀⟩

/-- **Proposition `prop:RXLYconnectionNormal`, item 3.** If `AB` is normal, every column block
`b` has a physical sector `k` with `X^b ≅ D^{r_k}`: otherwise the columns of the block `b` of
every matrix `B^j` vanish, hence those of every letter `A^i B^j` of `AB`. Source:
arXiv:1708.00362v2, `prop:RXLYconnectionNormal` (line 1215), item 3 of the proof
(lines 2408–2409), which cites normality of `BA`. -/
theorem exists_sector_equiv₂
    (hAB : Kraus.IsNBlkInjective (fun q : α × (Σ k, Fin (l k) × Fin (r k)) ↦ A q.1 * B q.2)
      (N + 1))
    (hx : ∀ b, 0 < x b)
    (hDl : ∀ k, IsIrreducibleAction (Dl k)) (hDr : ∀ k, IsIrreducibleAction (Dr k))
    (hXb : ∀ b, IsIrreducibleAction (Xb b))
    (hYa : ∀ a, IsIrreducibleAction fun g ↦ (Ya a g : Matrix (Fin (y a)) (Fin (y a)) ℂ))
    (hRk : ∀ g, R g = blockDiagonal' fun k ↦ (1 : Matrix (Fin (l k)) (Fin (l k)) ℂ) ⊗ₖ Dr k g)
    (hLk : ∀ g, L g = blockDiagonal' fun k ↦ Dl k g ⊗ₖ (1 : Matrix (Fin (r k)) (Fin (r k)) ℂ))
    (hX : ∀ g, X g = blockDiagonal' fun b ↦ Xb b g)
    (hY : ∀ g, (Y g : Matrix _ _ ℂ) =
      blockDiagonal' fun a ↦ (Ya a g : Matrix (Fin (y a)) (Fin (y a)) ℂ))
    (hR : ∀ g i, ∑ j, R g i j • B j = B i * X g)
    (hL : ∀ g i, ∑ j, L g i j • B j = (↑(Y g)⁻¹ : Matrix _ _ ℂ) * B i) (b : 𝔅) :
    ∃ k, ∃ (P : Matrix (Fin (r k)) (Fin (x b)) ℂ) (Q : Matrix (Fin (x b)) (Fin (r k)) ℂ),
      P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Dr k g * P = P * Xb b g := by
  by_contra hcon
  push Not at hcon
  let ν₀ : Fin (x b) := ⟨0, hx b⟩
  have hcol : ∀ j c, B j c ⟨b, ν₀⟩ = 0 := by
    rintro ⟨k, p⟩ ⟨a, μ⟩
    rcases sector_block_eq_zero_or_equiv₂ hDl hDr hXb hYa hRk hLk hX hY hR hL k a b with
      h | ⟨⟨P, Q, hPQ, hQP, h⟩, -⟩
    · exact h p μ ν₀
    · obtain ⟨g, hg⟩ := hcon k P Q hPQ hQP
      exact absurd (h g) hg
  have h0 : single (⟨b, ν₀⟩ : Σ c, Fin (x c)) (⟨b, ν₀⟩ : Σ c, Fin (x c)) (1 : ℂ) = 0 :=
    eq_of_forall_letter_mul_eq hAB fun q ↦ by
      have hB : B q.2 * single (⟨b, ν₀⟩ : Σ c, Fin (x c)) (⟨b, ν₀⟩ : Σ c, Fin (x c)) (1 : ℂ) =
          0 := by
        ext s t
        by_cases ht : t = ⟨b, ν₀⟩
        · subst ht
          simp [hcol]
        · simp [ht]
      rw [Matrix.mul_assoc, hB, Matrix.mul_zero, Matrix.mul_zero]
  simpa using congrFun (congrFun h0 ⟨b, ν₀⟩) ⟨b, ν₀⟩

end MPS

end LGT
