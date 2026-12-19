/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.GaugeTensorBlockStructure
import LGTLean.States.PureGaugeSymmetryCF

/-!
# Block structure of a gauge-field tensor in canonical form

Proposition `prop:BstructGeneral` for every block `B_j` of a canonical form
`B = ⊕_j ⊕_q μ_{j,q} B_j` with the local symmetry of `def:BBSymm`. By Theorem
`thm:OnlyFieldGaugeGroup` (`LGT.MPS.basis_exists_gl_of_pair_invariant`) the block `B_j`
transforms as `𝓡(g) · B_j = B_j X_j(g)` and `𝓛(g) · B_j = X_j(g)⁻¹ B_j`. Write
`X_j(g) = T⁻¹ (⊕_a X_j^a(g)) T` with irreducible `X_j^a` in a basis `T` of the bond space of the
block (`rem:Xfreedom`), and decompose the physical space as `⊕_k ℋ_{l_k} ⊗ ℋ_{r_k}` with
`𝓡(g) = ⊕_k (1 ⊗ D^{r_k}(g))` and `𝓛(g) = ⊕_k (D^{l_k}(g) ⊗ 1)` (`rem:LLRRareTensorProducts`).
Then

1. for every `k`, either `X_j^b ≅ D^{r_k}` and `(X_j^a)^∨ ≅ D^{l_k}` for some `a` and `b`, or
   `B_j` vanishes on the sector `k`;
2. for every `a` there is a `k` with `(X_j^a)^∨ ≅ D^{l_k}`;
3. for every `a` there is a `k` with `X_j^a ≅ D^{r_k}`.

The block `T B_j T⁻¹` satisfies the hypotheses of the one-block statements of
`LGTLean/States/GaugeTensorBlockStructure.lean`: it is normal (`isNBlkInjective_conj`), and the
left transformation law, with `T X_j(g)⁻¹ T⁻¹ = ⊕_a X_j^a(g)⁻¹`, follows from the local symmetry
and the uniqueness of the virtual action of a normal block. The basis change of `rem:Xfreedom` is
applied to one block only and destroys canonical form II (`rem:XshangeOfBasisOnlyAfterCF`,
line 970), which is harmless because only normality of the block is used.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, `rem:LLRRareTensorProducts`
(lines 922–937), `rem:Xfreedom` (lines 962–968) and Proposition `prop:BstructGeneral`
(line 1017, proof at lines 2006–2044).

The canonical form is TNLean's presentation `IsLeftCanonicalBNTPresentation` (the source's
`eq:BsBlockStructure`) or, in the namespace `LGT.MPS.IsLeftCanonicalBNTExpansion`, the general
expansion `eq:BNTexpansion` (line 433) with gauges `V_{j,q}` and phases on the copies, reduced to
the former as for Theorem `thm:OnlyFieldGaugeGroup` in `LGTLean/States/PureGaugeSymmetryCF.lean`;
the statements concern the basis tensors `B_j`, which the reduction leaves unchanged. The
decomposition of `X_j` is a hypothesis, stated as the transformation law
`𝓡(g) · B_j = B_j T⁻¹ (⊕_a X_j^a(g)) T`, which determines `X_j(g)`. Irreducible representations
have positive dimension, and equality of representations in the source (`rem:uniqueCoice`) is
read as equivalence. The group structure of `G` and unitarity are not used. See
`docs/paper-gaps/kmzc17_gauge_tensor_blocks.tex` and
`docs/paper-gaps/kmzc17_gauge_symmetry_normal.tex`.

The lemmas `evalWord_conj`, `isNBlkInjective_conj` and `sum_smul_conj` mention no gauge theory;
they belong in QICLean's `Kraus` layer and move there with the next QICLean pin.

## Main results

* `LGT.MPS.conj_basis_transformation` — the transformation law of `T B_j T⁻¹`.
* `LGT.MPS.basis_forall_sector_eq_zero_or_exists_equiv` — item 1 of `prop:BstructGeneral`.
* `LGT.MPS.basis_exists_sector_contragredient_equiv` — item 2.
* `LGT.MPS.basis_exists_sector_equiv` — item 3.
* `LGT.MPS.IsLeftCanonicalBNTExpansion.conj_basis_transformation`,
  `LGT.MPS.IsLeftCanonicalBNTExpansion.basis_forall_sector_eq_zero_or_exists_equiv`,
  `LGT.MPS.IsLeftCanonicalBNTExpansion.basis_exists_sector_contragredient_equiv`,
  `LGT.MPS.IsLeftCanonicalBNTExpansion.basis_exists_sector_equiv` — the same for a canonical form
  with gauges.
-/

open Matrix
open scoped Kronecker

namespace LGT

namespace MPS

open MPTensor MPSTensor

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

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- A physical action commutes with a similarity of the bond space. -/
theorem sum_smul_conj {α : Type*} [Fintype α] (c : α → ℂ) (B : α → Matrix n n ℂ) :
    ∑ j, c j • (T * B j * T') = T * (∑ j, c j • B j) * T' := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

end Similarity

section BlockStructure

variable {G K A : Type*} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]
  {l r : K → ℕ} {x : A → ℕ}
  {Dl : ∀ k, G → Matrix (Fin (l k)) (Fin (l k)) ℂ}
  {Dr : ∀ k, G → Matrix (Fin (r k)) (Fin (r k)) ℂ}
  {Xa : ∀ a, G → GL (Fin (x a)) ℂ}
  {R L : G → Matrix (Σ k, Fin (l k) × Fin (r k)) (Σ k, Fin (l k) × Fin (r k)) ℂ}
  {P : SectorDecomposition (Σ k, Fin (l k) × Fin (r k))} {j : Fin P.basisCount}
  {T : Matrix (Σ a, Fin (x a)) (Fin (P.basisDim j)) ℂ}
  {T' : Matrix (Fin (P.basisDim j)) (Σ a, Fin (x a)) ℂ}

omit [DecidableEq K] in
/-- **The transformation law of one block in a basis adapted to `X_j = ⊕_a X_j^a`.** Let the
local symmetry `𝓡(g) ⊗ 𝓛(g)` fix the matrix product vectors of a canonical form, and let the
block `B_j` satisfy `𝓡(g) · B_j = B_j T' (⊕_a X^a(g)) T` with `T T' = 1` and `T' T = 1`. Then
`T B_j T'` transforms by `X(g) = ⊕_a X^a(g)` on the right under `𝓡(g)` and by `X(g)⁻¹` on the
left under `𝓛(g)`. Source: arXiv:1708.00362v2, `thm:OnlyFieldGaugeGroup` (line 848) and
`rem:Xfreedom` (lines 962–968). -/
theorem conj_basis_transformation (hCF : IsLeftCanonicalBNTPresentation P)
    (hsym : ∀ (g : G) (n : ℕ) (i k : Σ k, Fin (l k) × Fin (r k))
      (w : Fin n → Σ k, Fin (l k) × Fin (r k)),
      ∑ i', ∑ k', R g i i' * L g k k' * mpv P.toTensor (Fin.cons i' (Fin.cons k' w)) =
        mpv P.toTensor (Fin.cons i (Fin.cons k w)))
    (hTT' : T * T' = 1) (hT'T : T' * T = 1)
    (hRj : ∀ g i, ∑ i', R g i i' • P.basis j i' =
      P.basis j i *
        (T' * blockDiagonal' (fun a ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ)) * T)) :
    ∃ X : G → GL (Σ a, Fin (x a)) ℂ,
      (∀ g, (X g : Matrix _ _ ℂ) =
        blockDiagonal' fun a ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ)) ∧
      (∀ g i, ∑ i', R g i i' • (T * P.basis j i' * T') =
        T * P.basis j i * T' * (X g : Matrix (Σ a, Fin (x a)) (Σ a, Fin (x a)) ℂ)) ∧
      (∀ g i, ∑ i', L g i i' • (T * P.basis j i' * T') =
        (↑(X g)⁻¹ : Matrix _ _ ℂ) * (T * P.basis j i * T')) := by
  set Xb : G → Matrix (Σ a, Fin (x a)) (Σ a, Fin (x a)) ℂ :=
    fun g ↦ blockDiagonal' fun a ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ) with hXb
  set Yb : G → Matrix (Σ a, Fin (x a)) (Σ a, Fin (x a)) ℂ :=
    fun g ↦ blockDiagonal' fun a ↦ (↑(Xa a g)⁻¹ : Matrix (Fin (x a)) (Fin (x a)) ℂ) with hYb
  have hXY : ∀ g, Xb g * Yb g = 1 := fun g ↦ by
    simp only [hXb, hYb, ← blockDiagonal'_mul, Units.mul_inv]
    exact blockDiagonal'_one
  have hYX : ∀ g, Yb g * Xb g = 1 := fun g ↦ by
    simp only [hXb, hYb, ← blockDiagonal'_mul, Units.inv_mul]
    exact blockDiagonal'_one
  obtain ⟨p, hp, hInj⟩ := hCF.exists_common_basis_isNBlkInjective
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  refine ⟨fun g ↦ ⟨Xb g, Yb g, hXY g, hYX g⟩, fun _ ↦ rfl, fun g i ↦ ?_, fun g i ↦ ?_⟩
  · change _ = _ * Xb g
    rw [sum_smul_conj, hRj]
    simp only [Matrix.mul_assoc]
    rw [hTT', Matrix.mul_one]
  · change _ = Yb g * _
    obtain ⟨X₀, hR₀, hL₀⟩ := basis_exists_gl_of_pair_invariant hCF (R g) (L g) (hsym g) j
    have hX₀ : (X₀ : Matrix _ _ ℂ) = T' * Xb g * T :=
      eq_of_forall_letter_mul_eq (hInj j) fun i ↦ by rw [← hR₀ i, hRj g i]
    have hinv : (↑X₀⁻¹ : Matrix _ _ ℂ) = T' * Yb g * T := by
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [hX₀]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc T T', hTT', Matrix.one_mul, ← Matrix.mul_assoc (Xb g), hXY,
        Matrix.one_mul, hT'T]
    rw [sum_smul_conj, hL₀, hinv]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T', hTT', Matrix.one_mul]

/-- **Proposition `prop:BstructGeneral`, item 1, for a canonical form.** For every physical
sector `k`, either `X_j^b ≅ D^{r_k}` and `(X_j^a)^∨ ≅ D^{l_k}` for some virtual blocks `a` and
`b` of the block `j`, or `B_j` vanishes on the sector `k`. Source: arXiv:1708.00362v2,
`prop:BstructGeneral` (line 1017), item 1 of the proof (lines 2036–2038). -/
theorem basis_forall_sector_eq_zero_or_exists_equiv (hCF : IsLeftCanonicalBNTPresentation P)
    (hDl : ∀ k, IsIrreducibleAction (Dl k)) (hDr : ∀ k, IsIrreducibleAction (Dr k))
    (hXa : ∀ a, IsIrreducibleAction fun g ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ))
    (hRk : ∀ g, R g = blockDiagonal' fun k ↦ (1 : Matrix (Fin (l k)) (Fin (l k)) ℂ) ⊗ₖ Dr k g)
    (hLk : ∀ g, L g = blockDiagonal' fun k ↦ Dl k g ⊗ₖ (1 : Matrix (Fin (r k)) (Fin (r k)) ℂ))
    (hsym : ∀ (g : G) (n : ℕ) (i k : Σ k, Fin (l k) × Fin (r k))
      (w : Fin n → Σ k, Fin (l k) × Fin (r k)),
      ∑ i', ∑ k', R g i i' * L g k k' * mpv P.toTensor (Fin.cons i' (Fin.cons k' w)) =
        mpv P.toTensor (Fin.cons i (Fin.cons k w)))
    (hTT' : T * T' = 1) (hT'T : T' * T = 1)
    (hRj : ∀ g i, ∑ i', R g i i' • P.basis j i' =
      P.basis j i *
        (T' * blockDiagonal' (fun a ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ)) * T)) (k : K) :
    (∀ p : Fin (l k) × Fin (r k), P.basis j ⟨k, p⟩ = 0) ∨
      ∃ a b, (∃ (Q : Matrix (Fin (r k)) (Fin (x b)) ℂ) (Q' : Matrix (Fin (x b)) (Fin (r k)) ℂ),
        Q * Q' = 1 ∧ Q' * Q = 1 ∧
        ∀ g, Dr k g * Q = Q * (Xa b g : Matrix (Fin (x b)) (Fin (x b)) ℂ)) ∧
      ∃ (Q : Matrix (Fin (l k)) (Fin (x a)) ℂ) (Q' : Matrix (Fin (x a)) (Fin (l k)) ℂ),
        Q * Q' = 1 ∧ Q' * Q = 1 ∧ ∀ g, Dl k g * Q = Q * (↑(Xa a g)⁻¹ : Matrix _ _ ℂ)ᵀ := by
  obtain ⟨X, hX, hR, hL⟩ := conj_basis_transformation hCF hsym hTT' hT'T hRj
  refine (forall_sector_eq_zero_or_exists_equiv hDl hDr hXa hRk hLk hX hR hL k).imp_left
    fun h p ↦ ?_
  have hp := h p
  calc P.basis j ⟨k, p⟩ = T' * (T * P.basis j ⟨k, p⟩ * T') * T := by
        simp only [← Matrix.mul_assoc, hT'T, Matrix.one_mul]
        rw [Matrix.mul_assoc, hT'T, Matrix.mul_one]
    _ = 0 := by rw [hp, Matrix.mul_zero, Matrix.zero_mul]

/-- **Proposition `prop:BstructGeneral`, item 2, for a canonical form.** Every virtual block `a`
of the block `j` has a physical sector `k` with `(X_j^a)^∨ ≅ D^{l_k}`. Source:
arXiv:1708.00362v2, `prop:BstructGeneral` (line 1017), item 2 of the proof (lines 2039–2040). -/
theorem basis_exists_sector_contragredient_equiv (hCF : IsLeftCanonicalBNTPresentation P)
    (hDl : ∀ k, IsIrreducibleAction (Dl k)) (hDr : ∀ k, IsIrreducibleAction (Dr k))
    (hXa : ∀ a, IsIrreducibleAction fun g ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ))
    (hRk : ∀ g, R g = blockDiagonal' fun k ↦ (1 : Matrix (Fin (l k)) (Fin (l k)) ℂ) ⊗ₖ Dr k g)
    (hLk : ∀ g, L g = blockDiagonal' fun k ↦ Dl k g ⊗ₖ (1 : Matrix (Fin (r k)) (Fin (r k)) ℂ))
    (hsym : ∀ (g : G) (n : ℕ) (i k : Σ k, Fin (l k) × Fin (r k))
      (w : Fin n → Σ k, Fin (l k) × Fin (r k)),
      ∑ i', ∑ k', R g i i' * L g k k' * mpv P.toTensor (Fin.cons i' (Fin.cons k' w)) =
        mpv P.toTensor (Fin.cons i (Fin.cons k w)))
    (hTT' : T * T' = 1) (hT'T : T' * T = 1)
    (hRj : ∀ g i, ∑ i', R g i i' • P.basis j i' =
      P.basis j i *
        (T' * blockDiagonal' (fun a ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ)) * T))
    (hx : ∀ a, 0 < x a) (a : A) :
    ∃ k, ∃ (Q : Matrix (Fin (l k)) (Fin (x a)) ℂ) (Q' : Matrix (Fin (x a)) (Fin (l k)) ℂ),
      Q * Q' = 1 ∧ Q' * Q = 1 ∧ ∀ g, Dl k g * Q = Q * (↑(Xa a g)⁻¹ : Matrix _ _ ℂ)ᵀ := by
  obtain ⟨p, hp, hInj⟩ := hCF.exists_common_basis_isNBlkInjective
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨X, hX, hR, hL⟩ := conj_basis_transformation hCF hsym hTT' hT'T hRj
  exact exists_sector_contragredient_equiv (isNBlkInjective_conj hTT' hT'T (hInj j)) hx hDl hDr
    hXa hRk hLk hX hR hL a

/-- **Proposition `prop:BstructGeneral`, item 3, for a canonical form.** Every virtual block `b`
of the block `j` has a physical sector `k` with `X_j^b ≅ D^{r_k}`. Source: arXiv:1708.00362v2,
`prop:BstructGeneral` (line 1017), item 3 of the proof (lines 2041–2042). -/
theorem basis_exists_sector_equiv (hCF : IsLeftCanonicalBNTPresentation P)
    (hDl : ∀ k, IsIrreducibleAction (Dl k)) (hDr : ∀ k, IsIrreducibleAction (Dr k))
    (hXa : ∀ a, IsIrreducibleAction fun g ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ))
    (hRk : ∀ g, R g = blockDiagonal' fun k ↦ (1 : Matrix (Fin (l k)) (Fin (l k)) ℂ) ⊗ₖ Dr k g)
    (hLk : ∀ g, L g = blockDiagonal' fun k ↦ Dl k g ⊗ₖ (1 : Matrix (Fin (r k)) (Fin (r k)) ℂ))
    (hsym : ∀ (g : G) (n : ℕ) (i k : Σ k, Fin (l k) × Fin (r k))
      (w : Fin n → Σ k, Fin (l k) × Fin (r k)),
      ∑ i', ∑ k', R g i i' * L g k k' * mpv P.toTensor (Fin.cons i' (Fin.cons k' w)) =
        mpv P.toTensor (Fin.cons i (Fin.cons k w)))
    (hTT' : T * T' = 1) (hT'T : T' * T = 1)
    (hRj : ∀ g i, ∑ i', R g i i' • P.basis j i' =
      P.basis j i *
        (T' * blockDiagonal' (fun a ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ)) * T))
    (hx : ∀ a, 0 < x a) (b : A) :
    ∃ k, ∃ (Q : Matrix (Fin (r k)) (Fin (x b)) ℂ) (Q' : Matrix (Fin (x b)) (Fin (r k)) ℂ),
      Q * Q' = 1 ∧ Q' * Q = 1 ∧
        ∀ g, Dr k g * Q = Q * (Xa b g : Matrix (Fin (x b)) (Fin (x b)) ℂ) := by
  obtain ⟨p, hp, hInj⟩ := hCF.exists_common_basis_isNBlkInjective
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨X, hX, hR, hL⟩ := conj_basis_transformation hCF hsym hTT' hT'T hRj
  exact exists_sector_equiv (isNBlkInjective_conj hTT' hT'T (hInj j)) hx hDl hDr hXa hRk hLk hX
    hR hL b

section Gauges

/-! ### A canonical form with gauges

The statements above for a canonical form `copySum P C = ⊕_j ⊕_q μ_{j,q} C_{j,q}` with
`C_{j,q} = e^{iφ_{j,q}} V_{j,q}⁻¹ B_j V_{j,q}` (`eq:BNTexpansion`, line 433), derived from the
left-canonical presentation through
`LGT.MPS.IsLeftCanonicalBNTExpansion.exists_presentation_mpv_eq`. They concern the basis
tensors `B_j`, which are unchanged. -/

variable {C : (p : Σ j, Fin (P.copies j)) →
  MPTensor (Σ k, Fin (l k) × Fin (r k)) (Fin (P.basisDim p.1))}

namespace IsLeftCanonicalBNTExpansion

omit [DecidableEq K] in
/-- **The transformation law of one block in a basis adapted to `X_j = ⊕_a X_j^a`.** Let the
local symmetry `𝓡(g) ⊗ 𝓛(g)` fix the matrix product vectors of a canonical form with gauges,
and let the basis tensor `B_j` satisfy `𝓡(g) · B_j = B_j T' (⊕_a X^a(g)) T` with `T T' = 1` and
`T' T = 1`. Then `T B_j T'` transforms by `X(g) = ⊕_a X^a(g)` on the right under `𝓡(g)` and by
`X(g)⁻¹` on the left under `𝓛(g)`. Source: arXiv:1708.00362v2, `thm:OnlyFieldGaugeGroup`
(line 848), `rem:Xfreedom` (lines 962–968) and `eq:BNTexpansion` (line 433). -/
theorem conj_basis_transformation (hE : IsLeftCanonicalBNTExpansion P C)
    (hsym : ∀ (g : G) (n : ℕ) (i k : Σ k, Fin (l k) × Fin (r k))
      (w : Fin n → Σ k, Fin (l k) × Fin (r k)),
      ∑ i', ∑ k', R g i i' * L g k k' * mpv (copySum P C) (Fin.cons i' (Fin.cons k' w)) =
        mpv (copySum P C) (Fin.cons i (Fin.cons k w)))
    (hTT' : T * T' = 1) (hT'T : T' * T = 1)
    (hRj : ∀ g i, ∑ i', R g i i' • P.basis j i' =
      P.basis j i *
        (T' * blockDiagonal' (fun a ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ)) * T)) :
    ∃ X : G → GL (Σ a, Fin (x a)) ℂ,
      (∀ g, (X g : Matrix _ _ ℂ) =
        blockDiagonal' fun a ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ)) ∧
      (∀ g i, ∑ i', R g i i' • (T * P.basis j i' * T') =
        T * P.basis j i * T' * (X g : Matrix (Σ a, Fin (x a)) (Σ a, Fin (x a)) ℂ)) ∧
      (∀ g i, ∑ i', L g i i' • (T * P.basis j i' * T') =
        (↑(X g)⁻¹ : Matrix _ _ ℂ) * (T * P.basis j i * T')) := by
  obtain ⟨ζ, hζ, hP, hmpv⟩ := hE.exists_presentation_mpv_eq
  simp only [hmpv] at hsym
  exact _root_.LGT.MPS.conj_basis_transformation (P := mulWeights P ζ hζ) hP hsym hTT' hT'T hRj

/-- **Proposition `prop:BstructGeneral`, item 1, for a canonical form with gauges.** For every
physical sector `k`, either `X_j^b ≅ D^{r_k}` and `(X_j^a)^∨ ≅ D^{l_k}` for some virtual blocks
`a` and `b` of the block `j`, or `B_j` vanishes on the sector `k`. Source: arXiv:1708.00362v2,
`prop:BstructGeneral` (line 1017), item 1 of the proof (lines 2036–2038). -/
theorem basis_forall_sector_eq_zero_or_exists_equiv (hE : IsLeftCanonicalBNTExpansion P C)
    (hDl : ∀ k, IsIrreducibleAction (Dl k)) (hDr : ∀ k, IsIrreducibleAction (Dr k))
    (hXa : ∀ a, IsIrreducibleAction fun g ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ))
    (hRk : ∀ g, R g = blockDiagonal' fun k ↦ (1 : Matrix (Fin (l k)) (Fin (l k)) ℂ) ⊗ₖ Dr k g)
    (hLk : ∀ g, L g = blockDiagonal' fun k ↦ Dl k g ⊗ₖ (1 : Matrix (Fin (r k)) (Fin (r k)) ℂ))
    (hsym : ∀ (g : G) (n : ℕ) (i k : Σ k, Fin (l k) × Fin (r k))
      (w : Fin n → Σ k, Fin (l k) × Fin (r k)),
      ∑ i', ∑ k', R g i i' * L g k k' * mpv (copySum P C) (Fin.cons i' (Fin.cons k' w)) =
        mpv (copySum P C) (Fin.cons i (Fin.cons k w)))
    (hTT' : T * T' = 1) (hT'T : T' * T = 1)
    (hRj : ∀ g i, ∑ i', R g i i' • P.basis j i' =
      P.basis j i *
        (T' * blockDiagonal' (fun a ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ)) * T)) (k : K) :
    (∀ p : Fin (l k) × Fin (r k), P.basis j ⟨k, p⟩ = 0) ∨
      ∃ a b, (∃ (Q : Matrix (Fin (r k)) (Fin (x b)) ℂ) (Q' : Matrix (Fin (x b)) (Fin (r k)) ℂ),
        Q * Q' = 1 ∧ Q' * Q = 1 ∧
        ∀ g, Dr k g * Q = Q * (Xa b g : Matrix (Fin (x b)) (Fin (x b)) ℂ)) ∧
      ∃ (Q : Matrix (Fin (l k)) (Fin (x a)) ℂ) (Q' : Matrix (Fin (x a)) (Fin (l k)) ℂ),
        Q * Q' = 1 ∧ Q' * Q = 1 ∧ ∀ g, Dl k g * Q = Q * (↑(Xa a g)⁻¹ : Matrix _ _ ℂ)ᵀ := by
  obtain ⟨ζ, hζ, hP, hmpv⟩ := hE.exists_presentation_mpv_eq
  simp only [hmpv] at hsym
  exact _root_.LGT.MPS.basis_forall_sector_eq_zero_or_exists_equiv (P := mulWeights P ζ hζ) hP hDl
    hDr hXa hRk hLk hsym hTT' hT'T hRj k

/-- **Proposition `prop:BstructGeneral`, item 2, for a canonical form with gauges.** Every virtual
block `a` of the block `j` has a physical sector `k` with `(X_j^a)^∨ ≅ D^{l_k}`. Source:
arXiv:1708.00362v2, `prop:BstructGeneral` (line 1017), item 2 of the proof (lines 2039–2040). -/
theorem basis_exists_sector_contragredient_equiv (hE : IsLeftCanonicalBNTExpansion P C)
    (hDl : ∀ k, IsIrreducibleAction (Dl k)) (hDr : ∀ k, IsIrreducibleAction (Dr k))
    (hXa : ∀ a, IsIrreducibleAction fun g ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ))
    (hRk : ∀ g, R g = blockDiagonal' fun k ↦ (1 : Matrix (Fin (l k)) (Fin (l k)) ℂ) ⊗ₖ Dr k g)
    (hLk : ∀ g, L g = blockDiagonal' fun k ↦ Dl k g ⊗ₖ (1 : Matrix (Fin (r k)) (Fin (r k)) ℂ))
    (hsym : ∀ (g : G) (n : ℕ) (i k : Σ k, Fin (l k) × Fin (r k))
      (w : Fin n → Σ k, Fin (l k) × Fin (r k)),
      ∑ i', ∑ k', R g i i' * L g k k' * mpv (copySum P C) (Fin.cons i' (Fin.cons k' w)) =
        mpv (copySum P C) (Fin.cons i (Fin.cons k w)))
    (hTT' : T * T' = 1) (hT'T : T' * T = 1)
    (hRj : ∀ g i, ∑ i', R g i i' • P.basis j i' =
      P.basis j i *
        (T' * blockDiagonal' (fun a ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ)) * T))
    (hx : ∀ a, 0 < x a) (a : A) :
    ∃ k, ∃ (Q : Matrix (Fin (l k)) (Fin (x a)) ℂ) (Q' : Matrix (Fin (x a)) (Fin (l k)) ℂ),
      Q * Q' = 1 ∧ Q' * Q = 1 ∧ ∀ g, Dl k g * Q = Q * (↑(Xa a g)⁻¹ : Matrix _ _ ℂ)ᵀ := by
  obtain ⟨ζ, hζ, hP, hmpv⟩ := hE.exists_presentation_mpv_eq
  simp only [hmpv] at hsym
  exact _root_.LGT.MPS.basis_exists_sector_contragredient_equiv (P := mulWeights P ζ hζ) hP hDl hDr
    hXa hRk hLk hsym hTT' hT'T hRj hx a

/-- **Proposition `prop:BstructGeneral`, item 3, for a canonical form with gauges.** Every virtual
block `b` of the block `j` has a physical sector `k` with `X_j^b ≅ D^{r_k}`. Source:
arXiv:1708.00362v2, `prop:BstructGeneral` (line 1017), item 3 of the proof (lines 2041–2042). -/
theorem basis_exists_sector_equiv (hE : IsLeftCanonicalBNTExpansion P C)
    (hDl : ∀ k, IsIrreducibleAction (Dl k)) (hDr : ∀ k, IsIrreducibleAction (Dr k))
    (hXa : ∀ a, IsIrreducibleAction fun g ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ))
    (hRk : ∀ g, R g = blockDiagonal' fun k ↦ (1 : Matrix (Fin (l k)) (Fin (l k)) ℂ) ⊗ₖ Dr k g)
    (hLk : ∀ g, L g = blockDiagonal' fun k ↦ Dl k g ⊗ₖ (1 : Matrix (Fin (r k)) (Fin (r k)) ℂ))
    (hsym : ∀ (g : G) (n : ℕ) (i k : Σ k, Fin (l k) × Fin (r k))
      (w : Fin n → Σ k, Fin (l k) × Fin (r k)),
      ∑ i', ∑ k', R g i i' * L g k k' * mpv (copySum P C) (Fin.cons i' (Fin.cons k' w)) =
        mpv (copySum P C) (Fin.cons i (Fin.cons k w)))
    (hTT' : T * T' = 1) (hT'T : T' * T = 1)
    (hRj : ∀ g i, ∑ i', R g i i' • P.basis j i' =
      P.basis j i *
        (T' * blockDiagonal' (fun a ↦ (Xa a g : Matrix (Fin (x a)) (Fin (x a)) ℂ)) * T))
    (hx : ∀ a, 0 < x a) (b : A) :
    ∃ k, ∃ (Q : Matrix (Fin (r k)) (Fin (x b)) ℂ) (Q' : Matrix (Fin (x b)) (Fin (r k)) ℂ),
      Q * Q' = 1 ∧ Q' * Q = 1 ∧
        ∀ g, Dr k g * Q = Q * (Xa b g : Matrix (Fin (x b)) (Fin (x b)) ℂ) := by
  obtain ⟨ζ, hζ, hP, hmpv⟩ := hE.exists_presentation_mpv_eq
  simp only [hmpv] at hsym
  exact _root_.LGT.MPS.basis_exists_sector_equiv (P := mulWeights P ζ hζ) hP hDl hDr hXa hRk hLk
    hsym hTT' hT'T hRj hx b

end IsLeftCanonicalBNTExpansion

end Gauges

end BlockStructure

end MPS

end LGT
