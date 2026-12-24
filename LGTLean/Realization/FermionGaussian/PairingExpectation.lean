/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.PairingAdjoint
import LGTLean.Realization.FermionGaussian.PairingOverlap

/-!
# The vacuum expectation value of four pairing exponentials

Let `a_i`, `a'_j`, `b_k`, `b'_l` be four families of modes, all different. Then

`⟨Ω| e^{Σ A_{ij} a_i a'_j} e^{Σ B_{kl} b_k b'_l} e^{Σ C_{il} a†_i b'†_l} e^{Σ D_{jk} a'†_j b†_k} |Ω⟩
  = det(A D B Cᵀ + 1)`

(`LGT.FermionFock.fockInner_one_exp_four`). The four families may have different sizes, and the
Fock space may contain other modes.

The source has `a_i = a_i(𝐤)`, `a'_j = a_j(-𝐤)`, `b_k = b_k(𝐤)`, `b'_l = b_l(-𝐤)` for a pair of
momenta `±𝐤`, and expands the exponentials. Here the two factors on the left are the adjoint of a
pairing of the modes `(a, b)` with the modes `(a', b')`, as are the two on the right, and the
overlap of two such states is `det(1 + S† T)` (`LGT.FermionFock.fockInner_exp_pairingOf`).

Nothing in this file mentions gauge theory. It belongs in QICLean, next to the fermionic Gaussian
states, and is here until its interface is settled.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 2458–2572
(Statement `lemma:expect`).
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A subset of the modes spans a smaller Fock space**: for distinct modes `g_i` there is an
isometry `B` of Fock spaces with `B |Ω⟩ = |Ω⟩` and `B c†_i = c†_{g_i} B`. -/
theorem exists_isometry_of_injective {n₀ : Type*} [Fintype n₀] [DecidableEq n₀] {g : n₀ → n}
    (hg : Function.Injective g) :
    ∃ B : Fock n₀ →ₗ[ℂ] Fock n, B 1 = 1 ∧ (∀ i x, B (cdag i x) = cdag (g i) (B x)) ∧
      ∀ x y, fockInner n (B x) (B y) = fockInner n₀ x y := by
  obtain ⟨B, h1, h2, -, h3⟩ := exists_isometry_of_isCAR (φ := fun i ↦ c (g i))
    (φ' := fun i ↦ cdag (g i)) (fun i u v ↦ fockInner_cdag_left _ u v)
    (fun i j ↦ by
      rw [c_cdag]
      simp [hg.eq_iff])
    (fun i j ↦ cdag_cdag _ _) (w := (1 : Fock n)) (fun i ↦ c_one _)
    fockInner_one_one
  exact ⟨B, h1, h2, h3⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The overlap of two pairing states of distinct modes** `a_i`, `b_j` of any Fock space:
`⟨exp(Σ S_{ij} a†_i b†_j) Ω, exp(Σ T_{ij} a†_i b†_j) Ω⟩ = det(1 + S† T)`. -/
theorem fockInner_exp_pairingOf [DecidableEq κ] {a : ι → n} {b : κ → n}
    (hab : Function.Injective (Sum.elim a b)) (S T : Matrix ι κ ℂ) :
    fockInner n (IsNilpotent.exp (pairingOf a b S) 1) (IsNilpotent.exp (pairingOf a b T) 1) =
      (1 + Sᴴ * T).det := by
  classical
  obtain ⟨B, h1, h2, h3⟩ := exists_isometry_of_injective hab
  have hq : ∀ T : Matrix ι κ ℂ, ∀ x, B (pairing T x) = pairingOf a b T (B x) := fun T x ↦ by
    simp only [pairing, pairingOf_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
      map_smul, mul_apply_eq_comp, h2, Sum.elim_inl, Sum.elim_inr]
  have hpow : ∀ (T : Matrix ι κ ℂ) (N : ℕ) x, B ((pairing T ^ N) x) =
      (pairingOf a b T ^ N) (B x) := fun T N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      intro x
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, hq]
  have hexp : ∀ T : Matrix ι κ ℂ, B (pairingState T) = IsNilpotent.exp (pairingOf a b T) 1 :=
    fun T ↦ by
      obtain ⟨k, hk⟩ := isNilpotent_pairing T
      obtain ⟨l, hl⟩ := isNilpotent_pairingOf a b T
      rw [pairingState, IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_left k l) hk),
        IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_right k l) hl)]
      simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Rat.cast_smul_eq_qsmul ℂ, ← Rat.cast_smul_eq_qsmul ℂ, map_smul, hpow, h1]
  rw [← hexp, ← hexp, h3, fockInner_pairingState]

omit [Fintype n] in
/-- Exchanging the two families of a pairing changes the sign: `Σ T_{ij} b†_j a†_i`. -/
theorem pairingOf_neg_transpose (a : ι → n) (b : κ → n) (T : Matrix ι κ ℂ) :
    pairingOf b a (-Tᵀ) = pairingOf a b T := by
  simp only [pairingOf_apply, Matrix.neg_apply, transpose_apply, neg_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eq_neg_of_add_eq_zero_left (cdag_cdag (a i) (b j)), smul_neg]

omit [Fintype n] [DecidableEq n] in
/-- The exponent `Σ_{ij} M_{ij} c_{x_i} c_{y_j}` is the adjoint of a pairing. -/
theorem sum_smul_c_mul_c (x : ι → n) (y : κ → n) (M : Matrix ι κ ℂ) :
    ∑ i, ∑ j, M i j • (c (x i) * c (y j)) = pairingOfAdj y x Mᴴ := by
  rw [pairingOfAdj, Finset.sum_comm]
  simp

/-- **Statement `lemma:expect`**: for four families of different modes,
the vacuum expectation value
`⟨e^{Σ A_{ij} a_i a'_j} e^{Σ B_{kl} b_k b'_l} e^{Σ C_{il} a†_i b'†_l} e^{Σ D_{jk} a'†_j b†_k}⟩` is
`det(A D B Cᵀ + 1)`. Source: arXiv:1507.08837, lines 2458–2572. -/
theorem fockInner_one_exp_four {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] [DecidableEq ι]
    {a : ι → n} {a' : ι' → n} {b : κ → n} {b' : κ' → n}
    (hab : Function.Injective (Sum.elim (Sum.elim a b) (Sum.elim a' b')))
    (A : Matrix ι ι' ℂ) (B : Matrix κ κ' ℂ) (C : Matrix ι κ' ℂ) (D : Matrix ι' κ ℂ) :
    fockInner n 1 (IsNilpotent.exp (∑ i, ∑ j, A i j • (c (a i) * c (a' j)))
      (IsNilpotent.exp (∑ k, ∑ l, B k l • (c (b k) * c (b' l)))
        (IsNilpotent.exp (∑ i, ∑ l, C i l • (cdag (a i) * cdag (b' l)))
          (IsNilpotent.exp (∑ j, ∑ k, D j k • (cdag (a' j) * cdag (b k))) 1)))) =
      (A * D * B * Cᵀ + 1).det := by
  classical
  have e1 : pairingOf (Sum.elim a b) (Sum.elim a' b') (fromBlocks 0 C (-Dᵀ) 0) =
      pairingOf a b' C + pairingOf a' b D := by
    rw [← pairingOf_neg_transpose a' b D]
    simp only [pairingOf_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, add_zero, Matrix.neg_apply,
      transpose_apply, neg_smul]
  have e2 : pairingOf (Sum.elim a b) (Sum.elim a' b') (fromBlocks (-Aᴴᵀ) 0 0 (-Bᴴᵀ)) =
      pairingOf a' a Aᴴ + pairingOf b' b Bᴴ := by
    rw [← pairingOf_neg_transpose a' a, ← pairingOf_neg_transpose b' b]
    simp only [pairingOf_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, add_zero, Matrix.neg_apply,
      transpose_apply, neg_smul]
  have hdet : (1 + (fromBlocks (-Aᴴᵀ) 0 0 (-Bᴴᵀ))ᴴ * fromBlocks 0 C (-Dᵀ) 0).det =
      (A * D * B * Cᵀ + 1).det := by
    have hA : Aᴴᵀᴴ = Aᵀ := by ext; simp
    have hB : Bᴴᵀᴴ = Bᵀ := by ext; simp
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_add]
    simp only [conjTranspose_neg, hA, hB, conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero, add_zero, zero_add]
    rw [det_fromBlocks_one₁₁, Matrix.mul_neg, sub_neg_eq_add, ← det_transpose, add_comm]
    simp only [transpose_add, transpose_mul, transpose_transpose, transpose_one]
    rw [Matrix.mul_assoc, det_mul_add_one_comm]
    simp only [Matrix.mul_assoc]
  rw [sum_smul_c_mul_c, sum_smul_c_mul_c, ← fockInner_exp_pairingOf_left,
    ← fockInner_exp_pairingOf_left]
  have h1 := IsNilpotent.exp_add_of_commute (commute_pairingOf_pairingOf b' b a' a Bᴴ Aᴴ)
    (isNilpotent_pairingOf _ _ _) (isNilpotent_pairingOf _ _ _)
  have h2 := IsNilpotent.exp_add_of_commute (commute_pairingOf_pairingOf a b' a' b C D)
    (isNilpotent_pairingOf _ _ _) (isNilpotent_pairingOf _ _ _)
  rw [← hdet, ← fockInner_exp_pairingOf hab, e1, e2, add_comm (pairingOf a' a Aᴴ), h1, h2]
  rfl

end FermionFock

end LGT
