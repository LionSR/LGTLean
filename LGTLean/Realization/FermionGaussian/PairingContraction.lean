/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.Contraction
import LGTLean.Realization.FermionGaussian.GaussianNorm

/-!
# Contraction of pairing states

Let `|t⟩ = exp(½ Σ t_{IJ} c†_I c†_J) |Ω⟩` be the pairing state of an antisymmetric matrix
`t = [[a, b], [-bᵀ, d]]` in physical and virtual modes, and `|σ⟩` the pairing state of an
antisymmetric matrix `σ` in the virtual modes. The vacuum amplitude of the contraction `⟨σ|t⟩` is
given by

`⟨Ω| ⟨σ|t⟩⟩² = det(1 + σ† d)`

(`LGT.FermionFock.fockInner_one_contract_gaussianState_sq`), and if it is nonzero the contraction is
again a pairing state,

`⟨σ|t⟩ = ⟨Ω| ⟨σ|t⟩⟩ exp(½ Σ g_{ij} c†_i c†_j) |Ω⟩`, `g = a + b (1 + σ† d)⁻¹ σ† bᵀ`

(`LGT.FermionFock.contract_gaussianState`). A Gaussian vector is a multiple of a pairing state only
if its vacuum amplitude is nonzero (`LGT.FermionFock.IsGaussian.fockInner_one_ne_zero_iff`), so the
hypothesis cannot be dropped: for `exp(p₁†v₁† + p₂†v₂† - v₁†v₂†) |Ω⟩` and the bond
`(1 + v₁†v₂†) |Ω⟩` the amplitude vanishes and the contraction is `-p₁†p₂† |Ω⟩`.

Nothing in this file mentions gauge theory. It belongs in QICLean, next to the fermionic Gaussian
states, and is here until its interface is settled.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 2325–2615, where the
expectation value `⟨Ω| e^{Aaa} e^{Bbb} e^{Ca†b†} e^{Da†b†} |Ω⟩` is computed (`lemma:expect`) and the
amplitudes `α`, `β` of the state are derived from it. The statements here are the matrix form for
arbitrary numbers of modes.

## Main definitions

* `LGT.FermionFock.pairingOut` — the matrix `g = a + b (1 + σ† d)⁻¹ σ† bᵀ`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace LGT

namespace FermionFock

variable {m k : Type*}

/-- **The pairing matrix of the contraction**, `g = a + b (1 + σ† d)⁻¹ σ† bᵀ` for the blocks of
`t = [[a, b], [-bᵀ, d]]`. -/
def pairingOut [Fintype k] [DecidableEq k] (t : Matrix (m ⊕ k) (m ⊕ k) ℂ) (σ : Matrix k k ℂ) :
    Matrix m m ℂ :=
  t.toBlocks₁₁ + t.toBlocks₁₂ * (1 + σᴴ * t.toBlocks₂₂)⁻¹ * σᴴ * t.toBlocks₁₂ᵀ

variable [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-! ### The contraction of operators -/

theorem contract_cdag_inl (ω : Fock k) (i : m) (Ψ : Fock (m ⊕ k)) :
    contract ω (cdag (Sum.inl i) Ψ) = cdag i (contract ω Ψ) := by
  refine ext_fockInner fun x ↦ ?_
  rw [fockInner_contract, ← fockInner_c_left, c_inl_prodVec, ← fockInner_contract,
    fockInner_c_left]

omit [DecidableEq m] [DecidableEq k] in
theorem contract_c_inl (ω : Fock k) (i : m) (Ψ : Fock (m ⊕ k)) :
    contract ω (c (Sum.inl i) Ψ) = c i (contract ω Ψ) := by
  classical
  refine ext_fockInner fun x ↦ ?_
  rw [fockInner_contract, ← fockInner_cdag_left, cdag_inl_prodVec, ← fockInner_contract,
    fockInner_cdag_left]

/-- **Moving a virtual operator through the bond**: `⟨σ| c†_a = Σ_b \bar{σ_{ab}} ⟨σ| c_b`. -/
theorem contract_cdag_inr {ω : Fock k} {σ : Matrix k k ℂ}
    (hω : ∀ a, c a ω = ∑ b, σ a b • cdag b ω) (a : k) (Ψ : Fock (m ⊕ k)) :
    contract ω (cdag (Sum.inr a) Ψ) = ∑ b, star (σ a b) • contract ω (c (Sum.inr b) Ψ) := by
  refine ext_fockInner fun x ↦ ?_
  rw [fockInner_contract, ← fockInner_c_left, c_inr_prodVec, hω, map_sum, map_sum, map_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, ← cdag_inr_prodVec, map_smulₛₗ, LinearMap.smul_apply, fockInner_cdag_left, map_smul,
    fockInner_contract]
  rfl

/-! ### The contraction of pairing states -/

/-- **The vacuum amplitude of the contraction of two pairing states**:
`⟨Ω| ⟨σ|t⟩⟩² = det(1 + σ† d)`. Source: arXiv:1507.08837, `lemma:expect` and the formula for `α`,
lines 2459–2474 and 2589–2594. -/
theorem fockInner_one_contract_gaussianState_sq (S : Matrix k k ℂ) (T : Matrix (m ⊕ k) (m ⊕ k) ℂ) :
    fockInner m 1 (contract (gaussianState S) (gaussianState T)) ^ 2 =
      (1 + (S - Sᵀ)ᴴ * (T - Tᵀ).toBlocks₂₂).det := by
  have h0 : gaussianState (0 : Matrix m m ℂ) = 1 := by
    rw [gaussianState, gaussianOp_zero, one_apply_eq_self]
  rw [fockInner_contract, ← h0, prodVec_gaussianState, fockInner_gaussianState_sq]
  have h1 : (fromBlocks 0 0 0 S - (fromBlocks 0 0 0 S)ᵀ : Matrix (m ⊕ k) (m ⊕ k) ℂ)ᴴ =
      fromBlocks 0 0 0 (S - Sᵀ)ᴴ := by
    ext (i | i) (j | j) <;> simp
  rw [h1]
  conv_lhs => rw [← fromBlocks_toBlocks (T - Tᵀ)]
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_add]
  simp only [Matrix.zero_mul, add_zero, zero_add]
  rw [det_fromBlocks_zero₁₂, det_one, one_mul]

/-- The contraction is nonzero if its vacuum amplitude is. -/
theorem contract_gaussianState_ne_zero {S : Matrix k k ℂ} {T : Matrix (m ⊕ k) (m ⊕ k) ℂ}
    (h : IsUnit (1 + (S - Sᵀ)ᴴ * (T - Tᵀ).toBlocks₂₂).det) :
    contract (gaussianState S) (gaussianState T) ≠ 0 := fun h0 ↦ h.ne_zero <| by
  rw [← fockInner_one_contract_gaussianState_sq, h0, map_zero, zero_pow two_ne_zero]

/-- **The annihilators of the contraction of two pairing states**: `c_i = Σ_j g_{ij} c†_j` on it. -/
theorem c_contract_gaussianState {S : Matrix k k ℂ} {T : Matrix (m ⊕ k) (m ⊕ k) ℂ}
    (h : IsUnit (1 + (S - Sᵀ)ᴴ * (T - Tᵀ).toBlocks₂₂).det) (i : m) :
    c i (contract (gaussianState S) (gaussianState T)) =
      ∑ j, pairingOut (T - Tᵀ) (S - Sᵀ) i j •
        cdag j (contract (gaussianState S) (gaussianState T)) := by
  set t := T - Tᵀ with ht
  set σ := S - Sᵀ with hσ
  refine ext_fockInner fun x ↦ ?_
  have hσ' : ∀ a b, star (σ a b) = -σᴴ a b := fun a b ↦ by
    rw [conjTranspose_apply, hσ, Matrix.sub_apply, Matrix.sub_apply, transpose_apply,
      transpose_apply, ← star_neg, neg_sub]
  have htb : ∀ (a : k) (i : m), t (Sum.inr a) (Sum.inl i) = -t.toBlocks₁₂ᵀ a i := fun a i ↦ by
    rw [transpose_apply, toBlocks₁₂, of_apply, ht, Matrix.sub_apply, Matrix.sub_apply,
      transpose_apply, transpose_apply, neg_sub]
  -- the matrix elements with `x`
  let C : m → ℂ := fun j ↦ fockInner m x (cdag j (contract (gaussianState S) (gaussianState T)))
  let X : k → ℂ := fun a ↦
    fockInner m x (contract (gaussianState S) (cdag (Sum.inr a) (gaussianState T)))
  let Y : k → ℂ := fun a ↦
    fockInner m x (contract (gaussianState S) (c (Sum.inr a) (gaussianState T)))
  have hX : X = -(σᴴ *ᵥ Y) := by
    funext a
    change fockInner m x (contract _ _) = _
    rw [contract_cdag_inr (fun a ↦ c_gaussianState S a), map_sum, Pi.neg_apply, mulVec, dotProduct,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, ← hσ, hσ', smul_eq_mul, neg_mul]
  have hY : Y = -(t.toBlocks₁₂ᵀ *ᵥ C) + t.toBlocks₂₂ *ᵥ X := by
    funext a
    change fockInner m x (contract _ _) = _
    rw [c_gaussianState, map_sum, map_sum, Fintype.sum_sum_type, Pi.add_apply, Pi.neg_apply, mulVec,
      mulVec, dotProduct, dotProduct, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul, ← ht, htb, smul_eq_mul, neg_mul, contract_cdag_inl]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, map_smul, smul_eq_mul]
      rfl
  have hX' : X = ((1 + σᴴ * t.toBlocks₂₂)⁻¹ * σᴴ * t.toBlocks₁₂ᵀ) *ᵥ C := by
    have h1 : (1 + σᴴ * t.toBlocks₂₂) *ᵥ X = (σᴴ * t.toBlocks₁₂ᵀ) *ᵥ C := by
      rw [add_mulVec, one_mulVec, ← mulVec_mulVec]
      nth_rw 1 [hX]
      rw [hY, mulVec_add, mulVec_neg, mulVec_mulVec]
      abel
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← h1, mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec]
  have hL : fockInner m x (c i (contract (gaussianState S) (gaussianState T))) =
      (t.toBlocks₁₁ *ᵥ C + t.toBlocks₁₂ *ᵥ X) i := by
    rw [← contract_c_inl, c_gaussianState, map_sum, map_sum, Fintype.sum_sum_type, Pi.add_apply,
      mulVec, mulVec, dotProduct, dotProduct]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul, contract_cdag_inl, smul_eq_mul]
      rfl
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, map_smul, smul_eq_mul]
      rfl
  have hR : fockInner m x (∑ j, pairingOut t σ i j •
      cdag j (contract (gaussianState S) (gaussianState T))) = (pairingOut t σ *ᵥ C) i := by
    rw [map_sum, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
  rw [hL, hR, hX', mulVec_mulVec, ← add_mulVec, pairingOut]
  simp only [Matrix.mul_assoc]

omit [Fintype m] [DecidableEq m] in
/-- The pairing matrix of the contraction is antisymmetric. -/
theorem pairingOut_transpose [Finite m] {S : Matrix k k ℂ} {T : Matrix (m ⊕ k) (m ⊕ k) ℂ}
    (h : IsUnit (1 + (S - Sᵀ)ᴴ * (T - Tᵀ).toBlocks₂₂).det) :
    (pairingOut (T - Tᵀ) (S - Sᵀ))ᵀ = -pairingOut (T - Tᵀ) (S - Sᵀ) := by
  classical
  have := Fintype.ofFinite m
  exact transpose_eq_neg_of_c_eq (contract_gaussianState_ne_zero h) (c_contract_gaussianState h)

/-- **The contraction of two pairing states is a pairing state** if its vacuum amplitude is
nonzero, with the pairing matrix `a + b (1 + σ† d)⁻¹ σ† bᵀ`. Source: arXiv:1507.08837,
`th:BCScoeff` and appendix, lines 2325–2615. -/
theorem contract_gaussianState {S : Matrix k k ℂ} {T : Matrix (m ⊕ k) (m ⊕ k) ℂ}
    (h : IsUnit (1 + (S - Sᵀ)ᴴ * (T - Tᵀ).toBlocks₂₂).det) :
    contract (gaussianState S) (gaussianState T) =
      fockInner m 1 (contract (gaussianState S) (gaussianState T)) •
        gaussianState ((1 / 2 : ℂ) • pairingOut (T - Tᵀ) (S - Sᵀ)) :=
  eq_smul_gaussianState (contract_gaussianState_ne_zero h) (c_contract_gaussianState h)

end FermionFock

end LGT
