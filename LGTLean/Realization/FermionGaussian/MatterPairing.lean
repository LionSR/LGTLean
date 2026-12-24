/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.AmplitudeExpansion
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Pairing states whose virtual modes are not coupled to each other

Let `|T⟩ = exp(Σ T_{ij} c†_i c†_j) |Ω⟩` be a pairing state of physical and virtual modes, and
`|S⟩` a pairing state of the virtual modes. If `T - Tᵀ` does not couple two virtual modes, the
contraction `⟨S|T⟩` is linear in the couplings of `S`: with `t = T - Tᵀ` and `σ = S - Sᵀ`,

`⟨S|T⟩ = exp(½ Σ_{ij} (t₁₁ + t₁₂ σ† t₁₂ᵀ)_{ij} c†_i c†_j) |Ω⟩`

(`LGT.FermionFock.contract_gaussianState_of_toBlocks₂₂`). There is no determinant, since the vacuum
amplitude is one, and no inverse matrix, as there is in the general formula
`LGT.FermionFock.contract_gaussianState`: every pair of physical modes is mediated by one bond.

The exponential of a sum of pairs of modes is a product, since the pairs commute and have square
zero (`LGT.FermionFock.pairProduct`, `LGT.FermionFock.exp_sum_pair`).

Nothing in this file mentions gauge theory. It belongs in QICLean, next to the fermionic Gaussian
states, and is here until its interface is settled.

These are elementary consequences of the contraction of two pairing states. They are used for the
matter theory of Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, lines 569–633 and
1654–1661.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionFock

variable {m k n : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Fintype n]
  [DecidableEq n]

/-- The vacuum amplitude is one. -/
theorem fockInner_one_contract_of_toBlocks₂₂ (S : Matrix k k ℂ) {T : Matrix (m ⊕ k) (m ⊕ k) ℂ}
    (h : (T - Tᵀ).toBlocks₂₂ = 0) :
    fockInner m 1 (contract (gaussianState S) (gaussianState T)) = 1 := by
  have h1 : amplitudePoly S T * amplitudePoly S T = 1 := by
    rw [← sq, amplitudePoly_sq, h, Matrix.mul_zero, neg_zero, charpolyRev]
    simp
  have h2 : amplitudePoly S T = 1 := by
    refine (mul_self_eq_one_iff.mp h1).resolve_right fun h3 ↦ ?_
    have h4 := coeff_amplitudePoly_zero S T
    rw [h3, Polynomial.coeff_neg, Polynomial.coeff_one, ite_eq_left rfl] at h4
    norm_num at h4
  have h3 := eval_amplitudePoly S T 1
  rw [h2, Polynomial.eval_one, one_smul] at h3
  exact h3.symm

/-- **The contraction of pairing states without couplings of two virtual modes** is a pairing state
with the matrix `½ (t₁₁ + t₁₂ σ† t₁₂ᵀ)`, `t = T - Tᵀ`, `σ = S - Sᵀ`. -/
theorem contract_gaussianState_of_toBlocks₂₂ (S : Matrix k k ℂ) {T : Matrix (m ⊕ k) (m ⊕ k) ℂ}
    (h : (T - Tᵀ).toBlocks₂₂ = 0) :
    contract (gaussianState S) (gaussianState T) =
      gaussianState ((1 / 2 : ℂ) • ((T - Tᵀ).toBlocks₁₁ +
        (T - Tᵀ).toBlocks₁₂ * (S - Sᵀ)ᴴ * (T - Tᵀ).toBlocks₁₂ᵀ)) := by
  have h1 : IsUnit (1 + (S - Sᵀ)ᴴ * (T - Tᵀ).toBlocks₂₂).det := by
    rw [h, Matrix.mul_zero, add_zero, det_one]
    exact isUnit_one
  have h2 := contract_gaussianState h1
  rwa [fockInner_one_contract_of_toBlocks₂₂ S h, one_smul, pairingOut, h, Matrix.mul_zero,
    add_zero, inv_one, Matrix.mul_one] at h2

/-! ### Pairs of modes -/

omit [Fintype n] in
theorem commute_pair (i j k l : n) :
    Commute (cdag i * cdag j : Module.End ℂ (Fock n)) (cdag k * cdag l) :=
  (commute_cdag_mul_cdag i j k).mul_right (commute_cdag_mul_cdag i j l)

omit [Fintype n] in
theorem pair_mul_self (i j : n) :
    (cdag i * cdag j * (cdag i * cdag j) : Module.End ℂ (Fock n)) = 0 := by
  rw [← mul_assoc, (commute_cdag_mul_cdag i j i).eq, ← mul_assoc, cdag_mul_self, zero_mul, zero_mul]

omit [Fintype n] in
theorem pairwise_one_add_pair {ι : Type*} (s : Finset ι) (a b : ι → n) (u : ι → ℂ) :
    (s : Set ι).Pairwise (Function.onFun Commute fun i ↦
      (1 + u i • (cdag (a i) * cdag (b i)) : Module.End ℂ (Fock n))) := fun _ _ _ _ _ ↦
  (Commute.one_left _).add_left ((Commute.one_right _).add_right
    (((commute_pair _ _ _ _).smul_left _).smul_right _))

/-- **A product of pairs** `∏_{i ∈ s} (1 + u_i c†_{a_i} c†_{b_i})`. The factors commute. -/
def pairProduct {ι : Type*} (s : Finset ι) (a b : ι → n) (u : ι → ℂ) : Module.End ℂ (Fock n) :=
  s.noncommProd (fun i ↦ 1 + u i • (cdag (a i) * cdag (b i))) (pairwise_one_add_pair s a b u)

omit [Fintype n] in
/-- **The exponential of a sum of pairs is a product**: the pairs commute and have square zero, so
`exp(Σ_i u_i c†_{a(i)} c†_{b(i)}) = ∏_i (1 + u_i c†_{a(i)} c†_{b(i)})`. -/
theorem exp_sum_pair {ι : Type*} (s : Finset ι) (a b : ι → n) (u : ι → ℂ) :
    IsNilpotent.exp (∑ i ∈ s, u i • (cdag (a i) * cdag (b i) : Module.End ℂ (Fock n))) =
      pairProduct s a b u := by
  classical
  rw [pairProduct]
  have hsq : ∀ i, (u i • (cdag (a i) * cdag (b i) : Module.End ℂ (Fock n))) ^ 2 = 0 := fun i ↦ by
    rw [sq, smul_mul_smul_comm, pair_mul_self, smul_zero]
  have hc : ∀ i j, Commute (u i • (cdag (a i) * cdag (b i) : Module.End ℂ (Fock n)))
      (u j • (cdag (a j) * cdag (b j))) := fun i j ↦
    ((commute_pair _ _ _ _).smul_left _).smul_right _
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.noncommProd_empty, IsNilpotent.exp_zero]
  | insert i s hi ih =>
    have h1 : IsNilpotent (∑ j ∈ s, u j • (cdag (a j) * cdag (b j) : Module.End ℂ (Fock n))) :=
      Commute.isNilpotent_sum (fun j _ ↦ ⟨2, hsq j⟩) fun j k _ _ ↦ hc j k
    rw [Finset.sum_insert hi, Finset.noncommProd_insert_of_notMem _ _ _ _ hi, ← ih,
      IsNilpotent.exp_add_of_commute (Commute.sum_right _ _ _ fun j _ ↦ hc i j) ⟨2, hsq i⟩ h1,
      IsNilpotent.exp_eq_sum (hsq i)]
    simp [Finset.sum_range_succ]

end FermionFock

end LGT

end
