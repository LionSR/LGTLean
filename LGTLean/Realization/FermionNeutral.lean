/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockBasis
import LGTLean.Realization.FermionPairing

/-!
# Fermionic states of a given charge in the occupation basis

For integer weights `w_i` of the modes, the charge `Σ_i w_i n_i` is diagonal in the occupation
basis, with the value `w(S) = Σ_{i ∈ S} w_i` on the state with occupied modes `S`. Hence the states
of charge `q` are the combinations `Σ_S α_S δ_{w(S), q} |S⟩` with free coefficients `α_S`
(`LGT.FermionFock.chargeOp_eq_smul_iff_exists`). They are created from the vacuum by the operator
`Σ_S α_S δ_{w(S), q} ∏_{i ∈ S} c†_i` (`LGT.FermionFock.chargedOp`), the products being taken in a
fixed order of the modes; another order changes the signs of the `α_S` only. When all weights are
odd and `q` is even, the operator commutes with the parity
(`LGT.FermionFock.commute_parity_chargedOp`).

This is the general form of the fermionic fiducial operators that are not restricted to Gaussian
states. Source: Zohar and Burrello, arXiv:1511.08426, `GIPEPS.tex`, `AFermU1` (lines 664–669) and
lines 681–683.
-/

open CliffordAlgebra

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- The charge `Σ_i w_i n_i` is diagonal in the occupation basis. -/
theorem chargeOp_basis (w : n → ℂ) (S : Finset n) :
    chargeOp w (basis n S) = (∑ i ∈ S, w i) • basis n S := by
  simp only [chargeOp, LinearMap.sum_apply, LinearMap.smul_apply, number_basis, smul_ite, smul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_smul]

/-- **The general operator of charge `q`**, `Σ_S α_S δ_{w(S), q} ∏_{i ∈ S} c†_i`, for integer
weights `w` of the modes and `w(S) = Σ_{i ∈ S} w_i`; the products are taken in the order of the
modes. Source: arXiv:1511.08426, `AFermU1` (lines 664–669). -/
def chargedOp (w : n → ℤ) (q : ℤ) (α : Finset n → ℂ) : Module.End ℂ (Fock n) :=
  ∑ S, if ∑ i ∈ S, w i = q then α S • Algebra.lmul ℂ (Fock n) (basis n S) else 0

/-- The summand of `chargedOp` is the ordered product of the creation operators of `S`. -/
theorem lmul_basis (S : Finset n) :
    Algebra.lmul ℂ (Fock n) (basis n S) =
      (List.ofFn fun i ↦ cdag (S.orderEmbOfFin rfl i)).prod := by
  rw [basis_eq, map_list_prod, List.map_ofFn]
  rfl

theorem chargedOp_one (w : n → ℤ) (q : ℤ) (α : Finset n → ℂ) :
    chargedOp w q α 1 = ∑ S, if ∑ i ∈ S, w i = q then α S • basis n S else 0 := by
  rw [chargedOp, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  split_ifs <;> simp

/-- **The states of charge `q`** are those created from the vacuum by the operators `chargedOp`.
Source: arXiv:1511.08426, `AFermU1` (lines 664–669): the delta symbol enforces the Gauss law. -/
theorem chargeOp_eq_smul_iff_exists (w : n → ℤ) (q : ℤ) (F : Fock n) :
    chargeOp (fun i ↦ (w i : ℂ)) F = (q : ℂ) • F ↔ ∃ α, F = chargedOp w q α 1 := by
  constructor
  · intro h
    refine ⟨fun S ↦ (basis n).repr F S, ?_⟩
    rw [chargedOp_one]
    conv_lhs => rw [← (basis n).sum_repr F]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs with hS
    · rfl
    have h1 : chargeOp (fun i ↦ (w i : ℂ)) F =
        ∑ S, ((∑ i ∈ S, (w i : ℂ)) * (basis n).repr F S) • basis n S := by
      conv_lhs => rw [← (basis n).sum_repr F]
      rw [map_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [map_smul, chargeOp_basis, smul_smul, mul_comm]
    have h2 := congrArg (fun x ↦ (basis n).repr x S) (h1.symm.trans h)
    simp only [Module.Basis.repr_sum_self, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
    have h3 : ((∑ i ∈ S, (w i : ℂ)) - q) * (basis n).repr F S = 0 := by rw [sub_mul, h2, sub_self]
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd (by exact_mod_cast sub_eq_zero.mp h4) hS
    · rw [h4, zero_smul]
  · rintro ⟨α, rfl⟩
    rw [chargedOp_one, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs with hS
    · rw [map_smul, chargeOp_basis, smul_comm, ← hS, Int.cast_sum]
    · simp

/-- **Even parity**: if all weights are odd, an operator of even charge commutes with the parity.
Source: arXiv:1511.08426, lines 681–682. -/
theorem commute_parity_chargedOp {w : n → ℤ} (hw : ∀ i, Odd (w i)) {q : ℤ} (hq : Even q)
    (α : Finset n → ℂ) : Commute parity (chargedOp w q α) := by
  refine Commute.sum_right _ _ _ fun S _ ↦ ?_
  split_ifs with hS
  · refine Commute.smul_right ?_ _
    have h1 : ∀ T : Finset n, (Even (∑ i ∈ T, w i) ↔ Even T.card) := fun T ↦ by
      induction T using Finset.induction_on with
      | empty => simp
      | insert i T hi ih =>
        rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Int.even_add, ih,
          Nat.even_add_one]
        simp [Int.not_even_iff_odd.mpr (hw i)]
    have h2 : Even S.card := (h1 S).mp (hS ▸ hq)
    refine LinearMap.ext fun x ↦ ?_
    change parity (basis n S * x) = basis n S * parity x
    rw [parity_apply, parity_apply, map_mul, involute_basis, h2.neg_one_pow, one_smul]
  · exact Commute.zero_right _

end FermionFock

end LGT
