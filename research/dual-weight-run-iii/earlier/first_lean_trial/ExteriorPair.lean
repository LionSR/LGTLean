/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.DualWeights.DeterminantHaar
import LGTLean.DualWeights.TwoPairHaar

/-!
# Two forward strands completed to a determinant

Insert `tr(V U⁻¹)^(N-2)` when replacing the two forward copies of `U` by
an independent field `V`. Their average is the alternating projection divided
by `N(N-1)/2`. A partial trace gives the cofactor identity for `N-1` copies.
-/

open MeasureTheory Matrix Finset

noncomputable section

namespace LGT.DualWeights

variable {N : ℕ}

/-- Dimension of the alternating square. -/
def pairDimension (N : ℕ) : ℝ := N * ((N : ℝ) - 1) / 2

theorem pairDimension_pos (hN : 2 ≤ N) : 0 < pairDimension N := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  unfold pairDimension
  nlinarith

private def completed (N : ℕ) : Matrix (Fin 2 → Fin N) (Fin 2 → Fin N) ℂ :=
  Matrix.of fun r s ↦ ∫ W, tr W ^ (N - 2) * squareRep W r s ∂haar N

private theorem completed_commutes (V : SU N) :
    squareRep V * completed N = completed N * squareRep V := by
  ext r s
  have hi (i j) : Continuous fun W : SU N ↦ tr W ^ (N - 2) * squareRep W i j :=
    (continuous_tr.pow _).mul (continuous_squareRep _ _)
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [completed, Matrix.of_apply, ← integral_const_mul, ← integral_mul_const]
  rw [← integral_finsetSum _, ← integral_finsetSum _]
  · conv_lhs => rw [← integral_mul_right_eq_self _ V]
    conv_rhs => rw [← integral_mul_left_eq_self _ V]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
    simp only [mul_left_comm (squareRep V _ _) (tr _ ^ _), mul_assoc, ← mul_sum,
      ← Matrix.mul_apply, ← squareRep_mul, tr_mul_comm W V]
  all_goals
    intro i _
    apply integrable_of_continuous
    first | exact continuous_const.mul (hi i s) | exact (hi r i).mul continuous_const

private theorem completed_entries (a b c d : Fin N) :
    completed N ![a,b] ![c,d] =
      ∫ W, tr W ^ (N - 2) * (entry W a c * entry W b d) ∂haar N := by
  simp only [completed, Matrix.of_apply, squareRep, piKronecker_apply, Fin.prod_univ_two,
    Matrix.cons_val, entry]

private theorem completed_diag (hN : 2 ≤ N) :
    ∑ a, ∑ b, completed N ![a,b] ![a,b] = 1 := by
  have hi (a b : Fin N) : Integrable (fun W : SU N ↦
      tr W ^ (N - 2) * (entry W a a * entry W b b)) (haar N) :=
    integrable_of_continuous ((continuous_tr.pow _).mul
      ((continuous_entry _ _).mul (continuous_entry _ _)))
  simp only [completed_entries]
  simp_rw [← integral_finsetSum _ fun b _ ↦ hi _ b]
  rw [← integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ (fun b _ ↦ hi a b)]
  refine Eq.trans ?_ (integral_trace_power N)
  refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
  simp only [← mul_sum, ← sum_mul]
  change tr W ^ (N - 2) * (tr W * tr W) = _
  rw [← sq, ← pow_add, Nat.sub_add_cancel hN]

private theorem completed_flip (hN : 2 ≤ N) :
    ∑ a, ∑ b, completed N ![a,b] ![b,a] = -1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hi (a b : Fin (m + 2)) : Integrable (fun W : SU (m + 2) ↦
      tr W ^ (m + 2 - 2) * (entry W a b * entry W b a)) (haar (m + 2)) :=
    integrable_of_continuous ((continuous_tr.pow _).mul
      ((continuous_entry _ _).mul (continuous_entry _ _)))
  simp only [completed_entries]
  simp_rw [← integral_finsetSum _ fun b _ ↦ hi _ b]
  rw [← integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ (fun b _ ↦ hi a b)]
  refine Eq.trans ?_ (integral_trace_sq m)
  refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
  simp only [← mul_sum, Nat.add_sub_cancel]
  exact mul_comm _ _

private theorem completed_formula (hN : 2 ≤ N) (a b c d : Fin N) :
    ((N : ℂ) * (N - 1 : ℂ)) * completed N ![a,b] ![c,d] =
      colorDelta a c * colorDelta b d - colorDelta a d * colorDelta b c := by
  obtain ⟨α, β, h⟩ := squareRep_span _ (completed_commutes (N := N))
  have h₁ := completed_diag hN
  have h₂ := completed_flip hN
  simp only [h, sum_diag_delta] at h₁
  simp only [h, add_comm (α * _) (β * _), sum_diag_delta] at h₂
  have hn : (N : ℂ) ^ 2 + N ≠ 0 := by
    exact_mod_cast (show N ^ 2 + N ≠ 0 by nlinarith)
  have hα : α + β = 0 := by
    apply mul_right_cancel₀ hn
    linear_combination h₁ + h₂
  have hβ : β = -α := eq_neg_of_add_eq_zero_left ((add_comm β α).trans hα)
  rw [hβ] at h₁
  have hh : (N : ℂ) * (N - 1 : ℂ) * α = 1 := by linear_combination h₁
  rw [h, hβ]
  linear_combination (colorDelta a c * colorDelta b d - colorDelta a d * colorDelta b c) * hh

private theorem completed_action (hN : 2 ≤ N) (a b : Fin N) (U : SU N) (q : Fin 2 → Fin N) :
    ((N : ℂ) * (N - 1 : ℂ)) * (completed N * squareRep U) ![a,b] q =
      squareRep U ![a,b] q - squareRep U ![b,a] q := by
  have he (r : Fin 2 → Fin N) :
      ((N : ℂ) * (N - 1 : ℂ)) * completed N ![a,b] r =
        (if ![a,b] = r then 1 else 0) - (if ![b,a] = r then 1 else 0) := by
    have hr : r = ![r 0,r 1] := by funext i; fin_cases i <;> rfl
    rw [hr, completed_formula hN]
    simp [colorDelta, funext_iff, Fin.forall_fin_two, and_comm, ← ite_and]
  rw [Matrix.mul_apply, mul_sum]
  simp only [← mul_assoc, he, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Fintype.sum_ite_eq]

/-- The extra factor in the two-strand link integral. -/
def pairKernel (U V : SU N) : ℂ := pairDimension N * tr (V * U⁻¹) ^ (N - 2)

private theorem pair_integral (hN : 2 ≤ N) (U : SU N) (a b c d : Fin N) :
    ∫ V, pairKernel U V * (entry V a c * entry V b d) ∂haar N =
      (entry U a c * entry U b d - entry U b c * entry U a d) / 2 := by
  have hi (i : Fin 2 → Fin N) : Integrable (fun V : SU N ↦ tr V ^ (N - 2) *
      squareRep V ![a,b] i * squareRep U i ![c,d]) (haar N) :=
    integrable_of_continuous (((continuous_tr.pow _).mul
      (continuous_squareRep _ _)).mul continuous_const)
  have hs (V : SU N) (i j k l : Fin N) :
      entry V i k * entry V j l = squareRep V ![i,j] ![k,l] := by
    simp only [squareRep, piKronecker_apply, Fin.prod_univ_two, Matrix.cons_val, entry]
  have he : (completed N * squareRep U) ![a,b] ![c,d] =
      ∫ V, tr V ^ (N - 2) * squareRep (V * U) ![a,b] ![c,d] ∂haar N := by
    rw [Matrix.mul_apply]
    simp only [completed, Matrix.of_apply, ← integral_mul_const]
    rw [← integral_finsetSum _ fun i _ ↦ hi i]
    simp only [squareRep_mul, Matrix.mul_apply, mul_sum, mul_assoc]
  rw [← integral_mul_right_eq_self _ U]
  simp only [pairKernel, mul_inv_cancel, mul_one, mul_assoc, hs]
  rw [integral_const_mul, ← he, ← completed_action hN, pairDimension]
  push_cast
  ring

/-- A split link weighted by the completion to a determinant is the sign block
for two forward copies, in any color dimension. -/
theorem pair_insertion (hN : 2 ≤ N) {T : Type*} [Fintype T] [DecidableEq T]
    (hT : Fintype.card T = 2) (U : SU N) (r q : T → Fin N) :
    ∑ π : Equiv.Perm T, (antisymmetrizer T).coeff π * ∏ s, entry U (r (π s)) (q s) =
      ∫ V, pairKernel U V * ∏ s, entry V (r s) (q s) ∂haar N := by
  let e := (Fintype.equivFinOfCardEq hT).symm
  rw [antisymmetrizer_det, ← det_submatrix_equiv_self e, det_fin_two, Fintype.card_perm, hT]
  simp only [← Equiv.prod_comp e, Fin.prod_univ_two]
  rw [pair_integral hN]
  norm_num [Nat.factorial, submatrix_apply, entry]
  ring

private theorem integral_cofactor_entry (hN : 2 ≤ N) (a c : Fin N) :
    ∫ W, tr W ^ (N - 1) * entry W a c ∂haar N = (N : ℂ)⁻¹ * colorDelta a c := by
  have hi (b : Fin N) : Integrable (fun W : SU N ↦
      tr W ^ (N - 2) * (entry W a c * entry W b b)) (haar N) :=
    integrable_of_continuous ((continuous_tr.pow _).mul
      ((continuous_entry _ _).mul (continuous_entry _ _)))
  have he : ∑ b, completed N ![a,b] ![c,b] =
      ∫ W, tr W ^ (N - 1) * entry W a c ∂haar N := by
    simp only [completed_entries]
    rw [← integral_finsetSum _ fun b _ ↦ hi b]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
    simp only [← mul_sum]
    change tr W ^ (N - 2) * (entry W a c * tr W) = _
    rw [mul_comm (entry _ _ _), ← mul_assoc, ← pow_succ, show N - 2 + 1 = N - 1 by omega]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hn' : (N : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show N ≠ 1 by omega))
  apply mul_left_cancel₀ (mul_ne_zero hn hn')
  rw [← he, mul_sum]
  simp only [completed_formula hN, sum_sub_distrib]
  simp only [colorDelta, ite_true, mul_one, ite_mul, one_mul, zero_mul,
    Fintype.sum_ite_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  split <;> field_simp

/-- Against one more fundamental strand, `N-1` copies of a trace have the same
average as one inverse trace. -/
theorem integral_cofactor (hN : 2 ≤ N) (B : SU N) :
    ∫ W, tr W ^ (N - 1) * tr (W * B) ∂haar N = (N : ℂ)⁻¹ * tr B := by
  have ht (W : SU N) : tr (W * B) = ∑ i, ∑ j, entry W i j * entry B j i := rfl
  have hi (i j : Fin N) : Integrable (fun W : SU N ↦
      tr W ^ (N - 1) * entry W i j * entry B j i) (haar N) :=
    integrable_of_continuous
      (((continuous_tr.pow _).mul (continuous_entry _ _)).mul continuous_const)
  simp only [ht, mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
  simp only [integral_finsetSum _ fun j _ ↦ hi _ j, integral_mul_const, integral_cofactor_entry hN]
  simp only [colorDelta, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Fintype.sum_ite_eq,
    ← mul_sum]
  rfl

end LGT.DualWeights
