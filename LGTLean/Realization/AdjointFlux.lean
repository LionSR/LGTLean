/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentativeFunctionsCasimir

/-!
# The electric energy of two opposite flux lines on one link

Let the normalized generators span the traceless matrices, as for `SU(N)`. The functions
`U_{ab} (U⁻¹)_{cd}` of a link are combinations of the constants and of the matrix elements of the
adjoint representation:

`E² (U_{ab} (U⁻¹)_{cd}) = N U_{ab} (U⁻¹)_{cd} - δ_{ad} δ_{bc}`

(`LGT.RepFunctions.casimir_coeff_mul_coeffInv`), so `U_{ab} (U⁻¹)_{cd} - δ_{ad} δ_{bc} / N` has the
electric energy `N` of the adjoint representation
(`LGT.RepFunctions.casimir_coeff_mul_coeffInv_sub`). The proof is the completeness relation of the
generators.
-/

open Matrix

noncomputable section

namespace LGT

namespace RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  {D : G →* Matrix n n ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}

omit [Nonempty n] [DecidableEq ι] in
/-- The electric energy of a product of two functions. -/
theorem casimir_mul (f f' : Space D) : casimir T (f * f') =
    f * casimir T f' + f' * casimir T f +
      (2 : ℂ) • ∑ e, leftGen D (T e) f * leftGen D (T e) f' := by
  rw [casimir_apply, casimir_apply, casimir_apply, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [leftGen_mul, map_add, leftGen_mul, leftGen_mul, two_smul]
  ring

/-- **The electric energy of two opposite flux lines.** -/
theorem casimir_coeff_mul_coeffInv (hT : IsColourBasis T)
    (hD : ∀ X, X ∈ lieAlgebra D ↔ X.trace = 0) (a b c d : n) :
    casimir T (coeff D a b * coeffInv D c d) =
      (Fintype.card n : ℂ) • (coeff D a b * coeffInv D c d) -
        (if a = d ∧ b = c then (1 : ℂ) else 0) • 1 := by
  have hN : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hC := hT.sum_mul_self_of_trace hD
  refine ext fun g ↦ ?_
  set M := D g with hM
  set M' := D g⁻¹ with hM'
  have hMM : M' * M = 1 := by rw [hM, hM', ← map_mul, inv_mul_cancel, map_one]
  -- the product of the two electric fields
  have h1 : (2 : ℂ) * ∑ e, -((T e).val * M) a b * (M' * (T e).val) c d =
      M a b * M' c d / Fintype.card n - if a = d ∧ b = c then 1 else 0 := by
    have h2 : (2 : ℂ) * ∑ e, -((T e).val * M) a b * (M' * (T e).val) c d =
        -∑ m, ∑ k, M m b * M' c k * (2 * ∑ e, (T e).val a m * (T e).val k d) := by
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, neg_mul, Finset.sum_neg_distrib,
        mul_neg]
      rw [neg_inj, Finset.sum_comm]
      simp only [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset n))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun e _ ↦ ?_
      ring
    have h3 : ∑ m, ∑ k, M m b * M' c k * (if a = d ∧ m = k then (1 : ℂ) else 0) =
        if a = d ∧ b = c then 1 else 0 := by
      by_cases had : a = d
      · simp only [had, true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]
        have h4 := congrFun (congrFun hMM c) b
        rw [Matrix.mul_apply, Matrix.one_apply] at h4
        rw [show (if b = c then (1 : ℂ) else 0) = if c = b then 1 else 0 by simp only [eq_comm],
          ← h4]
        exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
      · simp [had]
    have h5 : ∑ m, ∑ k, M m b * M' c k *
        ((if a = m then (1 : ℂ) else 0) * (if k = d then 1 else 0) / Fintype.card n) =
          M a b * M' c d / Fintype.card n := by
      rw [Finset.sum_eq_single a, Finset.sum_eq_single d]
      · rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, mul_one_div]
      · intro k _ hk; simp [hk]
      · simp
      · intro m _ hm; simp [Ne.symm hm]
      · simp
    rw [h2]
    simp only [hT.fierz_of_trace hD, mul_sub, Finset.sum_sub_distrib]
    rw [h3, h5]
    ring
  rw [casimir_mul, casimir_coeff_of_eq_smul hC, casimir_coeffInv_of_eq_smul hC]
  have hsub : ∀ f f' : Space D, (f - f').val g = f.val g - f'.val g := fun f f' ↦ by
    rw [sub_eq_add_neg, add_apply, neg_apply, sub_eq_add_neg]
  simp only [hsub, add_apply, mul_apply, smul_apply, sum_apply, coeff_apply,
    coeffInv_apply, leftGen_coeff_apply, leftGen_coeffInv_apply]
  rw [← hM, ← hM', h1, show (1 : Space D).val g = 1 from rfl]
  field_simp
  ring

/-- The part without the constant has the electric energy of the adjoint representation. -/
theorem casimir_coeff_mul_coeffInv_sub (hT : IsColourBasis T)
    (hD : ∀ X, X ∈ lieAlgebra D ↔ X.trace = 0) (a b c d : n) :
    casimir T (coeff D a b * coeffInv D c d -
        ((if a = d ∧ b = c then (1 : ℂ) else 0) / Fintype.card n) • 1) =
      (Fintype.card n : ℂ) • (coeff D a b * coeffInv D c d -
        ((if a = d ∧ b = c then (1 : ℂ) else 0) / Fintype.card n) • 1) := by
  have hN : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : casimir T (1 : Space D) = 0 := by
    rw [casimir_apply]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have h2 : leftGen D (T e) (1 : Space D) = 0 := (leftDer D (T e)).map_one_eq_zero
    rw [h2, map_zero]
  rw [map_sub, map_smul, h1, smul_zero, sub_zero, casimir_coeff_mul_coeffInv hT hD, smul_sub,
    smul_smul, mul_div_cancel₀ _ hN]

end RepFunctions

end LGT

end
