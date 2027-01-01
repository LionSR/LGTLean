/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.AdjointFlux

/-!
# The electric energy of two antisymmetric flux lines on one link

Let the normalized generators span the traceless matrices, as for `SU(N)`. For the products of two
matrix elements of the link variable `U`, or of `U⁻¹`,

`E² (U_{ab} U_{cd}) = (2 C - 1/N) U_{ab} U_{cd} + U_{cb} U_{ad}`

with the Casimir number `C` of `U`. So `U_{ab} U_{cd} - U_{cb} U_{ad}` has the electric energy
`(N + 1) (N - 2) / N` of the antisymmetric tensors of the second rank
(`LGT.RepFunctions.casimir_coeff_antisymm`, `LGT.RepFunctions.casimir_coeffInv_antisymm`). It
vanishes for `N = 2`. The proof is the completeness relation of the generators.
-/

open Matrix

noncomputable section

namespace LGT

namespace RepFunctions

/-- **The electric energy of the antisymmetric tensors of the second rank** of `SU(N)`,
`(N + 1) (N - 2) / N`. -/
def antisymmetricCasimir (N : ℕ) : ℝ := (N + 1) * (N - 2) / N

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  {D : G →* Matrix n n ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}

/-- The completeness relation, contracted with two matrices. -/
theorem sum_fierz (hT : IsColourBasis T) (hD : ∀ X, X ∈ lieAlgebra D ↔ X.trace = 0)
    (F F' : n → ℂ) (a c : n) :
    ∑ m, ∑ k, F m * F' k * (2 * ∑ e, (T e).val a m * (T e).val c k) =
      F c * F' a - F a * F' c / Fintype.card n := by
  simp only [hT.fierz_of_trace hD, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single c (fun m _ hm ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hm]) (by simp),
      Finset.sum_eq_single a (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
    simp
  · rw [Finset.sum_eq_single a (fun m _ hm ↦ Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hm])
      (by simp), Finset.sum_eq_single c (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
    simp [div_eq_mul_inv]

theorem two_mul_casimir_sub (hT : IsColourBasis T) (hD : ∀ X, X ∈ lieAlgebra D ↔ X.trace = 0) :
    ∑ e, (T e).val * (T e).val =
      (((antisymmetricCasimir (Fintype.card n) + 1 + 1 / Fintype.card n) / 2 : ℝ) : ℂ) •
        (1 : Matrix n n ℂ) := by
  have hN : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [hT.sum_mul_self_of_trace hD]
  congr 1
  rw [antisymmetricCasimir]
  push_cast
  field_simp
  ring

/-- **Parallel fluxes in the defining representation.** The two colour contractions
are interchanged by the part of the one-link Casimir left after subtracting
`antisymmetricCasimir N + 1`. -/
theorem casimir_coeff_pair (hT : IsColourBasis T)
    (hD : ∀ X, X ∈ lieAlgebra D ↔ X.trace = 0) (a b c d : n) :
    casimir T (coeff D a b * coeff D c d) =
      ((antisymmetricCasimir (Fintype.card n) + 1 : ℝ) : ℂ) •
        (coeff D a b * coeff D c d) + coeff D c b * coeff D a d := by
  have hC := two_mul_casimir_sub hT hD
  have key : ∀ (g : G) (a b c d : n), (2 : ℂ) * ∑ e, -((T e).val * D g) a b *
      -((T e).val * D g) c d = D g c b * D g a d - D g a b * D g c d / Fintype.card n :=
    fun g a b c d ↦ by
      rw [← sum_fierz hT hD (fun m ↦ D g m b) (fun k ↦ D g k d)]
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, neg_mul_neg]
      rw [Finset.sum_comm]
      simp only [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset n))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun e _ ↦ ?_
      ring
  refine ext fun g ↦ ?_
  rw [casimir_mul]
  simp only [casimir_coeff_of_eq_smul hC, add_apply, mul_apply, smul_apply, sum_apply,
    coeff_apply, leftGen_coeff_apply]
  rw [key]
  push_cast
  ring

/-- **The electric energy of two antisymmetric flux lines.** -/
theorem casimir_coeff_antisymm (hT : IsColourBasis T)
    (hD : ∀ X, X ∈ lieAlgebra D ↔ X.trace = 0) (a b c d : n) :
    casimir T (coeff D a b * coeff D c d - coeff D c b * coeff D a d) =
      (antisymmetricCasimir (Fintype.card n) : ℂ) •
        (coeff D a b * coeff D c d - coeff D c b * coeff D a d) := by
  rw [map_sub, casimir_coeff_pair hT hD, casimir_coeff_pair hT hD, smul_sub,
    Complex.ofReal_add, Complex.ofReal_one, add_smul, add_smul, one_smul, one_smul]
  abel

/-- **Parallel fluxes in the inverse matrix.** The two possible contractions of the colour indices
are interchanged by the part of the one-link Casimir left after subtracting
`antisymmetricCasimir N + 1`. -/
theorem casimir_coeffInv_pair (hT : IsColourBasis T)
    (hD : ∀ X, X ∈ lieAlgebra D ↔ X.trace = 0) (a b c d : n) :
    casimir T (coeffInv D a b * coeffInv D c d) =
      ((antisymmetricCasimir (Fintype.card n) + 1 : ℝ) : ℂ) •
        (coeffInv D a b * coeffInv D c d) + coeffInv D c b * coeffInv D a d := by
  have hC := two_mul_casimir_sub hT hD
  have hsymm : ∀ i j k l, ∑ e, (T e).val i j * (T e).val k l =
      ∑ e, (T e).val j i * (T e).val l k := fun i j k l ↦ by
    have h1 := hT.fierz_of_trace hD i j k l
    have h2 := hT.fierz_of_trace hD j i l k
    refine mul_left_cancel₀ two_ne_zero (h1.trans (Eq.trans ?_ h2.symm))
    simp only [and_comm, eq_comm]
  have key : ∀ (g : G) (a b c d : n), (2 : ℂ) * ∑ e, (D g⁻¹ * (T e).val) a b *
      (D g⁻¹ * (T e).val) c d =
        D g⁻¹ c b * D g⁻¹ a d - D g⁻¹ a b * D g⁻¹ c d / Fintype.card n :=
    fun g a b c d ↦ by
      have h1 := sum_fierz hT hD (fun m ↦ D g⁻¹ a m) (fun k ↦ D g⁻¹ c k) b d
      have h2 : ∑ m, ∑ k, D g⁻¹ a m * D g⁻¹ c k * (2 * ∑ e, (T e).val b m * (T e).val d k) =
          ∑ m, ∑ k, D g⁻¹ a m * D g⁻¹ c k * (2 * ∑ e, (T e).val m b * (T e).val k d) :=
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hsymm]
      rw [mul_comm (D g⁻¹ c b), ← h1, h2]
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset n))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun e _ ↦ ?_
      ring
  refine ext fun g ↦ ?_
  rw [casimir_mul]
  simp only [casimir_coeffInv_of_eq_smul hC, add_apply, mul_apply, smul_apply, sum_apply,
    coeffInv_apply, leftGen_coeffInv_apply]
  rw [key]
  push_cast
  ring

/-- **The electric energy of two antisymmetric flux lines backwards.** -/
theorem casimir_coeffInv_antisymm (hT : IsColourBasis T)
    (hD : ∀ X, X ∈ lieAlgebra D ↔ X.trace = 0) (a b c d : n) :
    casimir T (coeffInv D a b * coeffInv D c d - coeffInv D c b * coeffInv D a d) =
      (antisymmetricCasimir (Fintype.card n) : ℂ) •
        (coeffInv D a b * coeffInv D c d - coeffInv D c b * coeffInv D a d) := by
  rw [map_sub, casimir_coeffInv_pair hT hD, casimir_coeffInv_pair hT hD, smul_sub,
    Complex.ofReal_add, Complex.ofReal_one, add_smul, add_smul, one_smul, one_smul]
  abel

end RepFunctions

end LGT

end
