/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.SU2Normalization

/-!
# The entries of the untruncated `SU(2)` link variable commute

The entries `U_{mm'}` of the link variable of `SU(2)` are the multiplications by the functions
`g ↦ g_{mm'}` on the group, and commute with one another. In the representation basis the link
variable is given by Clebsch–Gordan coefficients (`LGT.SU2Irreps.normCoupling`) and this is not
visible. It follows from the two identities `Uᵀ ε U = ε` and `U ε Uᵀ = ε`
(`LGT.SU2Irreps.sum_eps_U_mul_U`, `LGT.SU2Irreps.sum_eps_U_mul_U'`) alone: written out for the four
entries they are the vanishing of four commutators and

`U₀₀ U₁₁ - U₁₀ U₀₁ = 1 = U₀₀ U₁₁ - U₀₁ U₁₀`, `U₁₁ U₀₀ - U₀₁ U₁₀ = 1`,

which give the other two.

The truncated link variables do not commute; the statement is that of the untruncated link.

Source: Zohar and Burrello, arXiv:1409.3085v2, lines 60–98 (the group-element basis) and 460–493
(the link variable of the representation basis).

## Main results

* `LGT.SU2Irreps.commute_normCoupling_U_U` — the entries of the link variable commute.
* `LGT.SU2Irreps.commute_normCoupling_U_Urev`, `LGT.SU2Irreps.commute_normCoupling_Urev_Urev` —
  so do those of the reverse link variable, with them and with one another.
-/

noncomputable section

namespace LGT

/-- Four elements of a ring that satisfy the relations of `Uᵀ ε U = ε` and `U ε Uᵀ = ε` for a
`2 × 2` matrix `U` commute. -/
theorem commute_of_eps_relations {R : Type*} [Ring R] {u : Matrix (Fin 2) (Fin 2) R}
    (h00 : u 0 0 * u 1 0 - u 1 0 * u 0 0 = 0) (h11 : u 0 1 * u 1 1 - u 1 1 * u 0 1 = 0)
    (h01 : u 0 0 * u 1 1 - u 1 0 * u 0 1 = 1) (k00 : u 0 0 * u 0 1 - u 0 1 * u 0 0 = 0)
    (k11 : u 1 0 * u 1 1 - u 1 1 * u 1 0 = 0) (k01 : u 0 0 * u 1 1 - u 0 1 * u 1 0 = 1)
    (k10 : u 1 1 * u 0 0 - u 1 0 * u 0 1 = 1) (a b c d : Fin 2) :
    Commute (u a b) (u c d) := by
  have e1 : Commute (u 0 0) (u 1 0) := sub_eq_zero.1 h00
  have e2 : Commute (u 0 1) (u 1 1) := sub_eq_zero.1 h11
  have e3 : Commute (u 0 0) (u 0 1) := sub_eq_zero.1 k00
  have e4 : Commute (u 1 0) (u 1 1) := sub_eq_zero.1 k11
  have e5 : Commute (u 1 0) (u 0 1) := sub_right_injective (h01.trans k01.symm)
  have e6 : Commute (u 0 0) (u 1 1) := sub_left_injective (h01.trans k10.symm)
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
    | exact Commute.refl _
    | assumption
    | exact Commute.symm (by assumption)

namespace SU2Irreps

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1)

/-- **The entries of the untruncated link variable of `SU(2)` commute.** -/
theorem commute_normCoupling_U_U (a b c d : Fin 2) :
    Commute ((normCoupling D hD).U a b) ((normCoupling D hD).U c d) := by
  have h := sum_eps_U_mul_U hD
  have h' := sum_eps_U_mul_U' hD
  simp only [Fin.sum_univ_two, eps_apply_zero_zero, eps_apply_one_one, zero_smul, zero_add,
    add_zero] at h h'
  have e00 := h 0 0
  have e11 := h 1 1
  have e01 := h 0 1
  have f00 := h' 0 0
  have f11 := h' 1 1
  have f01 := h' 0 1
  have f10 := h' 1 0
  simp only [eps_apply_zero_one, eps_apply_one_zero, eps_apply_zero_zero, eps_apply_one_one,
    one_smul, zero_smul, neg_smul, ← sub_eq_add_neg] at e00 e11 e01 f00 f11 f01 f10
  exact commute_of_eps_relations (u := Matrix.of (normCoupling D hD).U) e00 e11 e01 f00 f11 f01
    (by rw [← neg_sub]; exact neg_eq_iff_eq_neg.2 f10) a b c d

/-- The entries of the link variable commute with those of the reverse link variable. -/
theorem commute_normCoupling_U_Urev (a b c d : Fin 2) :
    Commute ((normCoupling D hD).U a b) ((normCoupling D hD).Urev c d) := by
  rw [normCoupling_Urev]
  exact Commute.sum_right _ _ _ fun j _ ↦ Commute.sum_right _ _ _ fun l _ ↦
    (commute_normCoupling_U_U hD a b j l).smul_right _

/-- The entries of the reverse link variable commute. -/
theorem commute_normCoupling_Urev_Urev (a b c d : Fin 2) :
    Commute ((normCoupling D hD).Urev a b) ((normCoupling D hD).Urev c d) := by
  rw [normCoupling_Urev]
  exact Commute.sum_left _ _ _ fun j _ ↦ Commute.sum_left _ _ _ fun l _ ↦
    (commute_normCoupling_U_Urev hD j l c d).smul_left _

end SU2Irreps

end LGT
