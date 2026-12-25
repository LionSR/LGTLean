/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ColumnNorm
import LGTLean.Realization.SU2ClebschGordan

/-!
# The columns of the link variable of `SU(2)`

In the orthonormal basis `|J, a, a'⟩` of the untruncated link, `J = 2j` and `a = j + m`, the matrix
element `⟨K, b, b'| U_{ii'} |J, a, a'⟩` vanishes unless `K = J + 1` and `b = a + i`, `b' = a' + i'`,
or `K = J - 1` and `b = a + i - 1`, `b' = a' + i' - 1`: the selection rules of the coefficients
`⟨j m ½ (i - ½) | k n⟩` (`LGT.SU2Irreps.eq_of_repr_U_ne_zero`). A column has at most two entries.
Since `Σ_i U_{ii'}† U_{ii'} = 1`, the sum of their squares is at most one, so that the sum of their
absolute values is at most `√2` (`LGT.SU2Irreps.isColumnBounded_U`), for all spins. The same holds
for the reverse link variable.

## Main results

* `LGT.SU2Irreps.eq_of_repr_U_ne_zero` — the selection rules.
* `LGT.SU2Irreps.isColumnBounded_U`, `LGT.SU2Irreps.isColumnBounded_Urev` — **the columns of the
  link variable have sums of absolute values at most `√2`**.
-/

open ManyBody Matrix TauCeti TauCeti.SU2

noncomputable section

namespace LGT

namespace SU2Irreps

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} {hD : ∀ g, (D g).det = 1}

/-- The matrix elements of the link variable in the basis `|J, a, a'⟩`. -/
theorem repr_U_linkBasis (i i' : Fin 2) (x' x : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :
    linkBasis.repr ((normCoupling D hD).U i i' (linkBasis x')) x =
      ((√(((x'.1 : ℝ) + 1) / ((x.1 : ℝ) + 1)) * clebschGordan x'.1 1 x.1 x'.2.1 i x.2.1 *
        clebschGordan x'.1 1 x.1 x'.2.2 i' x.2.2 : ℝ) : ℂ) := by
  change (blockBasis x.1).repr ((normCoupling D hD).U i i' (linkBasis x') x.1) x.2 = _
  have h1 : linkBasis x' = DFinsupp.single x'.1 (blockBasis x'.1 x'.2) := by
    rw [linkBasis, dfinsuppBasis_apply]
  have h2 : ∀ a a', toOrthonormal x'.1 x'.1 (blockBasis x'.1 x'.2) a a' =
      if x'.2 = (a, a') then 1 else 0 := fun a a' ↦ by
    rw [← blockBasis_repr_apply x'.1 _ (a, a'), Module.Basis.repr_self, Finsupp.single_apply]
  rw [blockBasis_repr_apply, h1, toOrthonormal_normCoupling_U_single]
  simp only [h2, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_product', Finset.sum_eq_single x'.2]
  · simp
  · exact fun a _ ha ↦ ite_eq_right (Ne.symm ha)
  · exact fun h ↦ absurd (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩) h

/-- The selection rule of the Clebsch–Gordan coefficients with spin one half. -/
theorem eq_of_clebschGordan_ne_zero {J K a b : ℕ} (ha : a ≤ J) {i : Fin 2}
    (h : clebschGordan J 1 K a i b ≠ 0) :
    (K = J + 1 ∧ b = a + i) ∨ (J = K + 1 ∧ b + 1 = a + i) := by
  by_contra h1
  refine h ?_
  fin_cases i
  · change clebschGordan J 1 K a 0 b = 0
    change ¬(K = J + 1 ∧ b = a ∨ J = K + 1 ∧ b + 1 = a) at h1
    rw [clebschGordan_one_zero ha, ite_eq_right fun h2 ↦ h1 (.inl h2),
      ite_eq_right fun h2 ↦ h1 (.inr ⟨h2.1, h2.2.symm⟩), add_zero]
  · change clebschGordan J 1 K a 1 b = 0
    change ¬(K = J + 1 ∧ b = a + 1 ∨ J = K + 1 ∧ b + 1 = a + 1) at h1
    rw [clebschGordan_one_one ha, ite_eq_right fun h2 ↦ h1 (.inl h2),
      ite_eq_right fun h2 ↦ h1 (.inr ⟨h2.1, by rw [h2.2]⟩), sub_zero]

/-- **The selection rules of the link variable**: `U_{ii'}` sends `|J, a, a'⟩` to a combination of
`|J + 1, a + i, a' + i'⟩` and `|J - 1, a + i - 1, a' + i' - 1⟩`. -/
theorem eq_of_repr_U_ne_zero {i i' : Fin 2} {x' x : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)}
    (h : linkBasis.repr ((normCoupling D hD).U i i' (linkBasis x')) x ≠ 0) :
    (x.1 = x'.1 + 1 ∧ (x.2.1 : ℕ) = x'.2.1 + i ∧ (x.2.2 : ℕ) = x'.2.2 + i') ∨
      (x'.1 = x.1 + 1 ∧ (x.2.1 : ℕ) + 1 = x'.2.1 + i ∧ (x.2.2 : ℕ) + 1 = x'.2.2 + i') := by
  rw [repr_U_linkBasis, Complex.ofReal_ne_zero] at h
  have h1 := eq_of_clebschGordan_ne_zero (Nat.le_of_lt_succ x'.2.1.2)
    (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  have h2 := eq_of_clebschGordan_ne_zero (Nat.le_of_lt_succ x'.2.2.2) (right_ne_zero_of_mul h)
  omega

/-- A column of the link variable has at most two entries. -/
theorem card_support_repr_U_le (i i' : Fin 2) (x' : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :
    (linkBasis.repr ((normCoupling D hD).U i i' (linkBasis x'))).support.card ≤ 2 := by
  classical
  refine (Finset.card_le_card_of_injOn (t := {x'.1 + 1, x'.1 - 1}) (fun x ↦ x.1)
    (fun x hx ↦ ?_) fun x hx y hy hxy ↦ ?_).trans Finset.card_le_two
  · have h := eq_of_repr_U_ne_zero (Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hx))
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    omega
  · have h1 := eq_of_repr_U_ne_zero (Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hx))
    have h2 := eq_of_repr_U_ne_zero (Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hy))
    obtain ⟨K, a, a'⟩ := x
    obtain ⟨K', b, b'⟩ := y
    obtain rfl : K = K' := hxy
    dsimp only at h1 h2
    have h3 : a = b := Fin.ext (by omega)
    have h4 : a' = b' := Fin.ext (by omega)
    rw [h3, h4]

/-- The link variable is a contraction. -/
theorem isBoundedBy_U (i i' : Fin 2) :
    IsBoundedBy linkBasis ((normCoupling D hD).U i i') 1 := by
  refine isBoundedBy_one_of_sum (A := fun k ↦ (normCoupling D hD).U k i')
    (A' := fun k ↦ (normCoupling D hD).Urev i' k) (fun k ↦ IsAdjoint.symm fun Ψ Φ ↦ ?_) ?_ i
  · rw [← linkInnerHom_eq_basisInner, ← linkInnerHom_eq_basisInner]
    exact linkInnerHom_Urev hD i' k Ψ Φ
  · have h := congrFun (congrFun (normCoupling_isInvertible hD).2 i') i'
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    exact h

/-- **The columns of the link variable have sums of absolute values at most `√2`.** -/
theorem isColumnBounded_U (i i' : Fin 2) :
    IsColumnBounded linkBasis ((normCoupling D hD).U i i') √2 := fun x ↦ by
  refine (normOne_le_of_card (card_support_repr_U_le i i' x)).trans ?_
  have h1 := isBoundedBy_U (D := D) (hD := hD) i i' (linkBasis x)
  have h2 : ‖toL2 linkBasis (linkBasis x)‖ = 1 := by
    rw [toL2_basis]
    simp
  rw [h2, mul_one] at h1
  exact (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans_eq (by simp)

/-- **The columns of the reverse link variable have sums of absolute values at most `√2`.** -/
theorem isColumnBounded_Urev (i i' : Fin 2) :
    IsColumnBounded linkBasis ((normCoupling D hD).Urev i i') √2 := by
  rw [normCoupling_Urev]
  have h := fun (c : ℂ) (hc : ‖c‖ = 1) (j l : Fin 2) ↦
    ((isColumnBounded_U (D := D) (hD := hD) j l).smul c).mono (by rw [hc, one_mul])
  fin_cases i <;> fin_cases i' <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.sum_univ_two, eps_apply_zero_zero,
      eps_apply_zero_one, eps_apply_one_zero, eps_apply_one_one, mul_zero, zero_mul, zero_smul,
      add_zero, zero_add] <;> exact h _ (by simp) _ _

end SU2Irreps

end LGT
