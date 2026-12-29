/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IsingCorrelations
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Averaging over changes of sign

An exponential with nonnegative coefficients in the spin products
again has nonnegative coefficients. For a countable sum it thus
suffices to check positivity on each finite family obtained by
changing signs, with the choice of origin allowed to vary.
-/

open Finset

noncomputable section

namespace LGT.Ising

variable {V : Type*} [Fintype V]

theorem IsPositive.exp_spin (S : Finset V) {c : ℝ} (hc : 0 ≤ c) :
    IsPositive fun σ ↦ Real.exp (c * spin S σ) := by
  classical
  have hs : 0 ≤ Real.sinh c := by
    rw [Real.sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)
  have he : (fun σ ↦ Real.exp (c * spin S σ)) =
      fun σ ↦ Real.cosh c + Real.sinh c * spin S σ := by
    funext σ
    rcases spin_eq S σ with h | h
    · rw [h, mul_one, mul_one, Real.cosh_add_sinh]
    rw [h, mul_neg_one, mul_neg_one, ← sub_eq_add_neg, Real.cosh_sub_sinh]
  rw [he]
  exact (IsPositive.const (Real.cosh_pos c).le).add ((isPositive_spin S).smul hs)

theorem IsPositive.exp {f : (V → ℤˣ) → ℝ} (hf : IsPositive f) :
    IsPositive fun σ ↦ Real.exp (f σ) := by
  classical
  obtain ⟨c, hc, he⟩ := hf
  simp only [he, Real.exp_sum]
  exact IsPositive.prod _ fun S _ ↦ IsPositive.exp_spin S (hc S)

/-- Each permutation in the finite family preserves the total sum.
It suffices that the sum over the parameter is nonnegative pointwise. -/
theorem tsum_nonneg_of_sum_perm {X : Type*} {f : X → ℝ} (hf : Summable f)
    (e : V → Equiv.Perm X) [Nonempty V] (he : ∀ x, 0 ≤ ∑ v, f (e v x)) :
    0 ≤ ∑' x, f x := by
  have hh : 0 ≤ ∑' x, ∑ v, f (e v x) := tsum_nonneg he
  rw [Summable.tsum_finsetSum (f := fun v x ↦ f (e v x))
    (fun v _ ↦ (e v).summable_iff.mpr hf)] at hh
  simp only [Equiv.tsum_eq, sum_const, card_univ, nsmul_eq_mul] at hh
  exact nonneg_of_mul_nonneg_right hh (by exact_mod_cast Fintype.card_pos (α := V))

end LGT.Ising
