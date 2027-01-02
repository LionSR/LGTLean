/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SlabTimes
import LGTLean.Net.TwoTimes

/-!
# Closed histories of independent variables

A variable with values in a set with `q` elements keeps its value in a step with the weight one, and
is renewed at the rate `x`.

* `LGT.HistoryCells.le_sum_link`: the closed histories with `R` steps of one variable have a total
  weight of at least `(1 + q x) ^ R`.
* `LGT.MatterCells.le_sum_steps`: the same for finitely many independent variables.
-/

open Finset

noncomputable section

namespace LGT

variable {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]

namespace HistoryCells

/-- The closed histories of one link. -/
theorem le_sum_link (R : ℕ) [NeZero R] (x : ℝ) : (1 + Fintype.card G * x) ^ R ≤
    ∑ h : ZMod R → G, ∏ t, (x + if h (t + 1) = h t then 1 else 0) := by
  set q : ℝ := (Fintype.card G : ℝ) with hq
  have hq0 : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  set A : Matrix G G ℝ := Matrix.of fun a b ↦ x + if b = a then 1 else 0 with hA
  have hpow : ∀ k a b, (A ^ k) a b = (if b = a then 1 else 0) + ((1 + q * x) ^ k - 1) / q :=
    fun k ↦ by
      induction k with
      | zero => intro a b; simp [Matrix.one_apply, eq_comm]
      | succ k ih =>
        intro a b
        have hA' : ∀ c, A c b = x + if b = c then 1 else 0 := fun _ ↦ rfl
        rw [pow_succ, Matrix.mul_apply]
        simp only [ih, hA', add_mul, mul_add, sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite,
          mul_one, mul_zero, sum_ite_eq', sum_ite_eq, sum_const, card_univ, nsmul_eq_mul, mem_univ,
          ite_true, ← hq]
        split_ifs <;> field_simp <;> ring
  have h1 : ∑ h : ZMod R → G, ∏ t, (x + if h (t + 1) = h t then 1 else 0) = (A ^ R).trace := by
    have h2 : ∀ k, TwoTimes.orderedProd (fun _ ↦ A) k = A ^ k := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [TwoTimes.orderedProd, ih, pow_succ]
    rw [← h2, ← TwoTimes.sum_circle]
    exact sum_congr rfl fun h _ ↦ (prod_range_eq R fun t ↦ A (h t) (h (t + 1))).symm
  rw [h1, Matrix.trace]
  simp only [Matrix.diag_apply, hpow, ite_true, sum_const, card_univ, nsmul_eq_mul, ← hq]
  have h2 : (1 : ℝ) ≤ q := by
    rw [hq]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fintype.card_ne_zero (α := G))
  have h3 : q * (1 + ((1 + q * x) ^ R - 1) / q) = q + ((1 + q * x) ^ R - 1) := by
    field_simp
  rw [h3]
  linarith

end HistoryCells

namespace MatterCells

open HistoryCells

/-- The histories of independent variables. -/
theorem le_sum_steps {V : Type*} [Fintype V] [DecidableEq V] (R : ℕ) [NeZero R] {z : V → ℝ}
    (hz : ∀ e, 0 ≤ z e) : ∏ e, (1 + Fintype.card G * z e) ^ R ≤
      ∑ g : V × ZMod R → G, ∏ t, ∏ e, (z e + if g (e, t + 1) = g (e, t) then 1 else 0) := by
  have h1 : ∑ g : V × ZMod R → G, ∏ t, ∏ e, (z e + if g (e, t + 1) = g (e, t) then 1 else 0) =
      ∑ γ : V → ZMod R → G, ∏ e, ∏ t, (z e + if γ e (t + 1) = γ e t then 1 else 0) :=
    Fintype.sum_equiv (Equiv.curry _ _ _) _ _ fun g ↦ prod_comm
  have h3 := (prod_univ_sum (fun _ : V ↦ (univ : Finset (ZMod R → G))) fun e γ ↦
    ∏ t, (z e + if γ (t + 1) = γ t then 1 else 0)).symm
  rw [Fintype.piFinset_univ] at h3
  rw [h1, h3]
  exact prod_le_prod₀ (fun e _ ↦ pow_nonneg (by have := hz e; positivity) _)
    fun e _ ↦ le_sum_link R (z e)

end MatterCells

end LGT

end
