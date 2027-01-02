/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SlabTimes
import LGTLean.Net.TwoTimes
import Mathlib.Algebra.Order.Chebyshev

/-!
# Closed histories of independent variables

A variable with values in a set with `q` elements keeps its value in a step with the weight one, and
is renewed at the rate `x`.

* `LGT.HistoryCells.le_sum_link`: the closed histories with `R` steps of one variable have a total
  weight of at least `(1 + q x) ^ R`.
* `LGT.HistoryCells.sum_link_le`, `LGT.HistoryCells.sum_const_link_le`: it is at most
  `q (1 + q x) ^ R`, and that of the constant ones at most `q (1 + x) ^ R`.
* `LGT.HistoryCells.le_sum_kernel_link`: the lower bound for an even number of steps, if the new
  value is chosen with a symmetric matrix whose rows have the mean one.
* `LGT.MatterCells.le_sum_steps`, `LGT.MatterCells.le_sum_kernel_steps`: the same for finitely many
  independent variables.
-/

open Finset

noncomputable section

namespace LGT

variable {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]

namespace HistoryCells

/-- The closed histories of one link. -/
theorem sum_link_eq (R : ℕ) [NeZero R] (x : ℝ) :
    ∑ h : ZMod R → G, ∏ t, (x + if h (t + 1) = h t then 1 else 0) =
      Fintype.card G + ((1 + Fintype.card G * x) ^ R - 1) := by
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
  field_simp

/-- The closed histories of one link from below. -/
theorem le_sum_link (R : ℕ) [NeZero R] (x : ℝ) : (1 + Fintype.card G * x) ^ R ≤
    ∑ h : ZMod R → G, ∏ t, (x + if h (t + 1) = h t then 1 else 0) := by
  have h2 : (1 : ℝ) ≤ Fintype.card G := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fintype.card_ne_zero (α := G))
  rw [sum_link_eq]
  linarith

/-- **The closed histories of one link from above.** -/
theorem sum_link_le (R : ℕ) [NeZero R] {x : ℝ} (hx : 0 ≤ x) :
    ∑ h : ZMod R → G, ∏ t, (x + if h (t + 1) = h t then 1 else 0) ≤
      Fintype.card G * (1 + Fintype.card G * x) ^ R := by
  have hq : (1 : ℝ) ≤ Fintype.card G := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fintype.card_ne_zero (α := G))
  have h1 : 1 ≤ (1 + Fintype.card G * x) ^ R := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  rw [sum_link_eq]
  nlinarith

omit [Nonempty G] in
open scoped Classical in
/-- The constant histories of one link. -/
theorem sum_const_link_le (R : ℕ) [NeZero R] {x : ℝ} (hx : 0 ≤ x) :
    ∑ h : ZMod R → G, (if ∀ t, h (t + 1) = h t then
        ∏ t, (x + if h (t + 1) = h t then 1 else 0) else 0) ≤
      Fintype.card G * (1 + x) ^ R := by
  have h1 : ∀ h : ZMod R → G, (∀ t, h (t + 1) = h t) → h = fun _ ↦ h 0 := fun h H ↦ by
    have h2 : ∀ k : ℕ, h (k : ZMod R) = h 0 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, H, ih]
    exact funext fun t ↦ by rw [← ZMod.natCast_zmod_val t, h2]
  rw [← sum_filter]
  refine (sum_le_card_nsmul _ _ ((1 + x) ^ R) fun h hh ↦ le_of_eq ?_).trans ?_
  · rw [prod_congr rfl fun t _ ↦ by rw [ite_eq_left ((mem_filter.1 hh).2 t), add_comm],
      prod_const, card_univ, ZMod.card]
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← card_univ]
    exact_mod_cast card_le_card_of_injOn (fun h : ZMod R → G ↦ h 0)
      (fun _ _ ↦ mem_coe.2 (mem_univ _)) fun h hh h' hh' H ↦ by
        rw [h1 h (mem_filter.1 (mem_coe.1 hh)).2, h1 h' (mem_filter.1 (mem_coe.1 hh')).2]
        exact funext fun _ ↦ H

/-- **The closed histories of one link with a symmetric matrix** whose rows have the mean one, from
below, for an even number of steps. -/
theorem le_sum_kernel_link (n : ℕ) [NeZero (2 * n)] {K : G → G → ℝ} (hK : ∀ a b, K a b = K b a)
    (hK1 : ∀ a, ∑ b, K a b = Fintype.card G) (x : ℝ) : (1 + Fintype.card G * x) ^ (2 * n) ≤
      ∑ h : ZMod (2 * n) → G, ∏ t,
        (x * K (h t) (h (t + 1)) + if h (t + 1) = h t then 1 else 0) := by
  set q : ℝ := (Fintype.card G : ℝ) with hq
  have hq0 : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  set A : Matrix G G ℝ := Matrix.of fun a b ↦ x * K a b + if b = a then 1 else 0 with hA
  have hAs : A.IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial, hA, Matrix.of_apply, hK b a,
      @eq_comm G a b]
  have hrow : ∀ k a, ∑ b, (A ^ k) a b = (1 + q * x) ^ k := fun k ↦ by
    induction k with
    | zero => intro a; simp [Matrix.one_apply]
    | succ k ih =>
      intro a
      simp only [pow_succ', Matrix.mul_apply]
      rw [sum_comm]
      simp only [← mul_sum, ih, ← sum_mul]
      congr 1
      simp only [hA, Matrix.of_apply, sum_add_distrib, ← mul_sum, hK1, sum_ite_eq', mem_univ,
        ite_true]
      ring
  have h1 : ∑ h : ZMod (2 * n) → G, ∏ t, (x * K (h t) (h (t + 1)) +
      if h (t + 1) = h t then 1 else 0) = (A ^ (2 * n)).trace := by
    have h2 : ∀ k, TwoTimes.orderedProd (fun _ ↦ A) k = A ^ k := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [TwoTimes.orderedProd, ih, pow_succ]
    rw [← h2, ← TwoTimes.sum_circle]
    exact sum_congr rfl fun h _ ↦ (prod_range_eq (2 * n) fun t ↦ A (h t) (h (t + 1))).symm
  have h2 : ∀ a b, (A ^ n) b a = (A ^ n) a b := fun a b ↦ by
    have h3 := congrFun (congrFun (hAs.pow n) a) b
    rwa [Matrix.conjTranspose_apply, star_trivial] at h3
  rw [h1, two_mul, pow_add A, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, h2]
  simp only [← sq]
  have h3 : ∀ a, (1 + q * x) ^ (n + n) / q ≤ ∑ b, (A ^ n) a b ^ 2 := fun a ↦ by
    have h4 := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun b ↦ (A ^ n) a b)
    rw [hrow, card_univ, ← hq, ← pow_mul, mul_two] at h4
    rwa [div_le_iff₀' hq0]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun a _ ↦ h3 a)
  rw [sum_const, card_univ, nsmul_eq_mul, ← hq]
  field_simp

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

/-- The histories of independent variables with symmetric matrices. -/
theorem le_sum_kernel_steps {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ) [NeZero (2 * n)]
    {K : V → G → G → ℝ} (hK : ∀ e a b, K e a b = K e b a)
    (hK1 : ∀ e a, ∑ b, K e a b = Fintype.card G) {z : V → ℝ} (hz : ∀ e, 0 ≤ z e) :
    ∏ e, (1 + Fintype.card G * z e) ^ (2 * n) ≤ ∑ g : V × ZMod (2 * n) → G,
      ∏ t, ∏ e, (z e * K e (g (e, t)) (g (e, t + 1)) +
        if g (e, t + 1) = g (e, t) then 1 else 0) := by
  have h1 : ∑ g : V × ZMod (2 * n) → G, ∏ t, ∏ e, (z e * K e (g (e, t)) (g (e, t + 1)) +
      if g (e, t + 1) = g (e, t) then 1 else 0) =
      ∑ γ : V → ZMod (2 * n) → G, ∏ e, ∏ t, (z e * K e (γ e t) (γ e (t + 1)) +
        if γ e (t + 1) = γ e t then 1 else 0) :=
    Fintype.sum_equiv (Equiv.curry _ _ _) _ _ fun g ↦ prod_comm
  have h3 := (prod_univ_sum (fun _ : V ↦ (univ : Finset (ZMod (2 * n) → G))) fun e γ ↦
    ∏ t, (z e * K e (γ t) (γ (t + 1)) + if γ (t + 1) = γ t then 1 else 0)).symm
  rw [Fintype.piFinset_univ] at h3
  rw [h1, h3]
  exact prod_le_prod₀ (fun e _ ↦ pow_nonneg (by have := hz e; positivity) _)
    fun e _ ↦ le_sum_kernel_link n (hK e) (hK1 e) (z e)

end MatterCells

end LGT

end
