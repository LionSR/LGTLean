/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic

/-!
# Averages over squares on the torus

For a real function `s` on `(ℤ/L)²` let `B_x^n(s)` be the mean over the `n × n` square with the
corner `x` (`LGT.Block.average`), with the coefficients `c_x^n` (`LGT.Block.coefficient`).

* The difference of `B` for two squares that differ by a shift of `j ≤ n` steps in a direction is
  the sum over the links of a flow `f` times the differences of `s`, with `Σ f² ≤ 1`
  (`LGT.Block.average_sub_eq`, `LGT.Block.sum_flow_sq_le`), and `Σ μ² ≤ 4/n²` for its coefficients
  (`LGT.Block.sum_sub_sq_le`).
* `B_x^{2n}` is the mean of four `B^n` (`LGT.Block.average_two_mul`).
* **Doubling.** If a seminorm of the difference of two averages is at most `κ/√n` for every such
  shift, it is at most `12 κ/√n` for any two squares of the side `n`
  (`LGT.Block.seminorm_sub_le`), uniformly in `L`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Block

variable {L : ℕ} [NeZero L]

/-- The point `x + (i, k)`. -/
def shift (x : Fin 2 → ZMod L) (i k : ℕ) : Fin 2 → ZMod L := x + ![(i : ZMod L), (k : ZMod L)]

/-- The mean over a square. -/
def average (n : ℕ) (x : Fin 2 → ZMod L) (s : (Fin 2 → ZMod L) → ℝ) : ℝ :=
  ((n : ℝ) ^ 2)⁻¹ * ∑ i ∈ range n, ∑ k ∈ range n, s (shift x i k)

/-- The coefficients of the mean. -/
def coefficient (n : ℕ) (x p : Fin 2 → ZMod L) : ℝ :=
  ((n : ℝ) ^ 2)⁻¹ * ∑ i ∈ range n, ∑ k ∈ range n, if shift x i k = p then 1 else 0

theorem average_eq (n : ℕ) (x : Fin 2 → ZMod L) (s : (Fin 2 → ZMod L) → ℝ) :
    average n x s = ∑ p, coefficient n x p * s p := by
  have h1 : ∀ p, coefficient n x p * s p = ((n : ℝ) ^ 2)⁻¹ *
      ∑ i ∈ range n, ∑ k ∈ range n, if shift x i k = p then s p else 0 := fun p ↦ by
    rw [coefficient, mul_assoc, sum_mul]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_mul]
    exact sum_congr rfl fun k _ ↦ by split_ifs <;> simp
  have h2 : ∑ p, ∑ i ∈ range n, ∑ k ∈ range n, (if shift x i k = p then s p else 0) =
      ∑ i ∈ range n, ∑ k ∈ range n, s (shift x i k) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ ↦ by simp
  rw [sum_congr rfl fun p _ ↦ h1 p, ← mul_sum, average, h2]

theorem coefficient_nonneg (n : ℕ) (x p : Fin 2 → ZMod L) : 0 ≤ coefficient n x p :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity)

theorem natCast_inj {i i' : ℕ} (hi : i < L) (hi' : i' < L) (h : (i : ZMod L) = i') : i = i' := by
  have h1 := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hi'] at h1

theorem coefficient_le {n : ℕ} (hn : n ≤ L) (x p : Fin 2 → ZMod L) :
    coefficient n x p ≤ ((n : ℝ) ^ 2)⁻¹ := by
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [← sum_product']
  by_cases h : ∃ q ∈ range n ×ˢ range n, shift x q.1 q.2 = p
  · obtain ⟨q, hq, h⟩ := h
    rw [sum_eq_single q]
    · split_ifs; norm_num
    · intro q' hq' hne
      refine ite_eq_right fun h' ↦ hne ?_
      obtain ⟨h1, h2⟩ := mem_product.1 hq
      obtain ⟨h3, h4⟩ := mem_product.1 hq'
      have h5 := add_left_cancel (h'.trans h.symm)
      refine Prod.ext (natCast_inj ((mem_range.1 h3).trans_le hn) ((mem_range.1 h1).trans_le hn)
        (congrFun h5 0)) (natCast_inj ((mem_range.1 h4).trans_le hn)
          ((mem_range.1 h2).trans_le hn) (congrFun h5 1))
    · exact fun h' ↦ (h' hq).elim
  · push Not at h
    rw [sum_eq_zero fun q hq ↦ ite_eq_right (h q hq)]
    norm_num

theorem sum_coefficient {n : ℕ} (hn : 0 < n) (x : Fin 2 → ZMod L) :
    ∑ p, coefficient n x p = 1 := by
  have h1 := average_eq n x fun _ ↦ 1
  simp only [mul_one] at h1
  rw [← h1, average]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn
  field_simp

theorem sum_coefficient_sq {n : ℕ} (hn : 0 < n) (hnL : n ≤ L) (x : Fin 2 → ZMod L) :
    ∑ p, coefficient n x p ^ 2 ≤ ((n : ℝ) ^ 2)⁻¹ := by
  calc _ ≤ ∑ p, ((n : ℝ) ^ 2)⁻¹ * coefficient n x p := sum_le_sum fun p _ ↦ by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (coefficient_le hnL x p) (coefficient_nonneg n x p)
    _ = _ := by rw [← mul_sum, sum_coefficient hn, mul_one]

/-- The coefficients of a difference. -/
theorem sum_sub_sq_le {n : ℕ} (hn : 0 < n) (hnL : n ≤ L) (x y : Fin 2 → ZMod L) :
    ∑ p, (coefficient n x p - coefficient n y p) ^ 2 ≤ 4 / (n : ℝ) ^ 2 := by
  have h1 : ∀ p, (coefficient n x p - coefficient n y p) ^ 2 ≤
      2 * coefficient n x p ^ 2 + 2 * coefficient n y p ^ 2 := fun p ↦ by
    nlinarith [sq_nonneg (coefficient n x p + coefficient n y p)]
  refine (sum_le_sum fun p _ ↦ h1 p).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h2 := sum_coefficient_sq hn hnL x
  have h3 := sum_coefficient_sq hn hnL y
  rw [div_eq_mul_inv]
  linarith

/-- The flow for a shift by `j` steps in the direction `ν`. -/
def flow (n j : ℕ) (x : Fin 2 → ZMod L) (ν : Fin 2) (e : (Fin 2 → ZMod L) × Fin 2) : ℝ :=
  if e.2 = ν then ∑ i ∈ range j, coefficient n (x + Pi.single ν (i : ZMod L)) e.1 else 0

theorem shift_add (x v : Fin 2 → ZMod L) (i k : ℕ) : shift (x + v) i k = shift x i k + v := by
  rw [shift, shift, add_right_comm]

theorem average_sub_eq (n j : ℕ) (x : Fin 2 → ZMod L) (ν : Fin 2) (s : (Fin 2 → ZMod L) → ℝ) :
    ∑ e, flow n j x ν e * (s e.1 - s (e.1 + Pi.single e.2 1)) =
      average n x s - average n (x + Pi.single ν (j : ZMod L)) s := by
  have h1 : ∑ e, flow n j x ν e * (s e.1 - s (e.1 + Pi.single e.2 1)) =
      ∑ i ∈ range j, ∑ p, coefficient n (x + Pi.single ν (i : ZMod L)) p *
        (s p - s (p + Pi.single ν 1)) := by
    rw [Fintype.sum_prod_type_right, sum_eq_single ν]
    · simp only [flow, ite_true, sum_mul]
      exact sum_comm
    · intro ν' _ hne
      exact sum_eq_zero fun p _ ↦ by simp [flow, hne]
    · exact fun h ↦ (h (mem_univ _)).elim
  have h2 : ∀ i : ℕ, ∑ p, coefficient n (x + Pi.single ν (i : ZMod L)) p *
      (s p - s (p + Pi.single ν 1)) = average n (x + Pi.single ν (i : ZMod L)) s -
        average n (x + Pi.single ν ((i + 1 : ℕ) : ZMod L)) s := fun i ↦ by
    simp only [mul_sub, sum_sub_distrib]
    have h3 := average_eq n (x + Pi.single ν (i : ZMod L)) fun p ↦ s (p + Pi.single ν 1)
    rw [← average_eq, ← h3]
    congr 1
    rw [average, average]
    congr 1
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    rw [shift_add, shift_add, add_assoc, ← Pi.single_add]
    push_cast
    rfl
  rw [h1, sum_congr rfl fun i _ ↦ h2 i, sum_range_sub']
  simp

theorem sum_flow_sq_le {n j : ℕ} (hn : 0 < n) (hnL : n ≤ L) (hj : j ≤ n) (x : Fin 2 → ZMod L)
    (ν : Fin 2) : ∑ e, flow n j x ν e ^ 2 ≤ 1 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h0 : ∀ e, 0 ≤ flow n j x ν e := fun e ↦ by
    unfold flow
    split_ifs
    · exact sum_nonneg fun _ _ ↦ coefficient_nonneg _ _ _
    · exact le_rfl
  have h1 : ∀ e, flow n j x ν e ≤ j / (n : ℝ) ^ 2 := fun e ↦ by
    unfold flow
    split_ifs
    · refine (sum_le_sum fun i _ ↦ coefficient_le hnL _ _).trans_eq ?_
      rw [sum_const, card_range, nsmul_eq_mul, div_eq_mul_inv]
    · positivity
  have h2 : ∑ e, flow n j x ν e = j := by
    rw [Fintype.sum_prod_type_right, sum_eq_single ν]
    · simp only [flow, ite_true]
      rw [sum_comm, sum_congr rfl fun i _ ↦ sum_coefficient hn _, sum_const, card_range,
        nsmul_eq_mul, mul_one]
    · intro ν' _ hne
      exact sum_eq_zero fun p _ ↦ by simp [flow, hne]
    · exact fun h ↦ (h (mem_univ _)).elim
  calc _ ≤ ∑ e, j / (n : ℝ) ^ 2 * flow n j x ν e := sum_le_sum fun e _ ↦ by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (h1 e) (h0 e)
    _ = (j : ℝ) ^ 2 / (n : ℝ) ^ 2 := by rw [← mul_sum, h2]; ring
    _ ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hj) 2

theorem shift_zero (x : Fin 2 → ZMod L) (i k : ℕ) :
    shift x i k = x + Pi.single 0 (i : ZMod L) + Pi.single 1 (k : ZMod L) := by
  funext μ
  fin_cases μ <;> simp [shift]

/-- **The mean over a square of twice the side** is the mean of four means. -/
theorem average_two_mul {n : ℕ} (hn : 0 < n) (x : Fin 2 → ZMod L) (s : (Fin 2 → ZMod L) → ℝ) :
    average (2 * n) x s = (average n x s + average n (x + Pi.single 0 (n : ZMod L)) s +
      average n (x + Pi.single 1 (n : ZMod L)) s +
        average n (x + Pi.single 0 (n : ZMod L) + Pi.single 1 (n : ZMod L)) s) / 4 := by
  have h1 : ∀ g : ℕ → ℝ, ∑ i ∈ range (2 * n), g i =
      ∑ i ∈ range n, g i + ∑ i ∈ range n, g (n + i) := fun g ↦ by
    rw [two_mul, sum_range_add]
  have h2 : ∀ (x : Fin 2 → ZMod L) (i k a b : ℕ), shift x (a + i) (b + k) =
      shift (x + Pi.single 0 (a : ZMod L) + Pi.single 1 (b : ZMod L)) i k := fun x i k a b ↦ by
    funext μ
    fin_cases μ <;> simp [shift] <;> ring
  have e1 : ∀ (x : Fin 2 → ZMod L) (i k : ℕ),
      shift x i (n + k) = shift (x + Pi.single 1 (n : ZMod L)) i k := fun x i k ↦ by
    have := h2 x i k 0 n
    simpa using this
  have e2 : ∀ (x : Fin 2 → ZMod L) (i k : ℕ),
      shift x (n + i) k = shift (x + Pi.single 0 (n : ZMod L)) i k := fun x i k ↦ by
    have := h2 x i k n 0
    simpa using this
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  simp only [average]
  simp only [h1, e1, e2, sum_add_distrib]
  rw [add_right_comm x (Pi.single 1 _) (Pi.single 0 _)]
  push_cast
  field_simp
  ring

/-! ### Doubling -/

section Doubling

variable {d : ℕ → (Fin 2 → ZMod L) → ℕ → (Fin 2 → ZMod L) → ℝ} {κ : ℝ}
  (htri : ∀ n x n' x' n'' x'', d n x n'' x'' ≤ d n x n' x' + d n' x' n'' x'')

include htri

/-- All doublings, for a pseudometric on the squares. -/
theorem dist_doublings_le (hself : ∀ n x, d n x n x = 0) (hκ : 0 ≤ κ)
    (hdouble : ∀ n, 0 < n → n ≤ L → ∀ x, d n x (2 * n) x ≤ κ / Real.sqrt n) {n : ℕ} (hn : 0 < n)
    (K : ℕ) (hK : 2 ^ K * n ≤ L) (x : Fin 2 → ZMod L) : d n x (2 ^ K * n) x ≤
      4 * κ * (1 / Real.sqrt n - 1 / Real.sqrt (2 ^ K * n : ℕ)) := by
  induction K with
  | zero =>
    rw [pow_zero, one_mul, hself, sub_self, mul_zero]
  | succ K ih =>
    set m := 2 ^ K * n with hm
    have hm2 : 2 ^ (K + 1) * n = 2 * m := by rw [hm, pow_succ]; ring
    have hm0 : 0 < m := by positivity
    rw [hm2] at hK ⊢
    have h1 := ih (by omega)
    have h2 := hdouble m hm0 (by omega) x
    have h3 := htri n x m x (2 * m) x
    have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 (Nat.cast_pos.2 hm0)
    have h4 : 1 / Real.sqrt (2 * m : ℕ) = 1 / Real.sqrt 2 * (1 / Real.sqrt m) := by
      push_cast
      rw [Real.sqrt_mul two_pos.le]
      field_simp
    have h5 : 1 / Real.sqrt 2 ≤ 3 / 4 := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 two_pos)]
      have h6 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
      linarith
    have h7 : 1 / Real.sqrt (2 * m : ℕ) ≤ 3 / 4 * (1 / Real.sqrt m) := by
      rw [h4]
      exact mul_le_mul_of_nonneg_right h5 (by positivity)
    have h8 : κ / Real.sqrt m = κ * (1 / Real.sqrt m) := by ring
    have h9 := mul_le_mul_of_nonneg_left h7 hκ
    rw [h8] at h2
    linarith

/-- Two squares of the largest side. -/
theorem dist_top_le (h : ∀ n j : ℕ, 0 < n → n ≤ L → j ≤ n → ∀ x (i : Fin 2),
      d n x n (x + Pi.single i (j : ZMod L)) ≤ κ / Real.sqrt n) {N : ℕ} (hN0 : 0 < N)
    (hNL : N ≤ L) (hLN : L < 2 * N) (x y : Fin 2 → ZMod L) :
    d N x N y ≤ 4 * (κ / Real.sqrt N) := by
  have hone : ∀ (x : Fin 2 → ZMod L) (i : Fin 2) (r : ZMod L),
      d N x N (x + Pi.single i r) ≤ 2 * (κ / Real.sqrt N) := fun x i r ↦ by
    have hr := ZMod.val_lt r
    have h1 := h N (min r.val N) hN0 hNL (min_le_right _ _) x i
    have h2 := h N (r.val - min r.val N) hN0 hNL (by omega)
      (x + Pi.single i ((min r.val N : ℕ) : ZMod L)) i
    have h3 : x + Pi.single i ((min r.val N : ℕ) : ZMod L) +
        Pi.single i ((r.val - min r.val N : ℕ) : ZMod L) = x + Pi.single i r := by
      rw [add_assoc, ← Pi.single_add, ← Nat.cast_add, Nat.add_sub_cancel' (min_le_left _ _),
        ZMod.natCast_zmod_val]
    rw [h3] at h2
    have h4 := (htri N x N (x + Pi.single i ((min r.val N : ℕ) : ZMod L)) N
      (x + Pi.single i r)).trans (add_le_add h1 h2)
    linarith
  have h1 := hone x 0 (y 0 - x 0)
  have h2 := hone (x + Pi.single 0 (y 0 - x 0)) 1 (y 1 - x 1)
  have h3 : x + Pi.single 0 (y 0 - x 0) + Pi.single 1 (y 1 - x 1) = y := by
    funext μ
    fin_cases μ <;> simp
  rw [h3] at h2
  have h4 := (htri N x N (x + Pi.single 0 (y 0 - x 0)) N y).trans (add_le_add h1 h2)
  linarith

/-- Two squares of a small side. -/
theorem dist_le (hself : ∀ n x, d n x n x = 0) (hsymm : ∀ n x n' x', d n x n' x' = d n' x' n x)
    (hκ : 0 ≤ κ) (hdouble : ∀ n, 0 < n → n ≤ L → ∀ x, d n x (2 * n) x ≤ κ / Real.sqrt n)
    (h : ∀ n j : ℕ, 0 < n → n ≤ L → j ≤ n → ∀ x (i : Fin 2),
      d n x n (x + Pi.single i (j : ZMod L)) ≤ κ / Real.sqrt n) {n : ℕ} (hn : 0 < n)
    (hnL : n ≤ L) (x y : Fin 2 → ZMod L) : d n x n y ≤ 12 * κ / Real.sqrt n := by
  obtain ⟨K, hK1, hK2⟩ : ∃ K : ℕ, 2 ^ K * n ≤ L ∧ L < 2 * (2 ^ K * n) := by
    refine ⟨Nat.log 2 (L / n), ?_, ?_⟩
    · have h1 := Nat.pow_log_le_self 2 (Nat.div_pos hnL hn).ne'
      exact (Nat.mul_le_mul_right n h1).trans (Nat.div_mul_le_self L n)
    · have h1 := Nat.lt_pow_succ_log_self one_lt_two (L / n)
      have h2 := (Nat.div_lt_iff_lt_mul hn).1 h1
      rw [Nat.succ_eq_add_one, pow_succ] at h2
      linarith
  have hall := dist_doublings_le htri hself hκ hdouble hn K hK1
  set N := 2 ^ K * n with hN
  have hnN : n ≤ N := Nat.le_mul_of_pos_left n (by positivity)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hsN : κ / Real.sqrt N ≤ κ / Real.sqrt n :=
    div_le_div_of_nonneg_left hκ hsn (Real.sqrt_le_sqrt (Nat.cast_le.2 hnN))
  have htop := dist_top_le htri h (hn.trans_le hnN) hK1 hK2 x y
  have hx : ∀ x, d n x N x ≤ 4 * (κ / Real.sqrt n) := fun x ↦ by
    refine (hall x).trans ?_
    have h2 := mul_nonneg hκ (by positivity : 0 ≤ 1 / Real.sqrt N)
    have h3 : 4 * κ * (1 / Real.sqrt n - 1 / Real.sqrt N) =
        4 * (κ / Real.sqrt n) - 4 * (κ * (1 / Real.sqrt N)) := by ring
    rw [h3]
    linarith
  have h1 := htri n x N x n y
  have h2 := htri N x N y n y
  have h3 := hx x
  have h4 := hx y
  rw [hsymm n y N y] at h4
  have h5 : 12 * κ / Real.sqrt n = 12 * (κ / Real.sqrt n) := by ring
  rw [h5]
  linarith

end Doubling

/-- **Doubling**, for a seminorm on the functions of the configurations. -/
theorem seminorm_sub_le {Y : Type*} {ν : Seminorm ℝ (Y → ℝ)} {s : Y → (Fin 2 → ZMod L) → ℝ}
    {κ : ℝ} (hκ : 0 ≤ κ) (h : ∀ n j : ℕ, 0 < n → n ≤ L → j ≤ n → ∀ x (i : Fin 2),
      ν (fun U ↦ average n x (s U) - average n (x + Pi.single i (j : ZMod L)) (s U)) ≤
        κ / Real.sqrt n) {n : ℕ} (hn : 0 < n) (hnL : n ≤ L) (x y : Fin 2 → ZMod L) :
    ν (fun U ↦ average n x (s U) - average n y (s U)) ≤ 12 * κ / Real.sqrt n := by
  set F : ℕ → (Fin 2 → ZMod L) → Y → ℝ := fun n x U ↦ average n x (s U) with hF
  have h' : ∀ n j : ℕ, 0 < n → n ≤ L → j ≤ n → ∀ x (i : Fin 2),
      ν (F n x - F n (x + Pi.single i (j : ZMod L))) ≤ κ / Real.sqrt n := h
  have htri : ∀ n x n' x' n'' x'', ν (F n x - F n'' x'') ≤
      ν (F n x - F n' x') + ν (F n' x' - F n'' x'') := fun n x n' x' n'' x'' ↦ by
    rw [← sub_add_sub_cancel (F n x) (F n' x') (F n'' x'')]
    exact map_add_le_add ν _ _
  refine dist_le (d := fun n x n' x' ↦ ν (F n x - F n' x')) htri
    (fun n x ↦ by rw [sub_self, map_zero]) (fun n x n' x' ↦ map_sub_rev ν _ _) hκ
      (fun n hn hnL x ↦ ?_) h' hn hnL x y
  have h1 := h' n n hn hnL le_rfl x 0
  have h2 := h' n n hn hnL le_rfl x 1
  have h3 := h' n n hn hnL le_rfl (x + Pi.single 0 (n : ZMod L)) 1
  have h4 := htri n x n (x + Pi.single 0 (n : ZMod L)) n
    (x + Pi.single 0 (n : ZMod L) + Pi.single 1 (n : ZMod L))
  have h5 : F n x - F (2 * n) x = (1 / 4 : ℝ) • ((F n x - F n (x + Pi.single 0 (n : ZMod L))) +
      (F n x - F n (x + Pi.single 1 (n : ZMod L))) +
        (F n x - F n (x + Pi.single 0 (n : ZMod L) + Pi.single 1 (n : ZMod L)))) := by
    funext U
    simp only [hF, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [average_two_mul hn]
    ring
  rw [h5, map_smul_eq_mul, Real.norm_of_nonneg (by norm_num)]
  have h6 := map_add_le_add ν ((F n x - F n (x + Pi.single 0 (n : ZMod L))) +
    (F n x - F n (x + Pi.single 1 (n : ZMod L))))
      (F n x - F n (x + Pi.single 0 (n : ZMod L) + Pi.single 1 (n : ZMod L)))
  have h7 := map_add_le_add ν (F n x - F n (x + Pi.single 0 (n : ZMod L)))
    (F n x - F n (x + Pi.single 1 (n : ZMod L)))
  linarith

end LGT.Block

end
