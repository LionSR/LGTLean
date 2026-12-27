/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PathSums
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.ZMod.Basic

/-!
# Correlations of one observable at two times

* `LGT.TwoTimes.trace_le`: for a positive semidefinite matrix `S` and a symmetric real matrix `Q`
  **the function `m ↦ Tr (Q S ^ m Q S ^ (R - m))` is decreasing for `m ≤ R / 2`**.
* `LGT.TwoTimes.sum_circle_eq_trace`: a sum over the closed paths of `R` steps, with a function of
  the configuration at the time `0` and one at the time `m`, is a trace.

The first statement gives a bound at all times from one at a single time. The file mentions no gauge
theory; it belongs in QICLean.
-/

open Finset Function Matrix

noncomputable section

namespace LGT.TwoTimes

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem pow_symm_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {m m' R : ℕ} (h : m ≤ m')
    (h' : m + m' ≤ R) : x ^ m' * y ^ (R - m') + y ^ m' * x ^ (R - m') ≤
      x ^ m * y ^ (R - m) + y ^ m * x ^ (R - m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h'
  have e1 : m + (m + d) + e - (m + d) = m + e := by omega
  have e2 : m + (m + d) + e - m = m + d + e := by omega
  rw [e1, e2]
  have key : 0 ≤ (x ^ d - y ^ d) * (x ^ e - y ^ e) := by
    rcases le_total x y with hxy | hxy
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ hx hxy _))
        (sub_nonpos.2 (pow_le_pow_left₀ hx hxy _))
    · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hy hxy _))
        (sub_nonneg.2 (pow_le_pow_left₀ hy hxy _))
  have h1 : 0 ≤ x ^ m * y ^ m * ((x ^ d - y ^ d) * (x ^ e - y ^ e)) := by positivity
  simp only [pow_add]
  nlinarith [h1]

/-- **The correlation of one observable at two times decreases** up to half of the period. -/
theorem trace_le {S Q : Matrix n n ℝ} (hS : S.PosSemidef) (hQ : Q.IsHermitian) {m m' R : ℕ}
    (h : m ≤ m') (h' : m + m' ≤ R) :
    (Q * S ^ m' * Q * S ^ (R - m')).trace ≤ (Q * S ^ m * Q * S ^ (R - m)).trace := by
  set U : Matrix n n ℝ := (hS.1.eigenvectorUnitary : Matrix n n ℝ) with hU
  set d := hS.1.eigenvalues with hd
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hSd : S = U * diagonal d * star U := by
    have := hS.1.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply] using this
  have hpow : ∀ k, S ^ k = U * diagonal (fun i ↦ d i ^ k) * star U := fun k ↦ by
    induction k with
    | zero =>
      have : U * star U = 1 := Unitary.coe_mul_star_self _
      simp [this]
    | succ k ih =>
      rw [pow_succ, ih, hSd]
      calc _ = U * diagonal (fun i ↦ d i ^ k) * (star U * U) * diagonal d * star U := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hUU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
            simp only [pow_succ]
  set P := star U * Q * U with hP
  have hPs : ∀ i j, P j i = P i j := fun i j ↦ by
    have h1 : Pᴴ = P := by
      rw [hP, conjTranspose_mul, conjTranspose_mul, hQ.eq, star_eq_conjTranspose,
        conjTranspose_conjTranspose, Matrix.mul_assoc]
    have h2 := congrFun (congrFun h1 i) j
    rwa [conjTranspose_apply, star_trivial] at h2
  have key : ∀ k l, (Q * S ^ k * Q * S ^ l).trace =
      ∑ i, ∑ j, P i j ^ 2 * (d j ^ k * d i ^ l) := fun k l ↦ by
    have h1 : (Q * S ^ k * Q * S ^ l).trace =
        (P * diagonal (fun i ↦ d i ^ k) * (P * diagonal fun i ↦ d i ^ l)).trace := by
      rw [hpow, hpow]
      calc _ = ((Q * U * diagonal (fun i ↦ d i ^ k) * (star U * Q * U) *
            diagonal fun i ↦ d i ^ l) * star U).trace := by simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [trace_mul_comm]
            simp only [hP, Matrix.mul_assoc]
    rw [h1, trace]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_diagonal, mul_diagonal, hPs i j]
    ring
  have hsym : ∀ k l, ∑ i, ∑ j, P i j ^ 2 * (d j ^ k * d i ^ l) =
      ∑ i, ∑ j, P i j ^ 2 * (d i ^ k * d j ^ l) := fun k l ↦ by
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hPs i j]
  have h2 : ∀ k l, 2 * (Q * S ^ k * Q * S ^ l).trace =
      ∑ i, ∑ j, P i j ^ 2 * (d i ^ k * d j ^ l + d j ^ k * d i ^ l) := fun k l ↦ by
    rw [two_mul, key]
    nth_rewrite 1 [hsym]
    simp only [← sum_add_distrib, ← mul_add]
  have h3 := h2 m' (R - m')
  have h4 := h2 m (R - m)
  have h5 : ∑ i, ∑ j, P i j ^ 2 * (d i ^ m' * d j ^ (R - m') + d j ^ m' * d i ^ (R - m')) ≤
      ∑ i, ∑ j, P i j ^ 2 * (d i ^ m * d j ^ (R - m) + d j ^ m * d i ^ (R - m)) :=
    sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (pow_symm_le (hS.eigenvalues_nonneg i) (hS.eigenvalues_nonneg j) h h') (sq_nonneg _)
  linarith

/-! ### Closed paths -/

/-- The product of the matrices `N 0, …, N (k - 1)`. -/
def orderedProd (N : ℕ → Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => 1
  | k + 1 => orderedProd N k * N k

theorem sum_paths_from (N : ℕ → Matrix n n ℝ) (k : ℕ) (a : n) (f : n → ℝ) :
    ∑ g : Fin (k + 1) → n, (if g 0 = a then 1 else 0) *
      (∏ t ∈ range k, N t (stopped g t) (stopped g (t + 1))) * f (g (Fin.last k)) =
        ∑ b, orderedProd N k a b * f b := by
  induction k generalizing f with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) n).symm.sum_comp]
    simp [orderedProd, Matrix.one_apply, eq_comm]
  | succ k ih =>
    rw [← (Fin.snocEquiv fun _ : Fin (k + 1 + 1) ↦ n).sum_comp, Fintype.sum_prod_type_right]
    have h1 : ∀ (g : Fin (k + 1) → n) (y : n),
        (if (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) ↦ n) (y, g)) 0 = a then (1 : ℝ) else 0) *
          (∏ t ∈ range (k + 1), N t (stopped (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) ↦ n) (y, g)) t)
            (stopped (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) ↦ n) (y, g)) (t + 1))) *
              f ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) ↦ n) (y, g)) (Fin.last (k + 1))) =
        (if g 0 = a then 1 else 0) * (∏ t ∈ range k, N t (stopped g t) (stopped g (t + 1))) *
          (N k (g (Fin.last k)) y * f y) := fun g y ↦ by
      change (if (Fin.snoc (α := fun _ ↦ n) g y : Fin (k + 1 + 1) → n) 0 = a then (1 : ℝ) else 0) *
        (∏ t ∈ range (k + 1), N t (stopped (Fin.snoc (α := fun _ ↦ n) g y) t)
          (stopped (Fin.snoc (α := fun _ ↦ n) g y) (t + 1))) *
            f ((Fin.snoc (α := fun _ ↦ n) g y : Fin (k + 1 + 1) → n) (Fin.last (k + 1))) = _
      have e0 : (Fin.snoc (α := fun _ ↦ n) g y : Fin (k + 1 + 1) → n) 0 = g 0 :=
        Fin.snoc_castSucc (α := fun _ ↦ n) y g 0
      have e1 : stopped g k = g (Fin.last k) := stopped_of_le _ le_rfl
      rw [prod_range_succ, stopped_snoc_of_le g y le_rfl, stopped_snoc_last, Fin.snoc_last, e0, e1,
        prod_congr rfl fun t ht ↦ by
          rw [stopped_snoc_of_le g y (mem_range.1 ht).le, stopped_snoc_of_le g y (mem_range.1 ht)]]
      ring
    simp only [h1, ← mul_sum]
    rw [ih fun b ↦ ∑ y, N k b y * f y]
    simp only [orderedProd, Matrix.mul_apply, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun y _ ↦ sum_congr rfl fun b _ ↦ by ring

/-- **A sum over closed paths is a trace**, for matrices that depend on the time. -/
theorem sum_circle (N : ℕ → Matrix n n ℝ) (R : ℕ) [NeZero R] :
    ∑ g : ZMod R → n, ∏ t ∈ range R, N t (g (t : ZMod R)) (g ((t : ZMod R) + 1)) =
      (orderedProd N R).trace := by
  obtain ⟨k, rfl⟩ : ∃ k, R = k + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne R)
  have h1 : ∀ (g : ZMod (k + 1) → n) (h : Fin (k + 1) → n),
      (∀ t (ht : t < k + 1), g (t : ZMod (k + 1)) = h ⟨t, ht⟩) →
      ∏ t ∈ range (k + 1), N t (g (t : ZMod (k + 1))) (g ((t : ZMod (k + 1)) + 1)) =
        (∏ t ∈ range k, N t (stopped h t) (stopped h (t + 1))) * N k (h (Fin.last k)) (h 0) :=
    fun g h hgh ↦ by
      have h2 : ∀ t ≤ k, g (t : ZMod (k + 1)) = stopped h t := fun t ht ↦ by
        rw [stopped_of_le _ ht]
        exact hgh t _
      rw [prod_range_succ]
      congr 1
      · refine prod_congr rfl fun t ht ↦ ?_
        have h3 := mem_range.1 ht
        rw [h2 t h3.le, ← h2 (t + 1) h3, Nat.cast_succ]
      · have h3 : ((k : ZMod (k + 1)) + 1) = ((0 : ℕ) : ZMod (k + 1)) := by
          have := ZMod.natCast_self (k + 1)
          push_cast at this
          rw [this, Nat.cast_zero]
        rw [h3, hgh k k.lt_succ_self, hgh 0 k.succ_pos]
        rfl
  have h2 : ∑ g : ZMod (k + 1) → n,
      ∏ t ∈ range (k + 1), N t (g (t : ZMod (k + 1))) (g ((t : ZMod (k + 1)) + 1)) =
        ∑ h : Fin (k + 1) → n, (∏ t ∈ range k, N t (stopped h t) (stopped h (t + 1))) *
          N k (h (Fin.last k)) (h 0) :=
    Fintype.sum_equiv (Equiv.refl (Fin (k + 1) → n)) _ _ fun g ↦ h1 g g fun t ht ↦
      congrArg g (Fin.ext (Nat.mod_eq_of_lt ht))
  rw [h2, trace]
  simp only [Matrix.diag_apply, orderedProd, Matrix.mul_apply,
    ← sum_paths_from N k _ fun b ↦ N k b _]
  rw [sum_comm]
  refine sum_congr rfl fun g _ ↦ ?_
  rw [sum_eq_single (g 0) (fun a _ ha ↦ by simp [ha.symm]) (by simp)]
  simp

/-- **Closed paths with two functions**, at the times `0` and `m`. -/
theorem sum_circle_eq_trace (M : Matrix n n ℝ) (f f' : n → ℝ) {R m : ℕ} [NeZero R] (hm0 : 0 < m)
    (hm : m < R) :
    ∑ g : ZMod R → n, f (g 0) * f' (g (m : ZMod R)) * ∏ t, M (g t) (g (t + 1)) =
      (diagonal f * M ^ m * diagonal f' * M ^ (R - m)).trace := by
  set N : ℕ → Matrix n n ℝ := fun t ↦
    if t = 0 then diagonal f * M else if t = m then diagonal f' * M else M with hN
  have h1 : ∀ k, 0 < k → k ≤ m → orderedProd N k = diagonal f * M ^ k := fun k hk0 hk ↦ by
    induction k, hk0 using Nat.le_induction with
    | base => simp [orderedProd, hN]
    | succ k hk1 ih =>
      have e1 : N k = M := by simp [hN, (Nat.pos_iff_ne_zero.1 hk1), (Nat.lt_of_succ_le hk).ne]
      rw [orderedProd, ih (Nat.le_of_succ_le hk), e1, pow_succ, Matrix.mul_assoc]
  have h2 : ∀ k, orderedProd N (m + 1 + k) = diagonal f * M ^ m * diagonal f' * M ^ (k + 1) :=
    fun k ↦ by
      induction k with
      | zero =>
        have e1 : N m = diagonal f' * M := by simp [hN, hm0.ne']
        rw [add_zero, orderedProd, h1 m hm0 le_rfl, e1, zero_add, pow_one, Matrix.mul_assoc _ _ M]
      | succ k ih =>
        have e1 : N (m + 1 + k) = M := by
          have h3 : m + 1 + k ≠ 0 := by omega
          have h4 : m + 1 + k ≠ m := by omega
          simp only [hN, h3, h4, ite_false]
        rw [← add_assoc, orderedProd, ih, e1, pow_succ _ (k + 1), Matrix.mul_assoc _ _ M]
  have h3 : orderedProd N R = diagonal f * M ^ m * diagonal f' * M ^ (R - m) := by
    have := h2 (R - m - 1)
    rwa [show m + 1 + (R - m - 1) = R by omega, show R - m - 1 + 1 = R - m by omega] at this
  rw [← h3, ← sum_circle]
  refine sum_congr rfl fun g _ ↦ ?_
  have h4 : ∏ t, M (g t) (g (t + 1)) =
      ∏ t ∈ range R, M (g (t : ZMod R)) (g ((t : ZMod R) + 1)) :=
    (prod_bij' (fun t _ ↦ ((t : ℕ) : ZMod R)) (fun t _ ↦ t.val) (fun _ _ ↦ mem_univ _)
      (fun _ _ ↦ mem_range.2 (ZMod.val_lt _)) (fun _ ht ↦ ZMod.val_cast_of_lt (mem_range.1 ht))
        (fun _ _ ↦ ZMod.natCast_zmod_val _) fun _ _ ↦ rfl).symm
  have h5 : ∀ t ∈ range R, N t (g (t : ZMod R)) (g ((t : ZMod R) + 1)) =
      (if t = 0 then f (g 0) else 1) * (if t = m then f' (g (m : ZMod R)) else 1) *
        M (g (t : ZMod R)) (g ((t : ZMod R) + 1)) := fun t _ ↦ by
    by_cases h6 : t = 0
    · subst h6
      simp [hN, hm0.ne, diagonal_mul]
    by_cases h7 : t = m
    · subst h7
      simp [hN, h6, diagonal_mul]
    · simp [hN, h6, h7]
  rw [prod_congr rfl h5, prod_mul_distrib, prod_mul_distrib, ← h4,
    prod_ite_eq' (range R) 0 fun _ ↦ f (g 0), prod_ite_eq' (range R) m fun _ ↦ f' (g (m : ZMod R)),
    ite_eq_left (mem_range.2 (NeZero.pos R)), ite_eq_left (mem_range.2 hm)]

end LGT.TwoTimes

end
