/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LoopPolynomial

/-!
# Squared norms of matching tensors

For each first channel multiply by `N²-1`, and for each traceless one by
`1`. This clears a common denominator before taking the sum of squares.
We compute that sum as an integer polynomial, with the same elementary
coefficient test as for a single contraction. This moves to QICLean together
with the matching tensor interface of `LoopPolynomial`.
-/

namespace LGT.LoopPolynomial

open Finset
open scoped ComplexOrder

private def plus (p q : List ℤ) := diff p (q.map ((-1 : ℤ) * ·))

private def multiply : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => plus (q.map (a * ·)) (0 :: multiply p q)

private def timesD (p : List ℤ) := diff (timesN (timesN p)) p

private theorem eval_plus (N : ℕ) (p q : List ℤ) :
    eval N (plus p q) = eval N p + eval N q := by
  rw [plus, eval_diff, eval_scale]
  simp

private theorem eval_multiply (N : ℕ) (p q : List ℤ) :
    eval N (multiply p q) = eval N p * eval N q := by
  induction p with
  | nil => simp [multiply, eval]
  | cons a p ih =>
    rw [multiply, eval_plus, eval_scale, eval, eval, ih]
    push_cast
    ring

private theorem eval_timesD (N : ℕ) (p : List ℤ) :
    eval N (timesD p) = ((N : ℂ) ^ 2 - 1) * eval N p := by
  rw [timesD, eval_diff, eval_timesN, eval_timesN]
  ring

variable {T : Type} [DecidableEq T] {N : ℕ}

private def squares : List (Choices T) → List (Channel T) → List ℤ
  | [], acc => let p := contract acc []; multiply p p
  | x :: l, acc =>
    let first := timesD (squares l (acc ++ [.fixed x.first]))
    match x.other with
    | none => first
    | some b => plus first (squares l (acc ++ [.traceless x.first b]))

/-- The channel weight in the squared norm with a common denominator cleared. -/
noncomputable def factor (N : ℕ) (x : Choices T) (s : Bool) : ℂ :=
  if s then if x.other.isSome then 1 else 0 else (N : ℂ) ^ 2 - 1

private theorem eval_squares (N : ℕ) {n : ℕ} (f : Fin n → Choices T)
    (acc : List (Channel T)) :
    eval N (squares (List.ofFn f) acc) =
      ∑ s : Fin n → Bool, (∏ i, factor N (f i) (s i)) *
        eval N (contract (acc ++ List.ofFn (fun i ↦ (f i).choose (s i))) []) ^ 2 := by
  induction n generalizing acc with
  | zero => simp [squares, eval_multiply, sq]
  | succ n ih =>
    rw [List.ofFn_succ, squares, ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) ↦ Bool),
      Fintype.sum_prod_type, Fintype.sum_bool]
    conv_rhs => rw [add_comm]
    cases h : (f 0).other <;>
      simp only [Fin.prod_univ_succ, List.ofFn_succ, Fin.consEquiv_apply, Fin.cons_zero,
        Fin.cons_succ, eval_plus, eval_timesD, ih, mul_sum, factor, Choices.choose, h] <;>
      simp only [ite_true, ite_false, Bool.false_eq_true, Option.isSome_none,
        Option.isSome_some, zero_mul, one_mul, sum_const_zero, add_zero, List.append_assoc,
        List.singleton_append, mul_assoc]

private def powerD : ℕ → List ℤ → List ℤ
  | 0, p => p
  | k + 1, p => timesD (powerD k p)

private theorem eval_powerD (N k : ℕ) (p : List ℤ) :
    eval N (powerD k p) = ((N : ℂ) ^ 2 - 1) ^ k * eval N p := by
  induction k with
  | zero => simp [powerD]
  | succ k ih => rw [powerD, eval_timesD, ih, pow_succ' _ k, mul_assoc]

/-- Certificate for an upper bound of the form `(N²-1)^n 2^k N^m`. -/
def checkSquares (l : List (Choices T)) (k m : ℕ) : Bool :=
  positiveCoeffs (diff (powerD l.length ((monomial m).map (((2 : ℤ) ^ k) * ·))) (squares l []))

/-- Check the squared norm of the tensor after summing the colors. -/
theorem sum_squares_le [Fintype T] (hN : 2 ≤ N) {n k m : ℕ} (f : Fin n → Choices T)
    (hlen : 2 * n = Fintype.card T) (hc : checkSquares (List.ofFn f) k m) :
    ∑ s : Fin n → Bool, (∏ i, factor N (f i) (s i)) *
      (∑ c : T → Fin N, ∏ i, value c ((f i).choose (s i))) ^ 2 ≤
      ((N : ℂ) ^ 2 - 1) ^ n * (2 ^ k * (N : ℂ) ^ m) := by
  unfold checkSquares at hc
  have h := eval_nonneg hN hc
  rw [eval_diff, eval_powerD, List.length_ofFn, eval_scale, eval_monomial, eval_squares] at h
  push_cast at h
  have he (s : Fin n → Bool) :
      eval N (contract ([] ++ List.ofFn (fun i ↦ (f i).choose (s i))) []) =
        ∑ c : T → Fin N, ∏ i, value c ((f i).choose (s i)) := by
    rw [eval_contract hN _ _ (by simpa using hlen)]
    simp only [List.nil_append, List.map_ofFn, List.prod_ofFn, constraints, List.map_nil,
      List.prod_nil, mul_one, Function.comp_def]
  simp_rw [he] at h
  exact sub_nonneg.mp h

end LGT.LoopPolynomial
