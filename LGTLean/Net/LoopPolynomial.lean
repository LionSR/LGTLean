/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Loop contraction by color identification

An edge equates two colors. Summing the product of edge deltas gives one factor
of `N` per component including isolated vertices. We implement this by eliminating
one color at a time. With as many edges as vertices the exponent is just the
number of redundant equalities.

A local tensor can be a pair of deltas `A`, or the traceless combination `N B − A`.
`contract` computes their contraction as an integer polynomial in `N - 2`, using only
the lists of pairs. Nonnegative coefficients therefore certify a sign for *every*
integer `N ≥ 2`. No evaluation at a sample of dimensions is needed.
The color counting and tensor interface move to QICLean once the choices of
matchings are independent of the cubical application.
-/

namespace LGT.LoopPolynomial

open Finset

section Equalities

variable {T : Type} [DecidableEq T] {N : ℕ}

/-- One equality between color indices. -/
abbrev Edge (T : Type) := T × T

/-- A single Kronecker delta. -/
noncomputable def delta (c : T → Fin N) (e : Edge T) : ℂ := if c e.1 = c e.2 then 1 else 0

/-- The simultaneous equalities. -/
noncomputable def constraints (c : T → Fin N) (es : List (Edge T)) : ℂ := (es.map (delta c)).prod

private def redirect (i j : T) (k : T) := if k = i then j else k

private def identify (i j : T) (es : List (Edge T)) : List (Edge T) :=
  es.map (Prod.map (redirect i j) (redirect i j))

/-- Redundant equalities after eliminating the dependent colors. -/
def nullity : List (Edge T) → ℕ
  | [] => 0
  | (i, j) :: es => if i = j then nullity es + 1 else nullity (identify i j es)
termination_by es => es.length
decreasing_by all_goals simp [identify]

variable [Fintype T]

private theorem sum_identify (i j : T) (h : i ≠ j) (es : List (Edge T)) :
    (N : ℂ) * ∑ c : T → Fin N, constraints c ((i, j) :: es) =
      ∑ c : T → Fin N, constraints c (identify i j es) := by
  let E := (Equiv.piSplitAt i (fun _ ↦ Fin N)).symm
  rw [← E.sum_comp, ← E.sum_comp (fun c ↦ constraints c (identify i j es)),
    Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  let z := y ⟨j, h.symm⟩
  have hE (u : Fin N) : E (u, y) ∘ redirect i j = E (z, y) := by
    funext k
    by_cases hk : k = i
    · subst k; simp [E, redirect, Equiv.piSplitAt_symm_apply, h.symm, z]
    · simp [E, redirect, Equiv.piSplitAt_symm_apply, hk]
  have h₁ (u : Fin N) : constraints (E (u, y)) ((i, j) :: es) =
      if u = z then constraints (E (u, y)) es else 0 := by
    simp [constraints, delta, E, Equiv.piSplitAt_symm_apply, h.symm, z]
  have h₂ (u : Fin N) : constraints (E (u, y)) (identify i j es) =
      constraints (E (z, y)) es := by
    simp only [constraints, identify, List.map_map]
    exact congrArg List.prod (congrArg (fun f ↦ es.map (delta f)) (hE u))
  simp [h₁, h₂]

/-- Multiplying by `N` per edge avoids any subtraction of natural exponents. -/
theorem sum_constraints (N : ℕ) (es : List (Edge T)) :
    (N : ℂ) ^ es.length * ∑ c : T → Fin N, constraints c es =
      (N : ℂ) ^ (Fintype.card T + nullity es) := by
  induction es using nullity.induct with
  | case1 => simp [constraints, nullity]
  | case2 i es ih =>
    simp only [constraints, List.map_cons, List.prod_cons, delta, ite_true, one_mul] at ih ⊢
    rw [nullity, ite_eq_left rfl, List.length_cons, pow_succ, mul_right_comm, ih,
      ← Nat.add_assoc, pow_succ]
  | case3 i j es h ih =>
    rw [nullity, ite_eq_right h, List.length_cons, pow_succ, mul_assoc, sum_identify i j h]
    simpa only [identify, List.length_map] using ih

end Equalities
open scoped ComplexOrder

/-! Polynomials stored in increasing powers of `N - 2`. -/

/-- Multiplication by a scalar and subtraction are the only coefficient operations needed. -/
def diff : List ℤ → List ℤ → List ℤ
  | [], q => q.map (-·)
  | p, [] => p
  | x :: p, y :: q => (x - y) :: diff p q

def timesN (p : List ℤ) := diff (0 :: p) (p.map fun z ↦ -2 * z)

def monomial : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => timesN (monomial k)

/-- Evaluate a coefficient list at the specified color dimension. -/
noncomputable def eval (N : ℕ) : List ℤ → ℂ
  | [] => 0
  | x :: p => x + ((N : ℂ) - 2) * eval N p

theorem eval_scale (N : ℕ) (k : ℤ) (p : List ℤ) :
    eval N (p.map fun z ↦ k * z) = k * eval N p := by
  induction p with
  | nil => simp [eval]
  | cons x p ih => simp only [List.map_cons, eval, ih, Int.cast_mul]; ring

theorem eval_diff (N : ℕ) (p q : List ℤ) :
    eval N (diff p q) = eval N p - eval N q := by
  induction p generalizing q with
  | nil =>
    rw [diff, eval, zero_sub]
    simpa using eval_scale N (-1) q
  | cons x p ih =>
    cases q with
    | nil => simp [diff, eval]
    | cons y q => simp only [diff, eval, ih, Int.cast_sub]; ring

theorem eval_timesN (N : ℕ) (p : List ℤ) :
    eval N (timesN p) = N * eval N p := by
  rw [timesN, eval_diff, eval, eval_scale]
  push_cast
  ring

theorem eval_monomial (N k : ℕ) : eval N (monomial k) = (N : ℂ) ^ k := by
  induction k with
  | zero => simp [monomial, eval]
  | succ k ih => rw [monomial, eval_timesN, ih, pow_succ']

/-- Coefficient test for all dimensions at least two. -/
def positiveCoeffs (p : List ℤ) := p.all (fun z ↦ decide (0 ≤ z))

theorem eval_nonneg {N : ℕ} (hN : 2 ≤ N) {p : List ℤ} (hp : positiveCoeffs p) :
    0 ≤ eval N p := by
  induction p with
  | nil => exact le_rfl
  | cons x p ih =>
    simp only [positiveCoeffs, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [eval]
    exact add_nonneg (by exact_mod_cast hp.1)
      (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hN)) (ih hp.2))

/-- A matching written as two equality constraints. Unused positions can be padded
with self-equalities. -/
abbrev Matching (T : Type) := Edge T × Edge T

/-- One of the two tensors at a four-valent node. -/
inductive Channel (T : Type)
  | fixed (a : Matching T)
  | traceless (a b : Matching T)

variable {T : Type} {N : ℕ}

noncomputable def matchingValue (c : T → Fin N) (a : Matching T) : ℂ :=
  delta c a.1 * delta c a.2

/-- The matching, or its orthogonal complement in the two-dimensional invariant space. -/
noncomputable def value (c : T → Fin N) : Channel T → ℂ
  | .fixed a => matchingValue c a
  | .traceless a b => N * matchingValue c b - matchingValue c a

variable [DecidableEq T]

/-- Enumerate local smoothings and count the color loops of each resulting diagram. -/
def contract : List (Channel T) → List (Edge T) → List ℤ
  | [], es => monomial (nullity es)
  | .fixed a :: l, es => contract l (a.1 :: a.2 :: es)
  | .traceless a b :: l, es =>
    diff (timesN (contract l (b.1 :: b.2 :: es))) (contract l (a.1 :: a.2 :: es))

variable [Fintype T]

/-- Correctness of the integer contraction, including both signs of a traceless tensor. -/
theorem eval_contract (hN : 2 ≤ N) (l : List (Channel T)) (es : List (Edge T))
    (hlen : 2 * l.length + es.length = Fintype.card T) :
    eval N (contract l es) =
      ∑ c : T → Fin N, (l.map (value c)).prod * constraints c es := by
  induction l generalizing es with
  | nil =>
    have h : es.length = Fintype.card T := by simpa using hlen
    simp only [contract, eval_monomial, List.map_nil, List.prod_nil, one_mul]
    have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    refine mul_left_cancel₀ (pow_ne_zero es.length hn) ?_
    rw [sum_constraints, h, pow_add]
  | cons a l ih =>
    have h (p : Matching T) : eval N (contract l (p.1 :: p.2 :: es)) =
        ∑ c : T → Fin N, matchingValue c p * (l.map (value c)).prod * constraints c es := by
      rw [ih _ (by simp only [List.length_cons] at hlen ⊢; omega)]
      refine sum_congr rfl fun c _ ↦ ?_
      simp only [matchingValue, constraints, List.map_cons, List.prod_cons]
      ring
    cases a with
    | fixed p => simpa only [contract, List.map_cons, List.prod_cons, value] using h p
    | traceless a b =>
      simp only [contract, eval_diff, eval_timesN, h, mul_sum, ← sum_sub_distrib,
        List.map_cons, List.prod_cons, value]
      exact sum_congr rfl fun c _ ↦ by ring

/-- The preferred smoothing and, only at a four-strand link, the other smoothing. -/
structure Choices (T : Type) where
  first : Matching T
  other : Option (Matching T) := none

/-- The unused second index at a two-strand link gives the first tensor again.
In the sum over all indices it carries coefficient zero. -/
def Choices.choose (x : Choices T) (s : Bool) : Channel T :=
  match x.other, s with
  | some b, true => .traceless x.first b
  | _, _ => .fixed x.first

/-- The smoothing without traceless channels. -/
def firstEdges (l : List (Choices T)) : List (Edge T) :=
  l.flatMap fun x ↦ [x.first.1, x.first.2]

theorem sum_first (hN : 2 ≤ N) (l : List (Choices T)) (hlen : 2 * l.length = Fintype.card T) :
    (∑ c : T → Fin N, (l.map fun x ↦ value c (x.choose false)).prod) =
      (N : ℂ) ^ nullity (firstEdges l) := by
  have hl (L : List (Choices T)) : (firstEdges L).length = 2 * L.length := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      simp only [firstEdges, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      omega
  have hv (c : T → Fin N) (L : List (Choices T)) :
      (L.map fun x ↦ value c (x.choose false)).prod = constraints c (firstEdges L) := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      have h : x.choose false = .fixed x.first := by unfold Choices.choose; cases x.other <;> rfl
      rw [List.map_cons, List.prod_cons, h, ih]
      simp [constraints, firstEdges, value, matchingValue, mul_assoc]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  refine mul_left_cancel₀ (pow_ne_zero (firstEdges l).length hn) ?_
  simp_rw [hv]
  rw [sum_constraints, hl l, hlen, pow_add]

/-- Branch only where the second smoothing exists. -/
def check : List (Choices T) → List (Channel T) → Bool
  | [], acc => positiveCoeffs (contract acc [])
  | x :: l, acc =>
      check l (acc ++ [.fixed x.first]) &&
      match x.other with
      | none => true
      | some b => check l (acc ++ [.traceless x.first b])

omit [Fintype T] in
theorem check_sound {ι : Type} (f : ι → Choices T) (s : ι → Bool) (l : List ι)
    (acc : List (Channel T)) (hc : check (l.map f) acc) :
    positiveCoeffs (contract (acc ++ l.map (fun i ↦ (f i).choose (s i))) []) := by
  induction l generalizing acc with
  | nil => simpa only [List.map_nil, List.append_nil, check] using hc
  | cons i l ih =>
    rw [List.map_cons, check, Bool.and_eq_true] at hc
    rw [List.map_cons, ← List.singleton_append, ← List.append_assoc]
    apply ih
    unfold Choices.choose
    cases h : (f i).other <;> cases s i <;> simp only [h] at hc ⊢
    · exact hc.1
    · exact hc.1
    · exact hc.1
    · exact hc.2

/-- A certificate for one vertex covers every choice of channels and every `N ≥ 2`. -/
theorem sum_nonneg_of_check (hN : 2 ≤ N) {ι : Type} (f : ι → Choices T) (s : ι → Bool)
    (l : List ι) (hlen : 2 * l.length = Fintype.card T) (hc : check (l.map f) []) :
    0 ≤ ∑ c : T → Fin N, (l.map (fun i ↦ value c ((f i).choose (s i)))).prod := by
  have h := eval_nonneg hN (check_sound f s l [] hc)
  rw [eval_contract hN _ _ (by simpa using hlen)] at h
  simpa only [List.nil_append, List.map_map, constraints, List.map_nil, List.prod_nil,
    mul_one, Function.comp_def] using h

end LGT.LoopPolynomial
