/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.Inputs

/-!
# Evaluating products of polynomials with nonnegative coefficients

Consider polynomial expressions formed by sums and products from inputs `e`, each of which is an
`Expr n` that may contain subtractions (`Circuit n`). If each input has nonnegative coefficients,
so has the whole polynomial. Its value at a point with large coordinates `q^(w i)`, which contains
all its coefficients as digits, can then be computed with natural numbers in two stages:

* each input, of small degree, is tested once for nonnegative coefficients with a small set of
  weights, evaluated at weights reduced modulo a period, and converted to its value at the large
  weights;
* the sums and products are evaluated on these large numbers.

The two sets of weights, the period and the number of repetitions form a `Plan n`, whose
consistency is tested by `Plan.good`. The theorem `Circuit.realizes` shows that for a consistent
plan and tested inputs there is a polynomial `T` with natural coefficients that has the values of
the expression at all real points, whose value at the large point is the computed number
`a.run p.encode`, and whose value at `(1, …, 1)` is `a.size`.

## Main definitions

* `ManyBody.PolynomialCertificate.Plan`, `ManyBody.PolynomialCertificate.Plan.encode`.
* `ManyBody.PolynomialCertificate.Circuit`, `ManyBody.PolynomialCertificate.Circuit.run`.

## Main results

* `ManyBody.PolynomialCertificate.Plan.sound`: one input.
* `ManyBody.PolynomialCertificate.Circuit.realizes`: sums and products of inputs.
-/

open Finset MvPolynomial

noncomputable section

namespace ManyBody.PolynomialCertificate

/-- The weights and sizes for a computation in two stages. -/
structure Plan (n : ℕ) where
  /-- The weights, the degree and the number of bits used to test the inputs. -/
  small : Grid n
  /-- The weights, the degree and the number of bits used for the final comparison. -/
  large : Grid n
  /-- The period by which the large weights are reduced in the evaluation of the inputs. -/
  period : ℕ
  /-- The number of doublings with which a block of digits of one period is repeated. -/
  levels : ℕ

variable {n : ℕ}

namespace Plan

/-- The test whether the parameters are consistent: both sets of weights separate monomials of the
respective degree, coefficients of inputs fit into the large groups of bits, the weighted degrees of
the monomials of the inputs are smaller than `2^levels * period`, and the weights separate these
monomials modulo the period. -/
def good (p : Plan n) : Bool :=
  p.small.good && p.large.good && decide (p.small.height ≤ p.large.height) &&
    decide (0 < p.period) &&
    decide (p.small.degree * p.large.top < 2 ^ p.levels * p.period) &&
    periodCheck p.large.w p.small.degree p.period

/-- The difference, in the natural numbers, of the values at `a` of the two polynomials whose
difference is `e`. -/
def read (a : Fin n → ℕ) (e : Expr n) : ℕ :=
  let v := e.parts a
  v.1 - v.2

/-- The value of the input `e` at the point with the large weights, computed from its value at the
reduced weights. -/
def encode (p : Plan n) (e : Expr n) : ℕ :=
  repack p.large.w p.small.degree p.period p.levels p.large.height
    (read (point (reduced p.large.w p.period) (2 ^ (p.large.height + 1))) e)

/-- The point `(2^((h+1) w i))_i` for the large weights `w` and the number `h` of bits for a
coefficient. -/
def atGrid (p : Plan n) := point p.large.w (2 ^ (p.large.height + 1))

variable {p : Plan n} {e : Expr n}

/-- A consistent plan has two consistent sets of weights. -/
theorem grids (h : p.good = true) : p.small.good = true ∧ p.large.good = true := by
  simp only [good, Bool.and_eq_true] at h
  exact h.1.1.1.1

/-- If the plan is consistent and the input `e` passes the test for nonnegative coefficients, `e`
is given by a polynomial `T` with natural coefficients, and `encode` and `read` compute the values
of `T` at the large point and at `(1, …, 1)`. -/
theorem sound (h : p.good = true) (he : p.small.input e = true) :
    ∃ T : MvPolynomial (Fin n) ℕ, T.totalDegree ≤ e.degree ∧
      eval (fun _ ↦ 1) T = read (fun _ ↦ 1) e ∧ eval p.atGrid T = p.encode e ∧
      ∀ z : Fin n → ℝ, eval₂ (Nat.castRingHom ℝ) z T = e.value z := by
  obtain ⟨T, hT, hb, hv⟩ := Grid.difference (grids h).1 he
  have hr (v : Fin n → ℕ) : eval v T = read v e := by
    rw [read, ← Expr.parts_eq]
    dsimp only
    rw [hv, map_add, Nat.add_sub_cancel]
  refine ⟨T, hT, hr _, ?_, ?_⟩
  · simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Grid.input, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨⟨_, hw⟩, hh⟩, hl⟩, hk⟩, hc⟩ := h
    rw [encode, ← hr, atGrid]
    exact (repack_eval hl hc (fun _ hx ↦
      (Nat.le_of_lt_succ (loc_bound (Grid.bound hw) _ hx)).trans_lt hk)
      (hT.trans he.1.1.1) (hb.trans_le (Nat.pow_le_pow_right (by decide) hh))).symm
  · intro z
    rw [Expr.value_eq, hv, eval₂_add, add_sub_cancel_right]

end Plan

/-- Expressions formed by sums and products from polynomial inputs and natural numbers. -/
inductive Circuit (n : ℕ) where
  /-- A polynomial input, which may contain subtractions. -/
  | of (e : Expr n)
  /-- A natural number. -/
  | lit (a : ℕ)
  /-- A sum. -/
  | add (x y : Circuit n)
  /-- A product. -/
  | mul (x y : Circuit n)

namespace Circuit

instance : Add (Circuit n) := ⟨.add⟩
instance : Mul (Circuit n) := ⟨.mul⟩

/-- The formal degree of the expression. -/
def degree : Circuit n → ℕ
  | .of e => e.degree
  | .lit _ => 0
  | .add a b => max a.degree b.degree
  | .mul a b => a.degree + b.degree

/-- The test whether all inputs have nonnegative coefficients, using the weights `g`. -/
def prepare (g : Grid n) : Circuit n → Bool
  | .of e => g.input e
  | .lit _ => true
  | .add a b | .mul a b => a.prepare g && b.prepare g

/-- The value of the expression in the natural numbers when the input `e` has the value `f e`. -/
def run (f : Expr n → ℕ) : Circuit n → ℕ
  | .of e => f e
  | .lit a => a
  | .add a b => a.run f + b.run f
  | .mul a b => a.run f * b.run f

/-- The value of the expression at a real point. -/
def value (z : Fin n → ℝ) : Circuit n → ℝ
  | .of e => e.value z
  | .lit a => a
  | .add a b => a.value z + b.value z
  | .mul a b => a.value z * b.value z

/-- The value at `(1, …, 1)`, computed from truncated differences for the inputs. For tested inputs
it bounds every coefficient. -/
def size (c : Circuit n) := c.run (Plan.read fun _ ↦ 1)

variable {p : Plan n} {a b : Circuit n}

/-- For a consistent plan and inputs that pass the test, the expression is given by a polynomial
`T` with natural coefficients, of total degree at most its formal degree; `a.size` and
`a.run p.encode` are the values of `T` at `(1, …, 1)` and at the large point. -/
theorem realizes (h : p.good = true) (hc : a.prepare p.small = true) :
    ∃ T : MvPolynomial (Fin n) ℕ, T.totalDegree ≤ a.degree ∧
      eval (fun _ ↦ 1) T = a.size ∧ eval p.atGrid T = a.run p.encode ∧
      ∀ z : Fin n → ℝ, eval₂ (Nat.castRingHom ℝ) z T = a.value z := by
  induction a with
  | of e => exact Plan.sound h hc
  | lit x =>
    exact ⟨C x, (totalDegree_C _).le, eval_C _, eval_C _, fun z ↦ by simp [value]⟩
  | add a b ha hb =>
    rw [prepare, Bool.and_eq_true] at hc
    obtain ⟨A, hd, he, hf, hA⟩ := ha hc.1
    obtain ⟨B, hd', he', hf', hB⟩ := hb hc.2
    exact ⟨A + B, (totalDegree_add _ _).trans (max_le_max hd hd'),
      by rw [map_add, he, he']; rfl, by rw [map_add, hf, hf']; rfl,
      fun z ↦ by rw [eval₂_add, hA, hB]; rfl⟩
  | mul a b ha hb =>
    rw [prepare, Bool.and_eq_true] at hc
    obtain ⟨A, hd, he, hf, hA⟩ := ha hc.1
    obtain ⟨B, hd', he', hf', hB⟩ := hb hc.2
    exact ⟨A * B, (totalDegree_mul _ _).trans (Nat.add_le_add hd hd'),
      by rw [map_mul, he, he']; rfl, by rw [map_mul, hf, hf']; rfl,
      fun z ↦ by rw [eval₂_mul, hA, hB]; rfl⟩

end Circuit

end ManyBody.PolynomialCertificate

end
