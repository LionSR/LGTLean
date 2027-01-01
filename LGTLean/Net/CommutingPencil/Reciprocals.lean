/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CommutingPencil.Triangles
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A common plane for the reciprocals of positive eigenvectors

Let `X,F` be diagonal and `[X,T²] = [F,T]`. Suppose that `T` is real symmetric
with positive entries off the diagonal. If `z` is a positive eigenvector of
`T - a X`, the quantities `(x i - x j) z i z j / T i j` sum to zero around each
triangle. Thus any two distinct entries of `x` select two coordinates which
determine the whole reciprocal vector linearly, independently of `a`.

This is a matrix criterion for the strict total positivity problem in
`docs/conjectures/seventh_casimir.md`, motivated by arXiv:2407.19181v2,
lines 883–885. We do not assume simplicity of the other eigenvalues.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.CommutingPencil

variable {ι : Type*} {T : Matrix ι ι ℝ} {x f z : ι → ℝ} {a b : ℝ}

/-- Skew entries for the plane of reciprocal vectors. -/
def bracket (T : Matrix ι ι ℝ) (x : ι → ℝ) (i j : ι) : ℝ := (x i - x j) / T i j

@[simp] theorem bracket_self (T : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    bracket T x i i = 0 := by simp [bracket]

theorem bracket_swap (hT : T.IsSymm) (x : ι → ℝ) (i j : ι) :
    bracket T x j i = -bracket T x i j := by
  rw [bracket, bracket, hT.apply i j, ← neg_div, neg_sub]

theorem mul_bracket (hp : ∀ i j, i ≠ j → 0 < T i j) (x : ι → ℝ) (i j : ι) :
    T i j * bracket T x i j = x i - x j := by
  by_cases h : i = j
  · simp [h]
  exact mul_div_cancel₀ _ (hp i j h).ne'

private def edge (T : Matrix ι ι ℝ) (x z : ι → ℝ) (i j : ι) : ℝ :=
  bracket T x i j * z i * z j

private def flow (T : Matrix ι ι ℝ) (x z : ι → ℝ) (i j k : ι) : ℝ :=
  T i j * T j k * T k i * cycleSum (edge T x z) i j k

private def rate (T : Matrix ι ι ℝ) (z : ι → ℝ) (i k : ι) : ℝ :=
  T i k * z k / z i

variable [Fintype ι]

private def moment (T : Matrix ι ι ℝ) (x z : ι → ℝ) (i : ι) : ℝ :=
  ∑ k, (x i - x k) * rate T z i k

private def potential (T : Matrix ι ι ℝ) (x f z : ι → ℝ) (a b : ℝ) (i : ι) : ℝ :=
  f i + moment T x z i - a * x i ^ 2 - 2 * b * x i

private theorem rate_sum (hz : IsPositiveMode T x a b z) (i : ι) :
    ∑ k, rate T z i k = a * x i + b := by
  simp only [rate, div_eq_mul_inv, ← Finset.sum_mul, hz.2 i]
  rw [mul_inv_cancel_right₀ (hz.1 i).ne']

omit [Fintype ι] in
private theorem flow_eq (hT : T.IsSymm) (hp : ∀ i j, i ≠ j → 0 < T i j)
    (hz : ∀ i, 0 < z i) (x : ι → ℝ) (i j k : ι) :
    flow T x z i j k =
      (x i - x j) * (T i k * T k j) * z i * z j +
        T i j * z i * z j * (((x i - x k) * rate T z i k - (x j - x k) * rate T z j k) -
          (x i - x j) * (rate T z i k + rate T z j k)) := by
  have he (r s : ι) : T r s * edge T x z r s = (x r - x s) * z r * z s := by
    rw [edge, ← mul_assoc, ← mul_assoc, mul_bracket hp]
  have hr (r : ι) : rate T z r k * z r = T r k * z k :=
    div_mul_cancel₀ _ (hz r).ne'
  have hki := he k i
  rw [hT.apply i k] at hki
  rw [flow, cycleSum, hT.apply i k, hT.apply j k]
  linear_combination
    T j k * T i k * he i j + T i j * T i k * he j k + T i j * T j k * hki
      - T i j * z j * (x j - x k) * hr i + T i j * z i * (x i - x k) * hr j

private theorem flow_sum (hq : IsQuadratic T x f) (hT : T.IsSymm)
    (hp : ∀ i j, i ≠ j → 0 < T i j) (hz : IsPositiveMode T x a b z) (i j : ι) :
    ∑ k, flow T x z i j k =
      T i j * z i * z j * (potential T x f z a b i - potential T x f z a b j) := by
  simp only [flow_eq hT hp hz.1, sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib,
    ← Matrix.mul_apply, hq i j, rate_sum hz, potential, moment]
  ring

omit [Fintype ι] in
private theorem flow_anti (hT : T.IsSymm) (x z : ι → ℝ) (i j k : ι) :
    flow T x z i j k = -flow T x z i k j := by
  simp only [flow, cycleSum, edge]
  rw [bracket_swap hT x i k, bracket_swap hT x i j, bracket_swap hT x j k,
    hT.apply i k, hT.apply i j, hT.apply j k]
  ring

omit [Fintype ι] in
private theorem flow_nonneg (hT : T.IsSymm) (hp : ∀ i j, i ≠ j → 0 < T i j)
    (x z : ι → ℝ) (i j k : ι) :
    0 ≤ flow T x z i j k * cycleSum (edge T x z) i j k := by
  by_cases hij : i = j
  · subst j
    simp only [flow, cycleSum, edge, bracket_self, bracket_swap hT x i k]
    exact le_of_eq (by ring)
  by_cases hjk : j = k
  · subst k
    simp only [flow, cycleSum, edge, bracket_self, bracket_swap hT x i j]
    exact le_of_eq (by ring)
  by_cases hki : k = i
  · subst k
    simp only [flow, cycleSum, edge, bracket_self, bracket_swap hT x i j]
    exact le_of_eq (by ring)
  rw [flow, mul_assoc, ← sq]
  exact mul_nonneg (mul_pos (mul_pos (hp i j hij) (hp j k hjk)) (hp k i hki)).le (sq_nonneg _)

private theorem cycle_eq_zero (hq : IsQuadratic T x f) (hT : T.IsSymm)
    (hp : ∀ i j, i ≠ j → 0 < T i j) (hz : IsPositiveMode T x a b z) (i j k : ι) :
    cycleSum (edge T x z) i j k = 0 := by
  by_cases hij : i = j
  · subst j
    simp only [cycleSum, edge, bracket_self, bracket_swap hT x i k]
    ring
  by_cases hjk : j = k
  · subst k
    simp only [cycleSum, edge, bracket_self, bracket_swap hT x i j]
    ring
  by_cases hki : k = i
  · subst k
    simp only [cycleSum, edge, bracket_self, bracket_swap hT x i j]
    ring
  have hc (i j k : ι) : flow T x z i j k = flow T x z j k i := by
    simp only [flow, cycleSum]
    ring
  have he := edge_sum_eq_zero (flow_anti hT x z)
    (w := fun i j => T i j * z i * z j)
    (fun i j h => mul_pos (mul_pos (hp i j h) (hz.1 i)) (hz.1 j)) (flow_sum hq hT hp hz)
  have e := triangle_mul_eq_zero hc he (flow_nonneg hT hp x z) i j k
  rw [flow, mul_assoc, ← sq] at e
  have h := mul_pos (mul_pos (hp i j hij) (hp j k hjk)) (hp k i hki)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left h.ne')

/-- All positive modes of the pencil obey the same linear equations in their
reciprocals. The equations do not contain the eigenvalue or the parameter. -/
theorem IsQuadratic.reciprocal (hq : IsQuadratic T x f) (hT : T.IsSymm)
    (hp : ∀ i j, i ≠ j → 0 < T i j) (hz : IsPositiveMode T x a b z) (l i r : ι) :
    bracket T x l r / z i = bracket T x i r / z l + bracket T x l i / z r := by
  have he := cycle_eq_zero hq hT hp hz l i r
  simp only [cycleSum, edge, bracket_swap hT x l r] at he
  have hl := (hz.1 l).ne'
  have hi := (hz.1 i).ne'
  have hr := (hz.1 r).ne'
  field_simp
  linear_combination -he

/-- The four-index Plücker identities. In particular every column of the skew
matrix is a linear combination of any two with nonzero bracket. -/
theorem IsQuadratic.plucker (hq : IsQuadratic T x f) (hT : T.IsSymm)
    (hp : ∀ i j, i ≠ j → 0 < T i j) (hz : IsPositiveMode T x a b z) (l i j r : ι) :
    bracket T x i r * bracket T x l j - bracket T x l i * bracket T x j r =
      bracket T x l r * bracket T x i j := by
  have he (u v : ι) := cycle_eq_zero hq hT hp hz l u v
  have hi := he i r
  have hj := he j r
  have hij := he i j
  simp only [cycleSum, edge, bracket_swap hT x l r, bracket_swap hT x l j] at hi hj hij
  apply mul_left_cancel₀ (mul_pos (mul_pos (hz.1 i) (hz.1 j)) (hz.1 r)).ne'
  linear_combination
    bracket T x l j * z j * hi - bracket T x l i * z i * hj - bracket T x l r * z r * hij

end ManyBody.CommutingPencil
