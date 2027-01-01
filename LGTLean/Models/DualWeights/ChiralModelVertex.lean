/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# The vertex functions of the principal chiral model are positive

P. V. Buividovich and A. Davody, arXiv:1705.03368, expand the principal chiral model on the lattice
in the coupling, with the Cayley map. The vertices of the expansion with `2 v + 2` legs are the
functions `V(q₁, …, q_{2v+1})` of equation `vertex_func_def` (TeX line 1690). They write (line
1712): "An important property of the vertex functions is that they are positive for all values of
`q₁, …, q_{2v+1}`. While we don't have an explicit proof of this statement, in our Monte-Carlo
simulations with over `10¹⁴` Metropolis updates in total we have explicitly checked that the values
of vertex function were always positive."

`vertex_eq` writes the vertex function as a sum of squares: with the partial sums
`S_j = q₁ + ⋯ + q_j` it is `m₀² + ∑_μ |∑_{j=0}^{2v+1} (-1)^j exp(i S_{j,μ})|²`. So it is positive
(`vertex_pos`), in every dimension.

This is a statement about the vertices. The expansion of the source still has a sign problem, from
the signs `(-λ/8)^v` of the orders.
-/

open Finset

namespace LGT.ChiralModel

/-- The lattice Laplacian in momentum space, `Δ(p) = ∑_μ 4 sin²(p_μ / 2)`. -/
noncomputable def laplacian {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ μ, 4 * Real.sin (p μ / 2) ^ 2

/-- **The vertex function** `V(q₁, …, q_n)` of arXiv:1705.03368, equation `vertex_func_def`, for
`n = 2 v + 1`:
`m₀² + ∑_{l=1}^{n} (-1)^{l-1} ∑_{m=0}^{n-l} Δ(q_{m+1} + ⋯ + q_{m+l})`. The momentum `q_{i+1}` is
`q i`. -/
noncomputable def vertex {ι : Type*} [Fintype ι] (m₀ : ℝ) (n : ℕ) (q : ℕ → ι → ℝ) : ℝ :=
  m₀ ^ 2 + ∑ l ∈ Icc 1 n, (-1) ^ (l - 1) *
    ∑ m ∈ range (n - l + 1), laplacian (∑ i ∈ Ico m (m + l), q i)

/-- The real part of `∑_{j=0}^{n} (-1)^j exp(i S_j)`. -/
noncomputable def cosSum (S : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range (n + 1), (-1) ^ j * Real.cos (S j)

/-- The imaginary part of `∑_{j=0}^{n} (-1)^j exp(i S_j)`. -/
noncomputable def sinSum (S : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range (n + 1), (-1) ^ j * Real.sin (S j)

theorem neg_one_pow_sub {n l : ℕ} (h : l ≤ n) : (-1 : ℝ) ^ (n - l) = (-1) ^ n * (-1) ^ l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← mul_pow]
  norm_num

/-- The sum of the terms in which the last partial sum is `S (n + 1)`. -/
theorem sum_last (S : ℕ → ℝ) (n : ℕ) :
    ∑ l ∈ range (n + 1), (-1) ^ l * (4 * Real.sin ((S (n + 1) - S (n - l)) / 2) ^ 2) =
      2 * (-1) ^ n * (∑ j ∈ range (n + 1), (-1 : ℝ) ^ j - Real.cos (S (n + 1)) * cosSum S n -
        Real.sin (S (n + 1)) * sinSum S n) := by
  rw [← sum_range_reflect, cosSum, sinSum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib,
    mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have e1 : n + 1 - 1 - j = n - j := by omega
  have e2 : n - (n - j) = j := by omega
  have h : 4 * Real.sin ((S (n + 1) - S j) / 2) ^ 2 =
      2 * (1 - (Real.cos (S (n + 1)) * Real.cos (S j) +
        Real.sin (S (n + 1)) * Real.sin (S j))) := by
    rw [← Real.cos_sub, Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    ring
  rw [e1, e2, neg_one_pow_sub hj', h]
  ring

/-- The alternating double sum is a sum of squares, up to the parity of `n`. -/
theorem sum_alternating (S : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, ∑ l ∈ range (k + 1), (-1) ^ l *
        (4 * Real.sin ((S (k + 1) - S (k - l)) / 2) ^ 2) =
      cosSum S n ^ 2 + sinSum S n ^ 2 - (∑ j ∈ range (n + 1), (-1 : ℝ) ^ j) ^ 2 := by
  induction n with
  | zero => simp [cosSum, sinSum]
  | succ n ih =>
    rw [sum_range_succ, ih, sum_last]
    have h1 : cosSum S (n + 1) = cosSum S n + (-1) ^ (n + 1) * Real.cos (S (n + 1)) :=
      sum_range_succ _ _
    have h2 : sinSum S (n + 1) = sinSum S n + (-1) ^ (n + 1) * Real.sin (S (n + 1)) :=
      sum_range_succ _ _
    rw [h1, h2, sum_range_succ (fun j ↦ (-1 : ℝ) ^ j) (n + 1), pow_succ]
    have h3 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination (((-1 : ℝ) ^ n) ^ 2) * (-(Real.sin_sq_add_cos_sq (S (n + 1))))

/-- **The vertex function as a sum of squares**, for an odd number of momenta. -/
theorem vertex_eq {ι : Type*} [Fintype ι] (m₀ : ℝ) (v : ℕ) (q : ℕ → ι → ℝ) :
    vertex m₀ (2 * v + 1) q = m₀ ^ 2 + ∑ μ,
      (cosSum (fun j ↦ ∑ i ∈ range j, q i μ) (2 * v + 1) ^ 2 +
        sinSum (fun j ↦ ∑ i ∈ range j, q i μ) (2 * v + 1) ^ 2) := by
  have h0 : ∑ j ∈ range (2 * v + 1 + 1), (-1 : ℝ) ^ j = 0 := by
    induction v with
    | zero => norm_num [sum_range_succ]
    | succ v ih =>
      rw [show 2 * (v + 1) + 1 + 1 = 2 * v + 1 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
        ih, pow_succ]
      ring
  rw [vertex]
  congr 1
  generalize 2 * v + 1 = n at *
  have h1 (μ : ι) := sum_alternating (fun j ↦ ∑ i ∈ range j, q i μ) n
  simp only [h0, zero_pow two_ne_zero, sub_zero] at h1
  simp only [← h1]
  have h2 : ∑ l ∈ Icc 1 n, (-1 : ℝ) ^ (l - 1) *
      ∑ m ∈ range (n - l + 1), laplacian (∑ i ∈ Ico m (m + l), q i) =
      ∑ l ∈ range n, ∑ m ∈ range (n - l),
        (-1 : ℝ) ^ l * laplacian (∑ i ∈ Ico m (m + (l + 1)), q i) := by
    rw [show Icc 1 n = Ico 1 (n + 1) by ext; simp, sum_Ico_eq_sum_range]
    refine sum_congr rfl fun l hl ↦ ?_
    have hl' := mem_range.mp hl
    rw [mul_sum, show 1 + l - 1 = l by omega, show n - (1 + l) + 1 = n - l by omega, add_comm 1 l]
  have h3 (m l : ℕ) (μ : ι) : (∑ i ∈ Ico m (m + (l + 1)), q i) μ =
      ∑ i ∈ range (m + l + 1), q i μ - ∑ i ∈ range m, q i μ := by
    rw [Finset.sum_apply, sum_Ico_eq_sub _ (by omega), ← add_assoc]
  rw [h2, ← sum_range_diag_flip n fun l m ↦
    (-1 : ℝ) ^ l * laplacian (∑ i ∈ Ico m (m + (l + 1)), q i), sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun l hl ↦ ?_
  have hl' : l ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hl)
  rw [laplacian, mul_sum]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [h3, Nat.sub_add_cancel hl']

/-- **The vertex functions are positive** for every number of legs, all momenta, every dimension and
every mass `m₀ ≠ 0`. In the source `m₀² = λ / 4`. -/
theorem vertex_pos {ι : Type*} [Fintype ι] {m₀ : ℝ} (hm : m₀ ≠ 0) (v : ℕ) (q : ℕ → ι → ℝ) :
    0 < vertex m₀ (2 * v + 1) q := by
  rw [vertex_eq]
  positivity

end LGT.ChiralModel
