/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.LinearCombination

/-!
# The number of words in blocks of length three and four

`blockCount n` is the number of words of total length `n` in two letters of length `3` and `4`:
`a₀ = 1`, `a₁ = a₂ = 0`, `a₃ = 1` and `a_{n+4} = a_{n+1} + a_n`. In the constrained `U(1)` lattice
gauge theory of arXiv:2505.18143 the letters are the charged and the neutral clusters of charges,
each with the least vacuum next to it.

Let `η = 1.2207…` be the positive root of `η⁴ = η + 1` (`growth`). Then `a_n / η^n` converges to a
positive number (`exists_tendsto_blockCount_div`).

The proof uses no other root of the polynomial. The numbers `b_n = a_n / η^n` satisfy
`b_{n+4} = α b_{n+1} + β b_n` with `α = η⁻³`, `β = η⁻⁴` and `α + β = 1`. So
`b_{n+3} + b_{n+2} + b_{n+1} + β b_n` is constant, while the same expression in the squares
decreases by `α β (b_{n+1} - b_n)²`. Hence `b_{n+1} - b_n → 0`, and the constant sum gives the
limit. -/

open Filter Topology

namespace LGT.RydbergChain

/-- The number of words of total length `n` in two letters of length `3` and `4`. -/
def blockCount : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | n + 4 => blockCount (n + 1) + blockCount n

theorem blockCount_add_four (n : ℕ) :
    blockCount (n + 4) = blockCount (n + 1) + blockCount n := by
  rw [blockCount]

/-- The sum of the numbers of words over all lengths of the same parity is a sum of three terms. -/
theorem sum_blockCount {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n / 2 + 1), blockCount (n - 2 * k) + n % 2 =
      blockCount (n + 1) + blockCount n + blockCount (n - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => omega
    | 1 => decide
    | 2 => decide
    | n + 3 =>
      have h := ih (n + 1) (by omega) (by omega)
      have e : (n + 3) / 2 + 1 = ((n + 1) / 2 + 1) + 1 := by omega
      have h' : ∑ k ∈ Finset.range ((n + 1) / 2 + 1), blockCount (n + 3 - 2 * (k + 1)) =
          ∑ k ∈ Finset.range ((n + 1) / 2 + 1), blockCount (n + 1 - 2 * k) :=
        Finset.sum_congr rfl fun k _ ↦ by congr 1; omega
      rw [e, Finset.sum_range_succ', h']
      have h4 := blockCount_add_four n
      simp only [show n + 3 + 1 = n + 4 from rfl, h4, show n + 3 - 1 = n + 2 from rfl,
        show n + 1 + 1 = n + 2 from rfl, show n + 1 - 1 = n from rfl,
        Nat.mul_zero, Nat.sub_zero] at h ⊢
      omega

/-- The equation `x⁴ = x + 1` has a root between `1.22` and `1.221`. -/
theorem exists_growth : ∃ x : ℝ, 1.22 ≤ x ∧ x ≤ 1.221 ∧ x ^ 4 = x + 1 := by
  have h := intermediate_value_Icc (show (1.22 : ℝ) ≤ 1.221 by norm_num)
    (f := fun x : ℝ ↦ x ^ 4 - x) (by fun_prop)
  obtain ⟨x, hx, h1⟩ := h (show (1 : ℝ) ∈ _ by constructor <;> norm_num)
  exact ⟨x, hx.1, hx.2, by linarith [show x ^ 4 - x = 1 from h1]⟩

/-- The growth rate `η = 1.2207…` of the number of words, the positive root of `η⁴ = η + 1`. -/
noncomputable def growth : ℝ := exists_growth.choose

theorem le_growth : 1.22 ≤ growth := exists_growth.choose_spec.1

theorem growth_le : growth ≤ 1.221 := exists_growth.choose_spec.2.1

theorem growth_pow_four : growth ^ 4 = growth + 1 := exists_growth.choose_spec.2.2

theorem growth_pos : 0 < growth := by linarith [le_growth]

/-- `growth` is the only positive root of `x⁴ = x + 1`. -/
theorem eq_growth {x : ℝ} (hx : 0 < x) (h : x ^ 4 = x + 1) : x = growth := by
  have hg := le_growth
  have h0 : (x - growth) * (x ^ 3 + x ^ 2 * growth + x * growth ^ 2 + growth ^ 3 - 1) = 0 := by
    linear_combination h - growth_pow_four
  rcases mul_eq_zero.1 h0 with h1 | h1
  · linarith
  · have : 1.22 ^ 3 ≤ growth ^ 3 := pow_le_pow_left₀ (by norm_num) hg 3
    have : 0 < x ^ 3 + x ^ 2 * growth + x * growth ^ 2 := by have := growth_pos; positivity
    norm_num at *
    linarith

/-- A sequence with `b_{n+4} = α b_{n+1} + β b_n`, `α + β = 1` and `α, β > 0` converges to
`(b₃ + b₂ + b₁ + β b₀) / (3 + β)`. -/
theorem tendsto_of_convex_recurrence {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (h1 : α + β = 1)
    {b : ℕ → ℝ} (hb : ∀ n, b (n + 4) = α * b (n + 1) + β * b n) :
    Tendsto b atTop (𝓝 ((b 3 + b 2 + b 1 + β * b 0) / (3 + β))) := by
  obtain rfl : α = 1 - β := by linarith
  have hK (n : ℕ) : b (n + 3) + b (n + 2) + b (n + 1) + β * b n = b 3 + b 2 + b 1 + β * b 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih, show n + 1 + 3 = n + 4 from rfl, hb]; ring_nf
  let S : ℕ → ℝ := fun n ↦ b (n + 3) ^ 2 + b (n + 2) ^ 2 + b (n + 1) ^ 2 + β * b n ^ 2
  have hS (n : ℕ) : S n - S (n + 1) = (1 - β) * β * (b (n + 1) - b n) ^ 2 := by
    simp only [S, show n + 1 + 3 = n + 4 from rfl, hb, show n + 1 + 2 = n + 3 from rfl,
      show n + 1 + 1 = n + 2 from rfl]
    ring
  have hanti : Antitone S := antitone_nat_of_succ_le fun n ↦ by
    have := hS n
    have : 0 ≤ (1 - β) * β * (b (n + 1) - b n) ^ 2 := by positivity
    linarith
  have hbdd : BddBelow (Set.range S) := ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  have h2 : Tendsto (fun n ↦ (1 - β) * β * (b (n + 1) - b n) ^ 2) atTop (𝓝 0) := by
    simpa only [← hS, sub_self, Function.comp_def] using
      hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
  have h3 : Tendsto (fun n ↦ b (n + 1) - b n) atTop (𝓝 0) := by
    have h4 := h2.const_mul ((1 - β) * β)⁻¹
    have hne : (1 - β) * β ≠ 0 := (mul_pos hα hβ).ne'
    simp only [mul_zero, inv_mul_cancel_left₀ hne] at h4
    have h5 := (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp h4
    simp only [Function.comp_def, Real.sqrt_sq_eq_abs] at h5
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 h5
  have h31 := h3.comp (tendsto_add_atTop_nat 1)
  have h32 := h3.comp (tendsto_add_atTop_nat 2)
  have h6 : Tendsto (fun n ↦ ((b 3 + b 2 + b 1 + β * b 0) - (b (n + 2 + 1) - b (n + 2)) -
      2 * (b (n + 1 + 1) - b (n + 1)) - 3 * (b (n + 1) - b n)) / (3 + β)) atTop
      (𝓝 (((b 3 + b 2 + b 1 + β * b 0) - 0 - 2 * 0 - 3 * 0) / (3 + β))) :=
    (((tendsto_const_nhds.sub h32).sub (h31.const_mul 2)).sub (h3.const_mul 3)).div_const _
  simp only [mul_zero, sub_zero] at h6
  refine h6.congr fun n ↦ ?_
  rw [div_eq_iff (by positivity), ← hK n]
  ring_nf

/-- The number of words of length `n` is asymptotic to a positive multiple of `η^n`. -/
theorem exists_tendsto_blockCount_div :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n ↦ (blockCount n : ℝ) / growth ^ n) atTop (𝓝 c) := by
  have hg := growth_pos
  have h4 := growth_pow_four
  have h1 : (growth ^ 3)⁻¹ + (growth ^ 4)⁻¹ = 1 := by
    field_simp
    linarith
  refine ⟨_, ?_, tendsto_of_convex_recurrence (b := fun n ↦ (blockCount n : ℝ) / growth ^ n)
    (inv_pos.2 (pow_pos hg 3)) (inv_pos.2 (pow_pos hg 4)) h1 fun n ↦ ?_⟩
  · simp only [blockCount]
    positivity
  · simp only [blockCount_add_four, Nat.cast_add]
    have : growth ≠ 0 := hg.ne'
    rw [pow_add growth n 4, pow_add growth n 1]
    field_simp

end LGT.RydbergChain
