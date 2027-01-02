/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Packing
import LGTLean.Examples.Winding.Unwrapped

/-!
# Differences of averages over adjacent squares as divergences of flows

For Ising spins on the torus `(ℤ/L)²` let `m_p(x)` be the average of the spins over the square of
side `n ≤ L` at `p`, and consider the difference `m_p - m_{p + n e_ν}` of the averages over two
adjacent squares. It can be written as `∑_e f_e (σ_{src e} - σ_{dst e})` with a function
`f = flow n n p ν` on the links whose square sum is at most one. Let `p_i`, `i ∈ I`, be points for
which these functions have disjoint supports. Then for all real `u_i` and every configuration,
with `F = ∑_i u_i f^i`,

`∑_i (u_i (m_{p_i} - m_{p_i + n e_ν}) - u_i²/2) ≤ ∑_e (F_e (σ_{src e} - σ_{dst e}) - F_e²/2)`.

Moreover the squared changes of `m_p - m_q` under all single spin flips add up to at most `16/n²`.
These are hypotheses of the infrared bound `LGT.Winding.sum_moment_le`.

## Main results

* `LGT.Winding.sum_disjoint_field`: linear combinations of functions with disjoint supports.
* `LGT.Ising.dipole_field_reward`: the inequality above.
* `LGT.Ising.sum_dipole_flip_sq`: the changes under flips.
-/

open LGT.GroupElement (sgn)
open Matrix Finset

noncomputable section

namespace LGT.Winding

/-- Let `f_i` be functions on a finite set with square sum at most one and pairwise disjoint
supports. For real `u_i` put `F = ∑_i u_i f_i`. Then
`∑_i (u_i ⟨f_i, X⟩ - u_i²/2) ≤ ∑_e (F_e X_e - F_e²/2)` for every real function `X`. -/
theorem sum_disjoint_field {I E : Type*} [Fintype I] [Fintype E] (f : I → E → ℝ)
    (hn : ∀ i, ∑ e, f i e ^ 2 ≤ 1) (hd : ∀ i j e, f i e ≠ 0 → f j e ≠ 0 → i = j)
    (u : I → ℝ) (X : E → ℝ) :
    (∑ i, (u i * (∑ e, f i e * X e) - u i ^ 2 / 2)) ≤
      ∑ e, ((∑ i, u i * f i e) * X e - (∑ i, u i * f i e) ^ 2 / 2) := by
  classical
  have he (e) : (∑ i, u i * f i e) ^ 2 = ∑ i, u i ^ 2 * f i e ^ 2 := by
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_eq_single i]
    · ring
    · intro j _ hj
      by_cases h : f i e = 0
      · simp [h]
      have h' : f j e = 0 := by_contradiction fun h' ↦ hj (hd j i e h' h)
      simp [h']
    exact fun h ↦ (h (mem_univ _)).elim
  rw [sum_sub_distrib, sum_sub_distrib]
  apply sub_le_sub
  · simp only [mul_sum, sum_mul, mul_assoc]
    exact le_of_eq sum_comm
  simp_rw [he]
  rw [← sum_div, ← sum_div, sum_comm]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact sum_le_sum fun i _ ↦ by
    rw [← mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (hn i)

end LGT.Winding

namespace LGT.Ising

open GroupElement Z2 Winding Block

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {L n : ℕ} [NeZero L]

local notation "𝕍" => Fin 2 → ZMod L
local notation "ℰ" => (Fin 2 → ZMod L) × Fin 2
local notation "𝒮" => (Fin 2 → ZMod L) → ℤ₂

/-- The average of the spins over a square is at most one in absolute value. -/
theorem abs_average_sign (hn : 0 < n) (p : 𝕍) (x : 𝒮) :
    |average n p (sgn ∘ x)| ≤ 1 := by
  rw [average_eq, ← sum_coefficient hn p]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ ↦ by
    rw [abs_mul, abs_of_nonneg (coefficient_nonneg _ _ _), Function.comp_apply]
    rcases GroupElement.sgn_eq (x q) with h | h <;> simp [h])

/-- For `0 < n ≤ L` the squared changes, under all single spin flips, of the difference of the
averages over two squares of side `n` add up to at most `16/n²`. -/
theorem sum_dipole_flip_sq (hn : 0 < n) (hL : n ≤ L) (p q : 𝕍) (x : 𝒮) :
    ∑ v, ((average n p (sgn ∘ x) - average n q (sgn ∘ x)) -
      (average n p (sgn ∘ flipSpin v x) - average n q (sgn ∘ flipSpin v x))) ^ 2 ≤
        16 / (n : ℝ) ^ 2 := by
  have h (u v : 𝕍) : average n u (sgn ∘ x) - average n u (sgn ∘ flipSpin v x) =
      2 * coefficient n u v * sgn (x v) := by
    rw [average_eq, average_eq, ← sum_sub_distrib, sum_eq_single v]
    · simp only [Function.comp_apply, flipSpin, Function.update_self, signR_ofAdd_mul]
      ring
    · intro j _ hj
      simp [flipSpin, hj]
    exact fun h ↦ (h (mem_univ _)).elim
  calc
    _ = ∑ v, 4 * (coefficient n p v - coefficient n q v) ^ 2 := by
      refine sum_congr rfl fun v _ ↦ ?_
      rw [sub_sub_sub_comm, h, h]
      rcases GroupElement.sgn_eq (x v) with hh | hh <;> rw [hh] <;> ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_sub_sq_le hn hL p q)
        (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)

/-- Let the flows between the squares at `p_i` and at `p_i + n e_ν` have disjoint supports, and
let `F` be their linear combination with coefficients `u_i`. Then
`∑_i (u_i d_i - u_i²/2) ≤ ∑_e (F_e (σ_{src e} - σ_{dst e}) - F_e²/2)`, where `d_i` is the
difference of the averages over the two squares. -/
theorem dipole_field_reward {I : Type*} [Fintype I] (hn : 0 < n) (hL : n ≤ L)
    (ν : Fin 2) (p : I → 𝕍)
    (hd : ∀ i j e, flow n n (p i) ν e ≠ 0 → flow n n (p j) ν e ≠ 0 → i = j)
    (u : I → ℝ) (x : 𝒮) :
    (∑ i, (u i * (average n (p i) (sgn ∘ x) -
      average n (p i + Pi.single ν (n : ZMod L)) (sgn ∘ x)) - u i ^ 2 / 2)) ≤
      ∑ e : ℰ, ((∑ i, u i * flow n n (p i) ν e) *
        (sgn (x e.1) - sgn (x (e.1 + Pi.single e.2 1))) -
        (∑ i, u i * flow n n (p i) ν e) ^ 2 / 2) := by
  have h := sum_disjoint_field (fun i ↦ flow n n (p i) ν)
    (fun i ↦ sum_flow_sq_le hn hL le_rfl _ _) hd u
    (fun e ↦ (sgn ∘ x) e.1 - (sgn ∘ x) (e.1 + Pi.single e.2 1))
  simp_rw [average_sub_eq] at h
  exact h

end LGT.Ising
