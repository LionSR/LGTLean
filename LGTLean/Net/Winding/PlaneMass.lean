/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Arc
import LGTLean.Net.Winding.PlaneMomentum

/-!
# Concentration of a slowly varying family near zero momentum

Let `Ω` be a finite set, `ψ ∈ ℓ²(Ω)` a unit vector and `B_{jk}`, `j, k ∈ ℤ/N`, functions on `Ω`.
Let `planeMode B p` be the Fourier mode of `B` with the pair of momenta `p = (p₁, p₂)`, and write
`f ψ` for `LGT.Winding.trial ψ f`. Suppose that `‖B_{jk} ψ‖² ≥ d` for all `j, k`, and that `B`
changes by at most `s` in absolute value when `j` or `k` increases by one. If `2 (2Ms)² ≤ d/2`,
then

`∑_p ‖(planeMode B p) ψ‖² ≥ d/2`,

where the sum runs over the pairs `p` of momenta in `shortArc N M × shortArc N M`, that is, with
`2M |exp (2πi p_i / N) - 1| < 1` for `i = 1, 2`.

By Parseval's identity the sum over all momenta is the mean of `‖B_{jk} ψ‖²`, and the sum weighted
with `|exp (2πi p_i / N) - 1|²` is at most `s²`. No group action on `Ω` is needed.

## Main definitions

* `LGT.Winding.planeMode`: the Fourier modes in two variables.

## Main results

* `LGT.Winding.mass_shortArc`: the lower bound.
-/

open Finset AddChar
open scoped BigOperators

noncomputable section

namespace LGT.Winding

variable {N M : ℕ} [NeZero N] {Ω : Type*}
  {B : ZMod N → ZMod N → Ω → ℂ}

/-- The Fourier mode with momenta `p = (p₁, p₂)` of a family of functions indexed by
`(j, k) ∈ (ℤ/N)²`. -/
def planeMode (B : ZMod N → ZMod N → Ω → ℂ) (p : ZMod N × ZMod N) : Ω → ℂ :=
  mode (fun j ↦ mode (B j) p.2) p.1

private theorem mode_step (A : ZMod N → Ω → ℂ) (p : ZMod N) (x : Ω) :
    mode (fun j ↦ A (j + 1) - A j) p x = (ZMod.stdAddChar p - 1) * mode A p x := by
  simp only [mode, Pi.sub_apply, mul_sub, expect_sub_distrib, sub_mul, one_mul]
  congr 1
  rw [mul_expect]
  apply Fintype.expect_equiv (Equiv.addRight 1)
  intro j
  rw [show Equiv.addRight 1 j = j + 1 from rfl, ← mul_assoc, ← map_add_eq_mul,
    show p + -((j + 1) * p) = -(j * p) by ring]

private theorem plane_step₁ (p : ZMod N × ZMod N) (x : Ω) :
    planeMode (fun j k ↦ B (j + 1) k - B j k) p x =
      (ZMod.stdAddChar p.1 - 1) * planeMode B p x := by
  unfold planeMode
  rw [← mode_step]
  simp only [mode, Pi.sub_apply, mul_sub, expect_sub_distrib]

private theorem plane_step₂ (p : ZMod N × ZMod N) (x : Ω) :
    planeMode (fun j k ↦ B j (k + 1) - B j k) p x =
      (ZMod.stdAddChar p.2 - 1) * planeMode B p x := by
  unfold planeMode
  conv_lhs => rw [mode]
  conv_rhs => rhs; rw [mode]
  rw [mul_expect]
  exact expect_congr rfl fun j _ ↦ by rw [mode_step]; ring

variable [Fintype Ω] {ψ : EuclideanSpace ℂ Ω} {d s : ℝ}

private theorem parseval_mode (ψ : EuclideanSpace ℂ Ω) (A : ZMod N → Ω → ℂ) :
    (∑ p, ‖trial ψ (mode A p)‖ ^ 2) = 𝔼 j, ‖trial ψ (A j)‖ ^ 2 := by
  simp only [norm_trial_sq, expect_sum_comm, ← mul_expect]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← mul_sum, parseval]
  rfl

/-- Parseval's identity: the sum over all pairs of momenta of `‖(planeMode B p) ψ‖²` is the mean
over `(j, k)` of `‖B_{jk} ψ‖²`. -/
theorem parseval_plane (ψ : EuclideanSpace ℂ Ω) (B : ZMod N → ZMod N → Ω → ℂ) :
    (∑ p, ‖trial ψ (planeMode B p)‖ ^ 2) =
      𝔼 j, 𝔼 k, ‖trial ψ (B j k)‖ ^ 2 := by
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [planeMode, parseval_mode, ← expect_sum_comm]

private theorem parseval_plane_diff {z : ZMod N × ZMod N → ℂ}
    {D : ZMod N → ZMod N → Ω → ℂ}
    (hu : ‖ψ‖ = 1) (he : ∀ p x, planeMode D p x = z p * planeMode B p x)
    (hs : ∀ j k x, ‖D j k x‖ ≤ s) :
    (∑ p, ‖z p‖ ^ 2 * ‖trial ψ (planeMode B p)‖ ^ 2) ≤ s ^ 2 := by
  have hn (p) : ‖z p‖ ^ 2 * ‖trial ψ (planeMode B p)‖ ^ 2 = ‖trial ψ (planeMode D p)‖ ^ 2 := by
    rw [norm_trial_sq, norm_trial_sq, mul_sum]
    exact sum_congr rfl fun x _ ↦ by rw [he, norm_mul, mul_pow, mul_left_comm]
  simp_rw [hn]
  rw [parseval_plane]
  refine expect_le univ_nonempty fun j _ ↦ expect_le univ_nonempty fun k _ ↦ ?_
  rw [norm_trial_sq]
  calc
    _ ≤ ∑ x, ‖ψ x‖ ^ 2 * s ^ 2 := sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hs j k x) 2) (sq_nonneg _)
    _ = _ := by rw [← sum_mul, ← EuclideanSpace.norm_sq_eq, hu, one_pow, one_mul]

/-- Let `‖ψ‖ = 1`, `‖B_{jk} ψ‖² ≥ d`, and let `B` change by at most `s` under a unit step in
either index. If `2 (2Ms)² ≤ d/2`, then the sum of `‖(planeMode B p) ψ‖²` over the momenta
`p ∈ shortArc N M × shortArc N M` is at least `d/2`. -/
theorem mass_shortArc (hu : ‖ψ‖ = 1)
    (ho : ∀ j k, d ≤ ‖trial ψ (B j k)‖ ^ 2)
    (h₁ : ∀ j k x, ‖B (j + 1) k x - B j k x‖ ≤ s)
    (h₂ : ∀ j k x, ‖B j (k + 1) x - B j k x‖ ≤ s)
    (hM : 2 * (2 * (M : ℝ) * s) ^ 2 ≤ d / 2) :
    d / 2 ≤ ∑ p ∈ shortArc N M ×ˢ shortArc N M, ‖trial ψ (planeMode B p)‖ ^ 2 := by
  let S := shortArc N M ×ˢ shortArc N M
  let m (p) := ‖trial ψ (planeMode B p)‖ ^ 2
  let z (p : ZMod N) := ‖ZMod.stdAddChar p - 1‖
  have ha : d ≤ ∑ p, m p := by
    unfold m
    rw [parseval_plane]
    exact le_expect univ_nonempty fun j _ ↦ le_expect univ_nonempty fun k _ ↦ ho j k
  have hb : ∑ p, z p.1 ^ 2 * m p ≤ s ^ 2 :=
    parseval_plane_diff hu (plane_step₁ (B := B)) h₁
  have hc : ∑ p, z p.2 ^ 2 * m p ≤ s ^ 2 :=
    parseval_plane_diff hu (plane_step₂ (B := B)) h₂
  have hd (p) : m p ≤ (if p ∈ S then m p else 0) +
      (2 * (M : ℝ)) ^ 2 * (z p.1 ^ 2 * m p + z p.2 ^ 2 * m p) := by
    have hm : 0 ≤ m p := sq_nonneg _
    by_cases h : p ∈ S
    · rw [ite_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    rw [ite_eq_right h, zero_add, mul_add, ← mul_assoc, ← mul_assoc _ (z p.2 ^ 2),
      ← mul_pow _ (z p.1), ← mul_pow _ (z p.2)]
    simp only [S, mem_product, mem_shortArc, not_and_or, not_lt] at h
    rcases h with h | h
    · exact le_add_of_le_of_nonneg (le_mul_of_one_le_left hm (one_le_pow₀ h)) (by positivity)
    exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_left hm (one_le_pow₀ h))
  have he := ha.trans (sum_le_sum (s := univ) (fun p _ ↦ hd p))
  rw [sum_add_distrib, sum_ite_mem, univ_inter, ← mul_sum, sum_add_distrib] at he
  have hf := he.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (add_le_add hb hc) (sq_nonneg _)) _)
  change d / 2 ≤ ∑ p ∈ S, m p
  linarith only [hf, hM]

end LGT.Winding
