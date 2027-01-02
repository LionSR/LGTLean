/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Domination
import LGTLean.Net.Winding.Probe

/-!
# An infrared bound for many modes at once

Let `score ψ f` be the expectation in a real wave function `ψ` of minus the Hamiltonian of a spin
system on a finite graph, `b ∑_v k_v - (a/2) ∑_e (s_{src e} - s_{dst e} - f_e)²`, with a field `f`
on the links, `a, b ≥ 0` (`LGT.Winding.score`), and suppose `score φ f ≤ B ‖φ‖²` for all `φ` and
all `f`. By Gaussian domination `B` may be the optimal constant at `f = 0` if the graph has enough
reflections. Let `A_i`, `i ∈ I`, be functions with `|A_i| ≤ 2` which are represented by gradients:
for coefficients `u_i` there is a field `F(u)` with

`∑_i (u_i A_i - u_i²/2) ≤ ∑_e (F(u)_e (s_{src e} - s_{dst e}) - F(u)_e²/2)`.

Let `G` bound the sum of the squared changes of all `A_i` under all single site changes. Then for
a unit vector `ψ` and every `r ≥ 1`

`a ((1/2) ∑_i ⟨A_i²⟩_ψ - 8 |I| / r) ≤ B - score ψ 0 + b r G / 64`.

The excess energy `B - score ψ 0` of `ψ` enters once, for the whole family, and not once for each
`A_i`. To obtain this, measure all `A_i` simultaneously with little disturbance
(`LGT.Winding.exists_probe`) and choose the field `F` according to the outcome.

## Main results

* `LGT.Winding.sum_moment_le`: the bound above.
-/

open Finset

noncomputable section

namespace LGT.Winding

variable {V E S I Z : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype S]
  [Fintype I] [Fintype Z] {src dst : E → V} {s : S → ℝ} {k : S → S} {a b : ℝ}

private theorem score_field (ψ : (V → S) → ℝ) (f : E → ℝ) :
    score src dst s k a b ψ f = score src dst s k a b ψ 0 +
      a * ∑ x, ψ x ^ 2 * ∑ e, (f e * (s (x (src e)) - s (x (dst e))) - f e ^ 2 / 2) := by
  unfold score bondCost
  simp only [Pi.zero_apply, sub_zero, mul_sum]
  conv_rhs =>
    rhs
    rw [sum_comm]
  rw [sub_add, sub_right_inj, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

private theorem flip_sum (ψ : (V → S) → ℝ) {w : Z → (V → S) → ℝ}
    (hw : ∀ x, ∑ z, w z x ^ 2 = 1) (hk : Function.Involutive k) (v : V) :
    flipScore k ψ v - 1 / 2 * (∑ x, ψ x ^ 2 *
      ∑ z, (w z x - w z (Function.update x v (k (x v)))) ^ 2) ≤
      ∑ z, flipScore k (fun x ↦ ψ x * w z x) v := by
  let T (x : V → S) := Function.update x v (k (x v))
  have ht : Function.Involutive T := by
    intro x
    simp [T, hk _]
  let D (x : V → S) := ∑ z, (w z x - w z (T x)) ^ 2
  have hd (x) : 0 ≤ D x := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs (x) : D (T x) = D x := by
    simp only [D, ht x]
    exact sum_congr rfl fun _ _ ↦ by rw [sub_sq_comm]
  have h₁ : ∑ x, ψ x ^ 2 * D x = ∑ x, ψ (T x) ^ 2 * D x := by
    refine Fintype.sum_bijective T ht.bijective _ _ (fun x ↦ ?_)
    rw [ht, hs]
  have h₂ (x) : D x = 2 - 2 * ∑ z, w z x * w z (T x) := by
    simp only [D, sub_sq, sum_sub_distrib, sum_add_distrib, hw, mul_assoc (2 : ℝ), ← mul_sum]
    ring
  unfold flipScore
  change (∑ x, ψ x * ψ (T x)) - 1 / 2 * (∑ x, ψ x ^ 2 * D x) ≤
    ∑ z, ∑ x, ψ x * w z x * (ψ (T x) * w z (T x))
  rw [show 1 / 2 * (∑ x, ψ x ^ 2 * D x) =
        ∑ x, (ψ x ^ 2 + ψ (T x) ^ 2) / 4 * D x by
      simp only [div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib]
      linarith only [h₁], ← sum_sub_distrib]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun x _ ↦ ?_
  have h₃ (z) : ψ x * w z x * (ψ (T x) * w z (T x)) =
      ψ x * ψ (T x) * (w z x * w z (T x)) := by ring
  rw [sum_congr rfl fun z _ ↦ h₃ z, ← mul_sum]
  linarith only [mul_nonneg (sq_nonneg (ψ x - ψ (T x))) (hd x),
    congrArg (ψ x * ψ (T x) * ·) (h₂ x)]

private theorem score_sum (s : S → ℝ) (ψ : (V → S) → ℝ) {w : Z → (V → S) → ℝ}
    (hw : ∀ x, ∑ z, w z x ^ 2 = 1) (hk : Function.Involutive k) (hb : 0 ≤ b)
    {D : ℝ} (hd : ∀ x, ∑ v, ∑ z,
      (w z x - w z (Function.update x v (k (x v)))) ^ 2 ≤ D) (hn : ∑ x, ψ x ^ 2 = 1) :
    score src dst s k a b ψ 0 - b / 2 * D ≤
      ∑ z, score src dst s k a b (fun x ↦ ψ x * w z x) 0 := by
  have h₁ : (∑ v, flipScore k ψ v) - 1 / 2 * D ≤
      ∑ z, ∑ v, flipScore k (fun x ↦ ψ x * w z x) v := by
    have h := sum_le_sum (s := univ) (fun v _ ↦ flip_sum ψ hw hk v)
    rw [sum_sub_distrib, ← mul_sum] at h
    conv_rhs => rw [sum_comm]
    refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _) h
    rw [sum_comm]
    simp_rw [← mul_sum]
    exact (sum_le_sum (s := univ) fun x _ ↦
      mul_le_mul_of_nonneg_left (hd x) (sq_nonneg (ψ x))).trans_eq (by
        rw [← sum_mul, hn, one_mul])
  have h₂ (e : E) :
      ∑ z, bondCost s (fun x ↦ ψ x * w z x) (src e) (dst e) 0 =
        bondCost s ψ (src e) (dst e) 0 := by
    unfold bondCost
    rw [sum_comm]
    simp only [mul_pow, ← sum_mul, ← mul_sum, hw, mul_one]
  unfold score
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  conv_rhs =>
    rhs
    rhs
    rw [sum_comm]
  simp only [Pi.zero_apply, h₂]
  linarith only [mul_le_mul_of_nonneg_left h₁ hb]

/-- **An infrared bound for a family of observables.** Let `a, b ≥ 0`, `k` an involution, and
`score φ f ≤ B ‖φ‖²` for all `φ` and `f`. Let `|A_i| ≤ 2`, let the squared changes of all `A_i`
under all single site changes add up to at most `G`, and let every `u ∈ ℝ^I` have a field `F(u)`
with `∑_i (u_i A_i - u_i²/2) ≤ ∑_e (F(u)_e (s_{src e} - s_{dst e}) - F(u)_e²/2)`. Then for every
unit vector `ψ` and `r ≥ 1`, `a ((1/2) ∑_i ⟨A_i²⟩_ψ - 8 |I| / r) ≤ B - score ψ 0 + b r G / 64`. -/
theorem sum_moment_le {B G : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : Function.Involutive k)
    (hB : ∀ φ f, score src dst s k a b φ f ≤ B * ∑ x, φ x ^ 2)
    (ψ : (V → S) → ℝ) (hn : ∑ x, ψ x ^ 2 = 1)
    (A : I → (V → S) → ℝ) (hA : ∀ i x, |A i x| ≤ 2)
    (hG : ∀ x, ∑ v, ∑ i, (A i x - A i (Function.update x v (k (x v)))) ^ 2 ≤ G)
    (F : (I → ℝ) → E → ℝ)
    (hF : ∀ (u : I → ℝ) x, ∑ i, (u i * A i x - u i ^ 2 / 2) ≤
      ∑ e, (F u e * (s (x (src e)) - s (x (dst e))) - F u e ^ 2 / 2))
    {r : ℕ} (hr : 0 < r) :
    a * ((∑ i, ∑ x, ψ x ^ 2 * A i x ^ 2) / 2 - Fintype.card I * (8 / (r : ℝ))) ≤
      B - score src dst s k a b ψ 0 + b / 2 * ((r : ℝ) / 32 * G) := by
  classical
  obtain ⟨w, q, hw, hq, hw'⟩ := exists_probe A hA hr
  let W z x := ψ x * w z x
  have hd (x) : ∑ v, ∑ z, (w z x - w z (Function.update x v (k (x v)))) ^ 2 ≤
      (r : ℝ) / 32 * G := by
    refine le_trans (sum_le_sum (s := univ) (fun v _ ↦ hw' x
      (Function.update x v (k (x v))))) ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hG x) (by positivity)
  have hlo := score_sum (src := src) (dst := dst) (a := a) s ψ hw hk hb hd hn
  have hhi (z) :
      score src dst s k a b (W z) 0 +
        a * ∑ x, W z x ^ 2 * ∑ i, (q z i * A i x - q z i ^ 2 / 2) ≤
      B * ∑ x, W z x ^ 2 := by
    have h := hB (W z) (F (q z))
    rw [score_field] at h
    refine le_trans ?_ h
    refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ ha) _
    exact sum_le_sum (s := univ) (fun x _ ↦ mul_le_mul_of_nonneg_left
      (hF (q z) x) (sq_nonneg _))
  have htot := sum_le_sum (s := univ) (fun z _ ↦ hhi z)
  have hn' : ∑ z, ∑ x, W z x ^ 2 = 1 := by
    rw [sum_comm]
    simp only [W, mul_pow, ← mul_sum, hw, mul_one, hn]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hn', mul_one] at htot
  have hsum : (∑ i, ∑ x, ψ x ^ 2 * A i x ^ 2) / 2 - Fintype.card I * (8 / (r : ℝ)) ≤
      ∑ z, ∑ x, W z x ^ 2 * ∑ i, (q z i * A i x - q z i ^ 2 / 2) := by
    conv_lhs =>
      lhs
      lhs
      rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine le_trans (le_of_eq ?_) (le_trans (sum_le_sum (s := univ) (fun x _ ↦
      mul_le_mul_of_nonneg_left (hq x) (sq_nonneg (ψ x)))) (le_of_eq ?_))
    · rw [sum_congr rfl fun x _ ↦ mul_sub _ _ _, sum_sub_distrib, ← sum_mul, hn, one_mul]
      simp only [← mul_div_assoc, ← sum_div, ← mul_sum]
    simp only [W, mul_pow, mul_assoc (ψ _ ^ 2), ← mul_sum]
  change _ ≤ ∑ z, score src dst s k a b (W z) 0 at hlo
  linarith only [hlo, htot, mul_le_mul_of_nonneg_left hsum ha]

end LGT.Winding
