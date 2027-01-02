/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Momentum

/-!
# The energy of powers of an order parameter

Let `Ω` be a finite set of spin configurations and `τ_a : Ω → Ω`, `a ∈ ι`, the flips of single
spins. For a vector `ψ ∈ ℓ²(Ω)` and a function `f` on `Ω` put

`flipForm ψ τ f = ∑_a ∑_x |ψ(x)| |ψ(τ_a x)| |f(τ_a x) - f(x)|²`.

If `ψ` is the nonnegative ground state of a Hamiltonian with a transverse field of strength `b`,
then `(b/2) flipForm ψ τ f` is the energy of `f ψ` above the ground state, multiplied by `‖f ψ‖²`.
Assume `|ψ(τ_a x)| ≤ r |ψ(x)|` for all `a` and `x`, and `∑_a |f(τ_a x) - f(x)|² ≤ e` for all `x`.
We prove for every `k`

`flipForm ψ τ (f^{k+1}) ≤ 2 r e (k+1)² ‖f^k ψ‖²` and, if `‖ψ‖ = 1`,
`‖f ψ‖² ‖f^k ψ‖² ≤ ‖f^{k+1} ψ‖²`.

Together they bound the energy quotient of `f^{k+1} ψ` by `2 r e (k+1)² / ‖f ψ‖²`. The size of `Ω`
and the smallest value of `|ψ|` do not enter.

## Main definitions

* `LGT.Winding.flipForm`: the quadratic form above.

## Main results

* `LGT.Winding.flipForm_pow_succ_le`, `LGT.Winding.moment_mul_le`: the two estimates.
* `LGT.Winding.flipForm_le`, `LGT.Winding.flipForm_mul_le`: the form of one function and of a
  product of two.
-/

open Finset
open scoped InnerProductSpace

noncomputable section

namespace LGT.Winding

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/-- The form `∑_a ∑_x |ψ(x)| |ψ(τ_a x)| |f(τ_a x) - f(x)|²` of a function `f` on the
configurations, for the flips `τ_a`. -/
def flipForm (ψ : EuclideanSpace ℂ Ω) (τ : ι → Ω → Ω) (f : Ω → ℂ) : ℝ :=
  ∑ a, ∑ x, ‖ψ x‖ * ‖ψ (τ a x)‖ * ‖f (τ a x) - f x‖ ^ 2

variable {ψ : EuclideanSpace ℂ Ω} {τ : ι → Ω → Ω} {f g : Ω → ℂ} {r e : ℝ}

theorem flipForm_nonneg (ψ : EuclideanSpace ℂ Ω) (τ : ι → Ω → Ω) (f : Ω → ℂ) :
    0 ≤ flipForm ψ τ f := by unfold flipForm; positivity

/-- If `‖ψ‖ = 1`, `|ψ(τ_a x)| ≤ r |ψ(x)|` and `∑_a |f(τ_a x) - f(x)|² ≤ e` for all `a` and `x`,
then `flipForm ψ τ f ≤ r e`. -/
theorem flipForm_le (hn : ‖ψ‖ = 1) (hr : 0 ≤ r)
    (hratio : ∀ a x, ‖ψ (τ a x)‖ ≤ r * ‖ψ x‖)
    (he : ∀ x, ∑ a, ‖f (τ a x) - f x‖ ^ 2 ≤ e) : flipForm ψ τ f ≤ r * e := by
  rw [flipForm, sum_comm]
  calc
    _ ≤ ∑ x, r * ‖ψ x‖ ^ 2 * e := by
      refine sum_le_sum fun x _ ↦ le_trans ?_
        (mul_le_mul_of_nonneg_left (he x) (by positivity))
      rw [mul_sum]
      refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      calc
        _ ≤ ‖ψ x‖ * (r * ‖ψ x‖) := by gcongr; exact hratio _ _
        _ = _ := by ring
    _ = _ := by rw [← sum_mul, ← mul_sum, ← EuclideanSpace.norm_sq_eq, hn]; ring

/-- If in addition `|f| ≤ 1` and `|g| ≤ 1` and both satisfy the bound `e` on the squared changes,
then `flipForm ψ τ (f g) ≤ 4 r e`. -/
theorem flipForm_mul_le (hn : ‖ψ‖ = 1) (hr : 0 ≤ r)
    (hratio : ∀ a x, ‖ψ (τ a x)‖ ≤ r * ‖ψ x‖)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1)
    (hf' : ∀ x, ∑ a, ‖f (τ a x) - f x‖ ^ 2 ≤ e)
    (hg' : ∀ x, ∑ a, ‖g (τ a x) - g x‖ ^ 2 ≤ e) :
    flipForm ψ τ (f * g) ≤ r * (4 * e) := by
  refine flipForm_le hn hr hratio fun x ↦ ?_
  calc
    _ ≤ ∑ a, 2 * ‖f (τ a x) - f x‖ ^ 2 + ∑ a, 2 * ‖g (τ a x) - g x‖ ^ 2 := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun a _ ↦ ?_
      let y := τ a x
      have h : ‖(f * g) y - (f * g) x‖ ≤ ‖f y - f x‖ + ‖g y - g x‖ := calc
        _ = ‖(f y - f x) * g y + f x * (g y - g x)‖ := by simp only [Pi.mul_apply]; ring_nf
        _ ≤ _ := (norm_add_le _ _).trans (by
          rw [norm_mul, norm_mul]
          exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (hg y))
            (mul_le_of_le_one_left (norm_nonneg _) (hf x)))
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
        (by nlinarith [sq_nonneg (‖f y - f x‖ - ‖g y - g x‖)])
    _ ≤ _ := by rw [← mul_sum, ← mul_sum]; linarith [hf' x, hg' x]

/-- For complex numbers, `|z^{k+1} - w^{k+1}| ≤ (k+1) |z - w| max(|z|, |w|)^k`. -/
theorem norm_pow_sub_pow_le (z w : ℂ) (k : ℕ) :
    ‖z ^ (k + 1) - w ^ (k + 1)‖ ≤ (k + 1 : ℝ) * ‖z - w‖ * max ‖z‖ ‖w‖ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let m := max ‖z‖ ‖w‖
    calc
      _ = ‖(z ^ (k + 1) - w ^ (k + 1)) * z + w ^ (k + 1) * (z - w)‖ := by
        rw [pow_succ z (k + 1), pow_succ w (k + 1)]
        congr 1
        ring
      _ ≤ ‖z ^ (k + 1) - w ^ (k + 1)‖ * ‖z‖ + ‖w‖ ^ (k + 1) * ‖z - w‖ := by
        simpa only [norm_mul, norm_pow] using norm_add_le
          ((z ^ (k + 1) - w ^ (k + 1)) * z) (w ^ (k + 1) * (z - w))
      _ ≤ (k + 1 : ℝ) * ‖z - w‖ * m ^ k * m + m ^ (k + 1) * ‖z - w‖ := by
        have h₁ : ‖z‖ ≤ m := le_max_left _ _
        have h₂ : ‖w‖ ≤ m := le_max_right _ _
        have hm : 0 ≤ m := (norm_nonneg _).trans h₁
        gcongr
      _ = _ := by unfold m; push_cast; ring

private theorem flip_sum_le (hr : 0 ≤ r) (hratio : ∀ a x, ‖ψ (τ a x)‖ ≤ r * ‖ψ x‖)
    (he : ∀ x, ∑ a, ‖f (τ a x) - f x‖ ^ 2 ≤ e) (k : ℕ) :
    ∑ a, ∑ x, ‖ψ x‖ * ‖ψ (τ a x)‖ * ‖f (τ a x) - f x‖ ^ 2 * ‖f x‖ ^ (2 * k)
      ≤ r * e * ‖trial ψ (f ^ k)‖ ^ 2 := by
  rw [sum_comm, norm_trial_sq, mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  calc
    _ ≤ ∑ a, r * (‖ψ x‖ ^ 2 * ‖f x‖ ^ (2 * k)) * ‖f (τ a x) - f x‖ ^ 2 := by
      refine sum_le_sum fun a _ ↦ ?_
      calc
        _ ≤ ‖ψ x‖ * (r * ‖ψ x‖) * ‖f (τ a x) - f x‖ ^ 2 * ‖f x‖ ^ (2 * k) := by
          gcongr
          exact hratio _ _
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum, Pi.pow_apply, norm_pow]
      refine (mul_le_mul_of_nonneg_left (he x) (by positivity)).trans_eq ?_
      ring

/-- Let the `τ_a` be involutions with `|ψ(τ_a x)| ≤ r |ψ(x)|`, and let
`∑_a |f(τ_a x) - f(x)|² ≤ e` for all `x`. Then `flipForm ψ τ (f^{k+1}) ≤ 2 r e (k+1)² ‖f^k ψ‖²`. -/
theorem flipForm_pow_succ_le (ht : ∀ a, Function.Involutive (τ a))
    (hr : 0 ≤ r) (hratio : ∀ a x, ‖ψ (τ a x)‖ ≤ r * ‖ψ x‖)
    (he : ∀ x, ∑ a, ‖f (τ a x) - f x‖ ^ 2 ≤ e) (k : ℕ) :
    flipForm ψ τ (f ^ (k + 1)) ≤ 2 * r * e * (k + 1 : ℝ) ^ 2 * ‖trial ψ (f ^ k)‖ ^ 2 := by
  let G (a : ι) (x : Ω) :=
    ‖ψ x‖ * ‖ψ (τ a x)‖ * ‖f (τ a x) - f x‖ ^ 2 * ‖f x‖ ^ (2 * k)
  have heq (a) : ∑ x, G a (τ a x) = ∑ x, G a x :=
    Fintype.sum_bijective (τ a) (ht a).bijective _ _ (fun _ ↦ rfl)
  unfold flipForm
  calc
    _ ≤ (k + 1 : ℝ) ^ 2 * ∑ a, ((∑ x, G a (τ a x)) + ∑ x, G a x) := by
      rw [mul_sum]
      refine sum_le_sum fun a _ ↦ ?_
      rw [← sum_add_distrib, mul_sum]
      refine sum_le_sum fun x _ ↦ ?_
      simp only [Pi.pow_apply, G, ht a x, norm_sub_rev (f x) (f (τ a x))]
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_pow_sub_pow_le (f (τ a x)) (f x) k) 2
      refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ‖ψ x‖ * ‖ψ (τ a x)‖)).trans ?_
      rcases max_choice ‖f (τ a x)‖ ‖f x‖ with hr | hr
      · rw [hr, mul_add ((k + 1 : ℝ) ^ 2)]
        exact le_trans (le_of_eq (by ring)) (le_add_of_nonneg_right (by positivity))
      · rw [hr, mul_add ((k + 1 : ℝ) ^ 2)]
        exact le_trans (le_of_eq (by ring)) (le_add_of_nonneg_left (by positivity))
    _ ≤ _ := by
      simp only [heq, sum_add_distrib]
      have h : (∑ a, ∑ x, G a x) ≤ r * e * ‖trial ψ (f ^ k)‖ ^ 2 :=
        flip_sum_le hr hratio he k
      exact (mul_le_mul_of_nonneg_left (add_le_add h h) (sq_nonneg (k + 1 : ℝ))).trans_eq (by ring)


/-- For a unit vector `ψ`, `‖f ψ‖² ‖f^k ψ‖² ≤ ‖f^{k+1} ψ‖²`: under the probability `|ψ|²`, the
functions `|f|²` and `|f|^{2k}` are positively correlated. -/
theorem moment_mul_le (hn : ‖ψ‖ = 1) (f : Ω → ℂ) (k : ℕ) :
    ‖trial ψ f‖ ^ 2 * ‖trial ψ (f ^ k)‖ ^ 2 ≤ ‖trial ψ (f ^ (k + 1))‖ ^ 2 := by
  let m := ‖trial ψ f‖ ^ 2
  have hm : 0 ≤ m := sq_nonneg _
  have h (x : Ω) : 0 ≤ (‖f x‖ ^ 2 - m) * ((‖f x‖ ^ 2) ^ k - m ^ k) := by
    rcases le_total m (‖f x‖ ^ 2) with h | h
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hm h k))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (pow_le_pow_left₀ (sq_nonneg _) h k))
  have hs : ∑ x, ‖ψ x‖ ^ 2 * m = ∑ x, ‖ψ x‖ ^ 2 * ‖f x‖ ^ 2 := by
    rw [← sum_mul, ← EuclideanSpace.norm_sq_eq, hn, ← norm_trial_sq, one_pow, one_mul]
  have hzero : (∑ x, ‖ψ x‖ ^ 2 * ‖f x‖ ^ 2 * m ^ k) =
      ∑ x, ‖ψ x‖ ^ 2 * m * m ^ k := by rw [← sum_mul, ← sum_mul, hs]
  apply le_of_add_le_add_right (a := ∑ x, ‖ψ x‖ ^ 2 * m * m ^ k)
  conv_lhs => rhs; rw [← hzero]
  change m * _ + _ ≤ _ + _
  rw [norm_trial_sq, norm_trial_sq, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  simp only [Pi.pow_apply, norm_pow]
  linear_combination mul_nonneg (sq_nonneg ‖ψ x‖) (h x)

/-- If `‖ψ‖ = 1` and `f ψ ≠ 0`, then `f^k ψ ≠ 0` for every `k`. -/
theorem trial_pow_pos (hn : ‖ψ‖ = 1) (hf : 0 < ‖trial ψ f‖ ^ 2) (k : ℕ) :
    0 < ‖trial ψ (f ^ k)‖ ^ 2 := by
  induction k with
  | zero =>
    rw [norm_trial_sq]
    simp only [pow_zero, Pi.one_apply, norm_one, one_pow, mul_one]
    rw [← EuclideanSpace.norm_sq_eq, hn]
    norm_num
  | succ k ih => exact (mul_pos hf ih).trans_le (moment_mul_le hn _ _)

end LGT.Winding
