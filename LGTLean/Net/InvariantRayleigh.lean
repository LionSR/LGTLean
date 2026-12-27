/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The lowest energy is that of the invariant functions

Let `(N f)(x) = Σ_i c_i(x) f(σ_i x)` on the functions of a finite set `X`, with `c_i ≥ 0`, commute
with permutations `act k` of `X`, `k ∈ K`. For a function `f` let `F(x)` be the root of the mean of
`|f(act k x)|²` over `k`. Then `Σ F² = Σ |f|²`, and

`Re ⟨f, N f⟩ ≤ ⟨F, N F⟩`  (`ManyBody.re_sum_le_sum_orbitMean`).

So if the permutations are a group, for which `F` is invariant
(`ManyBody.orbitMean_act`), the largest value of `⟨f, N f⟩ / ⟨f, f⟩` is reached on the invariant
functions. For a Hamiltonian `E - N` no charge has a lower energy than the vacuum.

This file mentions no gauge theory and belongs in QICLean.
-/

open Finset

noncomputable section

namespace ManyBody

variable {X K I : Type*} [Fintype X] [Fintype K] [Fintype I]

/-- The root of the mean of `|f|²` over an orbit. -/
def orbitMean (act : K → X → X) (f : X → ℂ) (x : X) : ℝ :=
  √((Fintype.card K : ℝ)⁻¹ * ∑ k, ‖f (act k x)‖ ^ 2)

variable {act : K → X → X} (f : X → ℂ)

omit [Fintype X] in
theorem orbitMean_nonneg (x : X) : 0 ≤ orbitMean act f x := Real.sqrt_nonneg _

omit [Fintype X] in
theorem orbitMean_sq (x : X) :
    orbitMean act f x ^ 2 = (Fintype.card K : ℝ)⁻¹ * ∑ k, ‖f (act k x)‖ ^ 2 :=
  Real.sq_sqrt (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (sum_nonneg fun _ _ ↦ sq_nonneg _))

omit [Fintype X] in
/-- The mean is constant on the orbits of a group. -/
theorem orbitMean_act {k : K} {m : K ≃ K} (h : ∀ j x, act j (act k x) = act (m j) x) (x : X) :
    orbitMean act f (act k x) = orbitMean act f x := by
  unfold orbitMean
  simp only [h]
  rw [Equiv.sum_comp m fun j ↦ ‖f (act j x)‖ ^ 2]

variable [Nonempty K]

theorem sum_orbitMean_sq (hact : ∀ k, Function.Bijective (act k)) :
    ∑ x, orbitMean act f x ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
  have hK : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [orbitMean_sq]
  have h1 : ∀ k, ∑ x, ‖f (act k x)‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := fun k ↦
    Equiv.sum_comp (Equiv.ofBijective _ (hact k)) fun x ↦ ‖f x‖ ^ 2
  rw [← mul_sum, sum_comm, sum_congr rfl fun k _ ↦ h1 k, sum_const, card_univ,
    nsmul_eq_mul, inv_mul_cancel_left₀ hK]

/-- **The quadratic form is larger for the mean over the orbits.** -/
theorem re_sum_le_sum_orbitMean (hact : ∀ k, Function.Bijective (act k)) {c : I → X → ℝ}
    {σ : I → X → X} (hc : ∀ i x, 0 ≤ c i x) (hcK : ∀ k i x, c i (act k x) = c i x)
    (hσ : ∀ k i x, σ i (act k x) = act k (σ i x)) :
    (∑ x, (starRingEnd ℂ) (f x) * ∑ i, (c i x : ℂ) * f (σ i x)).re ≤
      ∑ x, orbitMean act f x * ∑ i, c i x * orbitMean act f (σ i x) := by
  have hK : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  set Q : ℝ := ∑ x, ∑ i, c i x * (‖f x‖ * ‖f (σ i x)‖) with hQ
  have h1 : (∑ x, (starRingEnd ℂ) (f x) * ∑ i, (c i x : ℂ) * f (σ i x)).re ≤ Q := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun x _ ↦ ?_))
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ le_of_eq ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hc i x)]
    ring
  have h2 : ∀ k, Q = ∑ x, ∑ i, c i x * (‖f (act k x)‖ * ‖f (act k (σ i x))‖) := fun k ↦ by
    rw [hQ, ← Equiv.sum_comp (Equiv.ofBijective _ (hact k))]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun i _ ↦ ?_
    rw [Equiv.ofBijective_apply, hcK, hσ]
  have h3 : Q = ∑ x, ∑ i, c i x *
      ((Fintype.card K : ℝ)⁻¹ * ∑ k, ‖f (act k x)‖ * ‖f (act k (σ i x))‖) := by
    have h4 : Q = (Fintype.card K : ℝ)⁻¹ * ∑ _k : K, Q := by
      rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hK.ne']
    rw [h4, sum_congr rfl fun k _ ↦ h2 k, sum_comm, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sum]
    ring
  refine h1.trans ?_
  rw [h3]
  refine sum_le_sum fun x _ ↦ ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_left_comm (orbitMean act f x)]
  refine mul_le_mul_of_nonneg_left ?_ (hc i x)
  have h5 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun k ↦ ‖f (act k x)‖) fun k ↦
    ‖f (act k (σ i x))‖
  rw [orbitMean, orbitMean, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]
  exact mul_le_mul_of_nonneg_left h5 (by positivity)

end ManyBody

end
