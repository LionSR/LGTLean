/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Transport

/-!
# Trading error for distance to the winding cuts

An error tolerance `ε` needs a buffer growing like `log(L / ε)^(1/α)`. Thus the protected
square can occupy nearly the entire torus for inverse-polynomial errors. If any fixed
fraction of the side length is left free, the error is stretched exponential in `L`.
All statements concern scalar compression in operator norm, uniformly on the low space.
-/

open ManyBody.SpectralFlow Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type*} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))} {A c α ε η : ℝ}

/-- Width of the buffer on each side for a prescribed compression error. -/
def requiredBuffer (A c α ε : ℝ) (L : ℕ) : ℕ :=
  ⌈(max 0 (Real.log (A * L / ε)) / c) ^ α⁻¹⌉₊

/-- Inverting the finite-size estimate. -/
theorem error_le_iff_log (hA : 0 < A) (hε : 0 < ε) (L : ℕ) [NeZero L] (u : ℝ) :
    A * L * Real.exp (-u) ≤ ε ↔ Real.log (A * L / ε) ≤ u := by
  have hL : 0 < L := NeZero.pos L
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm ε,
    ← div_le_iff₀ hε, Real.log_le_iff_le_exp (by positivity)]

theorem requiredBuffer_le_iff (hA : 0 < A) (hc : 0 < c) (hα : 0 < α) (hε : 0 < ε)
    (L : ℕ) [NeZero L] (r : ℕ) :
    requiredBuffer A c α ε L ≤ r ↔ A * L * Real.exp (-(c * (r : ℝ) ^ α)) ≤ ε := by
  have hmax : 0 ≤ max 0 (Real.log (A * L / ε)) / c := div_nonneg (le_max_left ..) hc.le
  rw [requiredBuffer, Nat.ceil_le, ← Real.rpow_le_rpow_iff (by positivity)
    (Nat.cast_nonneg _) hα, Real.rpow_inv_rpow hmax hα.ne', div_le_iff₀ hc,
    mul_comm _ c, max_le_iff, and_iff_right (by positivity), error_le_iff_log hA hε]

/-- The bound at proportional distance from the cuts. -/
def squareRate (c α η : ℝ) : ℝ := c * (η / 4) ^ α / 2

theorem squareRate_pos (hc : 0 < c) (α : ℝ) (hη : 0 < η) : 0 < squareRate c α η := by
  unfold squareRate
  positivity

/-- The radius-independent prefactor after absorbing the length of the cuts. -/
def squarePrefactor (A c α η : ℝ) : ℝ :=
  A * (Real.stretchedPolynomialBound (squareRate c α η) α 1 + 1)

theorem squarePrefactor_pos (hA : 0 < A) (c α η : ℝ) : 0 < squarePrefactor A c α η := by
  unfold squarePrefactor
  have := Real.stretchedPolynomialBound_nonneg (squareRate c α η) α 1
  positivity

private theorem square_error_le (hA : 0 < A) (hc : 0 < c) (hα : 0 < α) (hη : 0 < η)
    {L r : ℕ} (hr : η / 4 * L ≤ (r : ℝ)) :
    A * L * Real.exp (-(c * (r : ℝ) ^ α)) ≤
      squarePrefactor A c α η * Real.exp (-(squareRate c α η * (L : ℝ) ^ α)) := by
  let u := squareRate c α η * (L : ℝ) ^ α
  have h1 : u + u ≤ c * (r : ℝ) ^ α := by
    have h := Real.rpow_le_rpow (by positivity) hr hα.le
    rw [Real.mul_rpow (by positivity) (by positivity)] at h
    unfold u squareRate
    linarith [mul_le_mul_of_nonneg_left h hc.le]
  have h2 : (L : ℝ) * Real.exp (-u) ≤
      Real.stretchedPolynomialBound (squareRate c α η) α 1 + 1 := by
    have h := Real.one_add_pow_mul_exp_neg_rpow_le (squareRate_pos hc α hη) hα 1
      (Nat.cast_nonneg L)
    rw [pow_one] at h
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.exp_pos _).le).trans (h.trans (le_add_of_nonneg_right zero_le_one))
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h1))
    (by positivity : 0 ≤ A * L)).trans ?_
  rw [neg_add, Real.exp_add, squarePrefactor]
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hA.le) (Real.exp_pos (-u)).le
    using 1
  ring

/-- A useful uniform threshold for any polynomial times a stretched exponential. -/
theorem eventually_stretched_small (A : ℝ) (hc : 0 < c) (hα : 0 < α) (k : ℕ)
    (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, A * ((1 + (L : ℝ)) ^ k * Real.exp (-(c * (L : ℝ) ^ α))) ≤ ε := by
  have h := (Real.summable_nat_pow_mul_exp_neg_mul_rpow k hc hα).tendsto_atTop_zero.const_mul A
  rw [mul_zero] at h
  simpa only [neg_mul] using h.eventually_le_const hε

namespace HasBufferedOrder

theorem square (h : HasBufferedOrder W A c α)
    (v : ZMod L × ZMod L) {r k : ℕ} (hk : 2 * r + k + 2 ≤ L)
    {R : Finset (TorusLink L L)}
    (hR : ∀ e ∈ R, ∃ i j : ℕ, i ≤ k ∧ j ≤ k ∧ e.1 = (v.1 + (i : ZMod L), v.2 + (j : ZMod L)))
    {O : LinkMatrix G L} (hO : O ∈ (linkNet G L).region R) :
    ScalarCompression W O (A * L * Real.exp (-(c * (r : ℝ) ^ α)) * ‖O‖) := by
  obtain ⟨z, hz⟩ := exists_clearance_of_square v hk
  exact h z r R (fun e he ↦ hz e (hR e he)) O hO

/-- **Almost full squares at prescribed error.** To test a square spanning `k` steps,
reserve the explicit logarithmic-power buffer on both sides. -/
theorem tolerance (h : HasBufferedOrder W A c α) (hA : 0 < A) (hc : 0 < c) (hα : 0 < α)
    (hε : 0 < ε) (v : ZMod L × ZMod L) {k : ℕ}
    (hk : 2 * requiredBuffer A c α ε L + k + 2 ≤ L)
    {R : Finset (TorusLink L L)}
    (hR : ∀ e ∈ R, ∃ i j : ℕ, i ≤ k ∧ j ≤ k ∧ e.1 = (v.1 + (i : ZMod L), v.2 + (j : ZMod L)))
    {O : LinkMatrix G L} (hO : O ∈ (linkNet G L).region R) :
    ScalarCompression W O (ε * ‖O‖) :=
  (h.square v hk hR hO).mono (mul_le_mul_of_nonneg_right
    ((requiredBuffer_le_iff hA hc hα hε L _).1 le_rfl) (norm_nonneg _))

/-- **Every fixed fraction below one of the side length.** The constants do not depend on
the square, the lattice size or the operator. -/
theorem macroscopic (h : HasBufferedOrder W A c α) (hA : 0 < A) (hc : 0 < c)
    (hα : 0 < α) (hη : 0 < η) (hL : 8 ≤ η * L) (v : ZMod L × ZMod L) {k : ℕ}
    (hk : (k : ℝ) + η * L ≤ L) {R : Finset (TorusLink L L)}
    (hR : ∀ e ∈ R, ∃ i j : ℕ, i ≤ k ∧ j ≤ k ∧ e.1 = (v.1 + (i : ZMod L), v.2 + (j : ZMod L)))
    {O : LinkMatrix G L} (hO : O ∈ (linkNet G L).region R) :
    ScalarCompression W O
      (squarePrefactor A c α η * Real.exp (-(squareRate c α η * (L : ℝ) ^ α)) * ‖O‖) := by
  let r := (L - k - 2) / 2
  have h1 : k + 8 ≤ L := by exact_mod_cast (show (k : ℝ) + 8 ≤ L by linarith)
  have h2 : (L : ℝ) ≤ 2 * r + k + 4 := by exact_mod_cast (show L ≤ 2 * r + k + 4 by omega)
  have hr : η / 4 * L ≤ (r : ℝ) := by linarith
  exact (h.square v (r := r) (k := k) (by omega) hR hO).mono
    (mul_le_mul_of_nonneg_right (square_error_le hA hc hα hη hr) (norm_nonneg _))

end HasBufferedOrder

end LGT.AbelianFields

end
