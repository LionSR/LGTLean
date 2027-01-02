/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.CriterionTrace
import LGTLean.Examples.IsingCriticalFlux

/-!
# A spectral gap from the finite criterion on one torus

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue.

The finite criterion `HasFiniteCriterion a β`, with `b = −2β`, is a condition on the classical Ising
model on a space-time box that approximates the imaginary-time evolution with time step `1/(m+1)`:
for some fixed box sizes and infinitely many `m`, some set of vertices has a point whose
correlations to the boundary of the set, weighted with the parameters of the bonds leaving the set,
add up to at most `1/2`. It implies exponential decay of correlations. `CriterionAt L R a β` is this
condition for a box of spatial width `L` and temporal length `R`.

If it holds, then the largest eigenvalue of `M` is simple and all others lie below it by at least
`min (b, log 2 / (4 (R + 1)))`, where `b = −2β`. In the bound
`tr e^{T M} ≤ exp (L² (e^{−2bT} + 2aT 2^{−n}) + T Λ)` with `T = 2n (R + 1)` one lets `n` grow until
the error is smaller than `e^{−dT}`; this excludes a second eigenvalue above `Λ − d`. The factors
`L²` and `aT` do not enter the gap.

## Main results

* `LGT.Ising.Boundary.CriterionAt.gap`: the gap below the largest eigenvalue.
* `LGT.Ising.Boundary.hasEvenGap_of_full`: a gap for all states implies one for the even states.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement TraceSpectrum

variable {a b d : ℝ} {L R : ℕ} [NeZero L] [NeZero R]

omit [NeZero R] in
private theorem trace_error (ha : 0 ≤ a) (hd : 0 < d) (hb : d ≤ b)
    (hr : 4 * d * (R + 1) ≤ Real.log 2) (L : ℕ) [NeZero L] :
    ∃ n : ℕ, 0 < n ∧ let T : ℝ := ((2 * n * (R + 1) : ℕ) : ℝ)
      Real.exp (L ^ 2 * (Real.exp (-(2 * b * T)) + 2 * a * T * (1 / 2) ^ n)) - 1 ≤
        Real.exp (-(d * T)) := by
  let c : ℝ := 2 * L ^ 2 * (1 + 2 * a)
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hc : 0 < c := by unfold c; positivity
  have ht : Tendsto (fun n : ℕ ↦ 2 * n * (R + 1)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ show n ≤ 2 * n * (R + 1) by nlinarith) tendsto_id
  obtain ⟨n, hs, hn⟩ := ((ht.eventually (eventually_pow_mul_exp_lt 1 hd
    (show 0 < 1 / c by positivity))).and (eventually_gt_atTop 0)).exists
  refine ⟨n, hn, ?_⟩
  let T : ℝ := ((2 * n * (R + 1) : ℕ) : ℝ)
  have hT : 1 ≤ T := by
    have hu : 1 ≤ 2 * n * (R + 1) := by nlinarith
    unfold T
    exact_mod_cast hu
  let δ : ℝ := L ^ 2 * (Real.exp (-(2 * b * T)) + 2 * a * T * (1 / 2) ^ n)
  let η := Real.exp (-(d * T))
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hη : 0 < η := Real.exp_pos _
  have hη₁ : η ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hd.le hT₀])
  have hs' : c * (T * η) ≤ 1 := by
    rw [pow_one] at hs
    exact (mul_comm _ _).trans_le ((lt_div_iff₀ hc).mp hs).le
  have h₂ : η ^ 2 = Real.exp (-(2 * d * T)) := by
    unfold η
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h₃ : (1 / 2 : ℝ) ^ n ≤ η ^ 2 := by
    rw [h₂, one_div, inv_pow, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_natCast_mul,
      ← Real.exp_neg, Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    unfold T
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n)]
  have h₄ : Real.exp (-(2 * b * T)) ≤ η ^ 2 := by
    rw [h₂, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hb hT₀]
  have h₅ : 2 * δ ≤ η := by
    calc 2 * δ ≤ 2 * (L ^ 2 * (T * η ^ 2 + 2 * a * T * η ^ 2)) := by
          unfold δ
          have h₆ := h₄.trans (le_mul_of_one_le_left (sq_nonneg η) hT)
          gcongr
      _ = c * (T * η) * η := by unfold c; ring
      _ ≤ η := mul_le_of_le_one_left hη.le hs'
  have h₆ : Real.exp δ * Real.exp (-δ) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h₇ := Real.add_one_le_exp (-δ)
  have h₈ : 0 ≤ δ := by unfold δ; positivity
  change Real.exp δ - 1 ≤ η
  nlinarith [Real.exp_pos δ]

variable {β : ℝ}

local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

/-- If all eigenvalues of `M` other than the largest one, `Λ`, are at most `Λ − d`, then
`HasEvenGap L a b d` holds: the quadratic form of `M` is at most `Λ − d` on normalized functions
that are even under the flip of all spins and orthogonal to the ground state. -/
theorem hasEvenGap_of_full (h : ∀ i, (∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i) →
    ∀ j, j ≠ i → (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i - d) : HasEvenGap L a b d := by
  intro i hi f _ hf
  let M := isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
  rw [FieldResponse.form, M.sum_mul_mulVec, M.sum_sq, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  by_cases hj : j = i
  · subst j
    rw [hf]
    simp
  exact mul_le_mul_of_nonneg_right (h i hi j hj) (sq_nonneg _)

local notation "ℍ" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a (-(2 * β))

/-- **Gap from the criterion.** Let `a ≥ 0`, `b = −2β > 0`, and suppose that the criterion holds for
the box of width `L` and temporal length `R`. If `0 < d ≤ b` and `4d (R + 1) ≤ log 2`, then every
eigenvalue of `M` other than the largest one, `Λ`, is at most `Λ − d`. -/
theorem CriterionAt.gap (h : CriterionAt L R a β) (ha : 0 ≤ a) (hβ : β < 0)
    (hd : 0 < d) (hb : d ≤ -(2 * β)) (hr : 4 * d * (R + 1) ≤ Real.log 2) :
    ∀ i, (∀ j, (ℍ).eigenvalues j ≤ (ℍ).eigenvalues i) →
      ∀ j, j ≠ i → (ℍ).eigenvalues j ≤ (ℍ).eigenvalues i - d := by
  intro i hi
  obtain ⟨n, hn, he⟩ := trace_error ha hd hb hr L
  let T := 2 * n * (R + 1)
  have ht : 0 < T := by unfold T; positivity
  have : NeZero T := ⟨ht.ne'⟩
  have hu := h.trace_le (T := T) ha hβ hn le_rfl hi
  obtain ⟨k, _, hk⟩ := exists_top_of_trace_le (g := d) (Nat.cast_pos.mpr ht) hu
    (Δ := 0) ⟨i, by simp⟩ (by simpa only [zero_mul, neg_zero, Real.exp_zero] using he)
  have hik : i = k := by
    by_contra hn
    linarith only [hk i hn, hd]
  subst k
  exact hk

end LGT.Ising.Boundary
