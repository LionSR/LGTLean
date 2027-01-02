/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Criterion
import LGTLean.Examples.IsingLowSpectrum

/-!
# A bound on the trace of the imaginary-time evolution under the finite criterion

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue.

Discretize imaginary time with step `1/(m+1)`. This gives a classical Ising model on a box
`(ℤ/L)² × ℤ/N`, with bond parameter `τ = tanh (a/(m+1))` on spatial bonds and `w = exp (−2b/(m+1))`
(`stepTime b m`) on temporal bonds, where `b = −2β` and `β < 0` is the magnetic coupling of the dual
gauge theory. For a set `S` of vertices and `x ∈ S`, the exit weight `exitWeight _ _ S x` is the
sum, over the bonds `e` leaving `S`, of the parameter of `e` times the correlation of the spins at
`x` and at the end of `e` in `S`, in the model restricted to `S`. The finite criterion
`HasFiniteCriterion a β` says that for some fixed box sizes and infinitely many `m` there are a set
`S`, disjoint from the coordinate planes through the origin (`walls`), and `x ∈ S` with exit weight
at most `1/2`. `CriterionAt L R a β` is this condition for a box of spatial width `L` and temporal
length `R`.

If it holds, then for all integers `n ≥ 1` and `T ≥ 2n (R + 1)` the eigenvalues `E_i` of `M`, with
upper bound `Λ`, satisfy `∑_i e^{T E_i} ≤ exp (L² (e^{−2bT} + 2aT 2^{−n}) + T Λ)`, where `b = −2β`.
The factor `2^{−n}` comes from applying the exit estimate `n` times along a path that winds around
the time direction. The bound refers to one torus and contains `R` explicitly, so `R` may depend on
`L`.

## Main results

* `LGT.Ising.Boundary.CriterionAt.trace_le`: the bound on the trace.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement TraceSpectrum

variable {L R T n : ℕ} [NeZero L] [NeZero R] [NeZero T]
  {a β : ℝ}

local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a (-(2 * β))

/-- Let `a ≥ 0`, `b = −2β > 0`, and suppose that the criterion holds for the box of width `L` and
temporal length `R`. If all eigenvalues of `M` are at most `Λ`, then for integers `n ≥ 1` and
`T ≥ 2n (R + 1)` one has `tr e^{T M} ≤ exp (L² (e^{−2bT} + 2aT 2^{−n}) + T Λ)`. -/
theorem CriterionAt.trace_le (h : CriterionAt L R a β) (ha : 0 ≤ a) (hβ : β < 0)
    (hn : 0 < n) (hT : 2 * n * (R + 1) ≤ T) {Λ : ℝ}
    (hΛ : ∀ i, (𝕄).eigenvalues i ≤ Λ) :
    let b := -(2 * β)
    ∑ i, Real.exp (T * (𝕄).eigenvalues i) ≤ Real.exp
      (L ^ 2 * (Real.exp (-(2 * b * T)) + 2 * a * T * (1 / 2) ^ n) + T * Λ) := by
  intro b
  have hb : 0 < b := by unfold b; linarith
  refine sum_exp_le_of_pow_le (Nat.cast_nonneg T) hΛ fun q hq ↦ ?_
  have : NeZero q := ⟨hq.ne'⟩
  rw [← twistedTrace_eq_sum, ← Nat.cast_mul, ← twistedTrace_eq_sum]
  unfold CriterionAt at h
  refine le_of_tendsto_of_tendsto_of_frequently
    ((tendsto_stepTrace (fun _ ↦ 1) a b T).pow q)
    ((tendsto_stepTrace (fun _ ↦ 1) a b (q * T)).const_mul _) (h.mono fun m hm ↦ ?_)
  obtain ⟨U, hU, x, hx, he⟩ := hm
  rw [stepPlane_eq] at he
  let k := a / (m + 1)
  have ht : 2 * (n * (R * (m + 1) + 1)) ≤ T * (m + 1) := by
    have hu := Nat.mul_le_mul_right (m + 1) hT
    linarith only [hu, Nat.zero_le (n * m)]
  have hu := circleSum_pow_le (l := L) (N := T * (m + 1)) (N' := q * T * (m + 1))
    (M := sides L (R * (m + 1))) (stepTime_pos b m).le (stepTime_lt_one hb m)
    (K := k) (by unfold k; positivity) (q := q) (by ring) hq (fun i ↦ by
      cases i with
      | none =>
        have : R ≤ T := (show R ≤ 2 * n * (R + 1) by nlinarith).trans hT
        exact Nat.mul_le_mul_right _ this
      | some _ => exact le_rfl) hU hx he n ht
      (le_trans (Nat.mul_le_mul_left 2
        (show 1 ≤ n * (R * (m + 1) + 1) from Nat.mul_pos hn (Nat.succ_pos _))) ht)
  have hw : stepTime b m ^ (T * (m + 1)) = Real.exp (-(2 * b * T)) := by
    rw [stepTime, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  have hk : ((T * (m + 1) : ℕ) : ℝ) * k = a * T := by
    unfold k
    push_cast
    field_simp
  rw [hw, mul_assoc (2 * (L : ℝ) ^ 2), hk] at hu
  simp only [stepTrace, signedCircleSum_one, mul_pow, ← pow_mul,
    show T * (m + 1) * q = q * T * (m + 1) by ring]
  refine (mul_le_mul_of_nonneg_left hu (pow_nonneg (stepFactor_pos (l := L) k).le _)).trans_eq ?_
  have hc : (L : ℝ) ^ 2 * Real.exp (-(2 * b * T)) + 2 * L ^ 2 * (a * T) * (1 / 2) ^ n =
      L ^ 2 * (Real.exp (-(2 * b * T)) + 2 * a * T * (1 / 2) ^ n) := by ring
  rw [hc, mul_left_comm]

end LGT.Ising.Boundary
