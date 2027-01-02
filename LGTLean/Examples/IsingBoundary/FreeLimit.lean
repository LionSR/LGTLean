/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.FreePower
import LGTLean.Examples.IsingBoundary.Ground

/-!
# Passing a lower bound at the free face to the quantum ground state

Insert the ground vector at the opposite end before taking the mesh
limit. Its spin amplitudes are nonnegative after normalization.
The inserted vector is an eigenvector of the limiting semigroup.
This avoids taking any long-time limit or assuming a rate of convergence.
-/

open Matrix Finset Filter
open scoped Topology Matrix.Norms.Operator

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

theorem exp_action {Y : Type*} [Fintype Y] [DecidableEq Y]
    {A : Matrix Y Y ℝ} (h : A.IsHermitian) (t : ℝ) (i : Y) :
    NormedSpace.exp (t • A) *ᵥ h.eigenfunction i =
      Real.exp (t * h.eigenvalues i) • h.eigenfunction i := by
  funext x
  simp only [mulVec, dotProduct, h.exp_smul_apply, sum_mul, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]
  have he (j) : (∑ y, Real.exp (t * h.eigenvalues j) *
      (h.eigenfunction j x * h.eigenfunction j y) * h.eigenfunction i y) =
      Real.exp (t * h.eigenvalues j) * h.eigenfunction j x * if j = i then 1 else 0 := by
    rw [← h.sum_eigenfunction_mul j i, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  simp [he]

variable {L : ℕ} [NeZero L] {a b : ℝ}
local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕁" => (Fin 2 → ZMod L) → ZMod 2
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

private theorem transfer_limit (T : ℕ) {i : 𝕌} {r : ℝ}
    (z : 𝕁) :
    let f := r • (𝕄).eigenfunction i
    Tendsto (fun m ↦ amplitude (stepMatrix L a b m ^ (T * (m + 1)) *ᵥ f) z) atTop
      (𝓝 (Real.exp ((T : ℝ) * (𝕄).eigenvalues i) * amplitude f z)) := by
  intro f
  have hc : Continuous (fun X : Matrix (𝕌) (𝕌) ℝ ↦ amplitude (X *ᵥ f) z) := by
    simp only [amplitude_apply, mulVec, dotProduct]
    fun_prop
  have hl := ((tendsto_stepMatrix (l := L) a b).pow T)
  rw [exp_pow] at hl
  have he : NormedSpace.exp ((T : ℝ) • periodicMatrix L a b) *ᵥ f =
      Real.exp ((T : ℝ) * (𝕄).eigenvalues i) • f := by
    unfold f
    rw [Matrix.mulVec_smul, exp_action (𝕄), smul_comm]
  have hu := (hc.tendsto _).comp hl
  rw [he, map_smul, Pi.smul_apply, smul_eq_mul] at hu
  exact hu.congr fun m ↦ by simp only [Function.comp_apply, ← pow_mul, Nat.mul_comm (m + 1) T]

theorem free_end_eventually_lt (ha : 0 < a) (hb : 0 < b)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (T : ℕ) [NeZero T] (p : 𝕍) {c : ℝ}
    (h : boundaryAmplitude ((𝕄).eigenfunction i) (pairCharge 0 p) < c) :
    ∀ᶠ m : ℕ in atTop, faceResponse L (T * (m + 1)) (stepTime b m)
      (Real.tanh (a / (m + 1))) 0 p < c := by
  let r := (amplitude ((𝕄).eigenfunction i) 0)⁻¹
  let f := r • (𝕄).eigenfunction i
  have hf : amplitude f = boundaryAmplitude ((𝕄).eigenfunction i) := by
    unfold f
    rw [map_smul]
    exact funext fun _ ↦ (div_eq_inv_mul _ _).symm
  have hh : IsMoment (amplitude f) := hf.symm ▸ (ground_moment ha hb hi).2
  have h₀ := transfer_limit (a := a) (b := b) T (i := i) (r := r) 0
  have h₁ := transfer_limit (a := a) (b := b) T (i := i) (r := r) (pairCharge 0 p)
  change Tendsto (fun m ↦ amplitude (stepMatrix L a b m ^ (T * (m + 1)) *ᵥ f) 0) atTop
    (𝓝 (Real.exp ((T : ℝ) * (𝕄).eigenvalues i) * amplitude f 0)) at h₀
  rw [hh.zero, mul_one] at h₀
  have hc := h₁.eventually_lt (h₀.const_mul c) (by
    change Real.exp _ * amplitude f _ < _
    rw [hf, mul_comm c]
    exact mul_lt_mul_of_pos_left h (Real.exp_pos _))
  filter_upwards [hc, h₀.eventually_const_lt (Real.exp_pos _)] with m hm hm'
  exact lt_of_mul_lt_mul_right
    ((free_end_le ha.le hb m (N := T * (m + 1)) hh.nonneg p).trans_lt hm) hm'.le

end LGT.Ising.Boundary
