/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.AdaptiveCost
import LGTLean.Net.SpectralFlow.AdaptiveBuffer

/-!
# Almost exponential local indistinguishability up to macroscopic scales

In any square spanning `k` steps in each coordinate with `k + η L ≤ L` for fixed
`η > 0`, the compression error is at most `‖O‖ C exp(-c L / (1 + log(1+L)))`. There is no
area cost. The same estimate holds for the entire low subspace in operator norm.
A second estimate covers scattered errors and has no volume prefactor.
-/

open ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type*} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))} {g s M η ε : ℝ}
  {R : Finset (TorusLink L L)} {r k : ℕ} {O : LinkMatrix G L}

/-- Width on each side for a prescribed error, shared by detection and readout. -/
def flowBuffer (s M ε : ℝ) (L : ℕ) : ℕ :=
  adaptiveBuffer (flowAmplitude s M * L) (flowRate s M) ε

theorem flowBuffer_pos (s M ε : ℝ) (L : ℕ) : 1 ≤ flowBuffer s M ε L := adaptiveBuffer_pos ..

theorem flowBuffer_spec (hs : 0 < s) (hM : 0 ≤ M) (hε : 0 < ε)
    (hr : flowBuffer s M ε L ≤ r) : L * flowError s M r ≤ ε := by
  have hL : 0 < L := NeZero.pos L
  have h := flowAmplitude_pos s M
  rw [flowError, ← mul_assoc, mul_comm (L : ℝ)]
  exact adaptiveBuffer_spec (by positivity) (flowRate_pos hs hM) hε hr

/-- Prefactor and rate for squares separated from the full side length by a fraction `η`. -/
def regionCost (s M η : ℝ) := flowAmplitude s M * volumeCost (flowRate s M * (η / 4)) 1

def regionRate (s M η : ℝ) := flowRate s M * (η / 4) / 2

theorem regionCost_pos (s M η : ℝ) : 0 < regionCost s M η :=
  mul_pos (flowAmplitude_pos ..) (volumeCost_pos ..)

theorem regionRate_pos (hs : 0 < s) (hM : 0 ≤ M) (hη : 0 < η) : 0 < regionRate s M η :=
  half_pos (mul_pos (flowRate_pos hs hM) (by positivity))

omit [NeZero L] in
private theorem region_le (hs : 0 < s) (hM : 0 ≤ M) (hη : 0 < η) (hη' : η ≤ 1)
    (hr : η / 4 * L ≤ (r : ℝ)) :
    L * flowError s M r ≤ regionCost s M η * Real.exp (-(regionRate s M η * nearLinear L)) := by
  have hc := flowRate_pos hs hM
  have h1 := (mul_nearLinear_le (Nat.cast_nonneg L) (by positivity : 0 ≤ η / 4)
    (by linarith)).trans (nearLinear_mono (by positivity) hr)
  have h2 := absorb_volume (mul_pos hc (by positivity : 0 < η / 4)) 1 (Nat.cast_nonneg L)
  rw [pow_one] at h2
  rw [flowError, mul_left_comm, regionCost, regionRate, mul_assoc (flowAmplitude ..)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h2) (flowAmplitude_pos ..).le
  rw [mul_assoc (flowRate ..) (η / 4)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (neg_le_neg (mul_le_mul_of_nonneg_left h1 hc.le))) (Nat.cast_nonneg _)

namespace HasUniformCodeBounds

theorem scale_pos (h : HasUniformCodeBounds W g M) : 0 < g / 4 := by
  have := h.gap_pos
  positivity

/-- Any region with a cleared cross, including regions occupying almost the whole torus. -/
theorem buffered (h : HasUniformCodeBounds W g M) (z : ZMod L × ZMod L)
    (hR : ∀ e ∈ R, r ≤ clearance z e) (hO : O ∈ (linkNet G L).region R) :
    ScalarCompression W O (L * flowError (g / 4) M r * ‖O‖) := by
  have h1 := (h.code _ (adaptiveIndex_pos r)).buffered z r R hR O hO
  have h2 := (costs_le_flowError h.scale_pos h.coupling_nonneg (Nat.cast_nonneg r)).1
  refine h1.mono (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [mul_right_comm, mul_comm]
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-- A sparse support, with no shape condition. -/
theorem sparse (h : HasUniformCodeBounds W g M)
    (hR : 4 * (R.card * (2 * r - 1)) ≤ L) (hO : O ∈ (linkNet G L).region R) :
    ScalarCompression W O (R.card / (L : ℝ) * flowError (g / 4) M r * ‖O‖) := by
  have h1 := (h.code _ (adaptiveIndex_pos r)).sparse R r hR O hO
  have h2 := (costs_le_flowError h.scale_pos h.coupling_nonneg (Nat.cast_nonneg r)).1
  refine h1.mono (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [mul_right_comm, mul_comm]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem square (h : HasUniformCodeBounds W g M) (v : ZMod L × ZMod L)
    (hk : 2 * r + k + 2 ≤ L)
    (hR : ∀ e ∈ R, ∃ i j : ℕ, i ≤ k ∧ j ≤ k ∧ e.1 = (v.1 + (i : ZMod L), v.2 + (j : ZMod L)))
    (hO : O ∈ (linkNet G L).region R) :
    ScalarCompression W O (L * flowError (g / 4) M r * ‖O‖) := by
  obtain ⟨z, hz⟩ := exists_clearance_of_square v hk
  exact h.buffered z (fun e he ↦ hz e (hR e he)) hO

/-- Almost full squares at prescribed error. -/
theorem tolerance (h : HasUniformCodeBounds W g M) (hε : 0 < ε) (v : ZMod L × ZMod L)
    (hk : 2 * flowBuffer (g / 4) M ε L + k + 2 ≤ L)
    (hR : ∀ e ∈ R, ∃ i j : ℕ, i ≤ k ∧ j ≤ k ∧ e.1 = (v.1 + (i : ZMod L), v.2 + (j : ZMod L)))
    (hO : O ∈ (linkNet G L).region R) :
    ScalarCompression W O (ε * ‖O‖) :=
  (h.square v hk hR hO).mono (mul_le_mul_of_nonneg_right
    (flowBuffer_spec h.scale_pos h.coupling_nonneg hε le_rfl) (norm_nonneg _))

/-- **Macroscopic order with almost exponential accuracy.** The constants are independent
of `L`, the position and side of the square, the dimension of the operator algebra and
the choice of orthonormal basis of the low band. -/
theorem macroscopic (h : HasUniformCodeBounds W g M)
    (hη : 0 < η) (hη' : η ≤ 1) (hL : 8 ≤ η * L) (v : ZMod L × ZMod L)
    (hk : (k : ℝ) + η * L ≤ L)
    (hR : ∀ e ∈ R, ∃ i j : ℕ, i ≤ k ∧ j ≤ k ∧ e.1 = (v.1 + (i : ZMod L), v.2 + (j : ZMod L)))
    (hO : O ∈ (linkNet G L).region R) :
    ScalarCompression W O (regionCost (g / 4) M η *
      Real.exp (-(regionRate (g / 4) M η * nearLinear L)) * ‖O‖) := by
  let r := (L - k - 2) / 2
  have h1 : k + 8 ≤ L := by exact_mod_cast (show (k : ℝ) + 8 ≤ L by linarith)
  have h2 : (L : ℝ) ≤ 2 * r + k + 4 := by exact_mod_cast (show L ≤ 2 * r + k + 4 by omega)
  have hr : η / 4 * L ≤ (r : ℝ) := by linarith
  exact (h.square v (r := r) (k := k) (by omega) hR hO).mono (mul_le_mul_of_nonneg_right
    (region_le h.scale_pos h.coupling_nonneg hη hη' hr) (norm_nonneg _))

end HasUniformCodeBounds

end LGT.AbelianFields

end
