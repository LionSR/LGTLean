/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.AdaptiveCost
import LGTLean.Net.SpectralFlow.AdaptiveBuffer

/-!
# Almost exponential indistinguishability of the states of a band

`HasUniformCodeBounds W g M` says that for every filter index `p ≥ 1` operators far from some cross
(a column and a row of links) are nearly scalar on `W`, states with short-range correlations have
small overlap with `W`, and `W` has a decoder on every region that contains a cross. The errors
decay in the relevant distance `r` like `exp (-(κ / (2 p)) r ^ (p / (p + 1)))`, with `κ` depending
only on `g` and `M`. Every `W` with `HasDressedCode W a b J h g M` has this property.
`ScalarCompression W O ε` means that there is a number `m` with `|⟨x, O y⟩ - m ⟨x, y⟩| ≤ ε ‖x‖ ‖y‖`
for all `x, y ∈ W`. The cross at `z = (z₁, z₂)` consists of all links with base point in the column
`z₁` or in the row `z₂` (`windingCuts z`), and `clearance z e` is the smaller of the two cyclic
distances of the base point of `e` from that column and that row.

Put `φ(r) = flowError (g / 4) M r = C exp (-c r / (1 + log (1 + r)))`. If
`HasUniformCodeBounds W g M`, then an operator `O` supported on a set `R` of links satisfies
`ScalarCompression W O (E ‖O‖)` in the following cases.

* There is one cross from which all links of `R` have clearance at least `r`, and `E = L φ(r)`.
* `4 |R| (2 r - 1) ≤ L`, and `E = (|R| / L) φ(r)`.
* `R` lies over a square of side `k + 1`, `2 r₀ + k + 2 ≤ L` with `r₀ = flowBuffer (g / 4) M ε L`,
  and `E = ε > 0`.
* `R` lies over a square of side `k + 1`, `k + η L ≤ L` with `0 < η ≤ 1`, `η L ≥ 8`, and
  `E = C' exp (-c' L / (1 + log (1 + L)))`, with constants that depend only on `g`, `M` and `η`.

They follow from the estimates with the filter index `p` by choosing `p = adaptiveIndex r`, which is
of order `log r`.

## Main definitions

* `LGT.AbelianFields.flowBuffer`: the distance needed for a given error.
* `LGT.AbelianFields.regionCost`, `LGT.AbelianFields.regionRate`: the constants `C'` and `c'`.

## Main results

* `LGT.AbelianFields.HasUniformCodeBounds.buffered`,
  `LGT.AbelianFields.HasUniformCodeBounds.sparse`,
  `LGT.AbelianFields.HasUniformCodeBounds.tolerance`,
  `LGT.AbelianFields.HasUniformCodeBounds.macroscopic`.
-/

open ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type*} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))} {g s M η ε : ℝ}
  {R : Finset (TorusLink L L)} {r k : ℕ} {O : LinkMatrix G L}

/-- A distance `r` from which on `L · flowError s M r ≤ ε`. -/
def flowBuffer (s M ε : ℝ) (L : ℕ) : ℕ :=
  adaptiveBuffer (flowAmplitude s M * L) (flowRate s M) ε

theorem flowBuffer_pos (s M ε : ℝ) (L : ℕ) : 1 ≤ flowBuffer s M ε L := adaptiveBuffer_pos ..

/-- For `s, ε > 0`, `M ≥ 0` and `r ≥ flowBuffer s M ε L`, `L · flowError s M r ≤ ε`. -/
theorem flowBuffer_spec (hs : 0 < s) (hM : 0 ≤ M) (hε : 0 < ε)
    (hr : flowBuffer s M ε L ≤ r) : L * flowError s M r ≤ ε := by
  have hL : 0 < L := NeZero.pos L
  have h := flowAmplitude_pos s M
  rw [flowError, ← mul_assoc, mul_comm (L : ℝ)]
  exact adaptiveBuffer_spec (by positivity) (flowRate_pos hs hM) hε hr

/-- The prefactor for operators on squares that leave the fraction `η` of the side free. -/
def regionCost (s M η : ℝ) := flowAmplitude s M * volumeCost (flowRate s M * (η / 4)) 1

/-- The rate for operators on squares that leave the fraction `η` of the side free. -/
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

/-- An operator `O` on links that all have clearance at least `r` from one cross is scalar on `W` up
to the error `L · flowError (g / 4) M r · ‖O‖`. -/
theorem buffered (h : HasUniformCodeBounds W g M) (z : ZMod L × ZMod L)
    (hR : ∀ e ∈ R, r ≤ clearance z e) (hO : O ∈ (linkNet G L).region R) :
    ScalarCompression W O (L * flowError (g / 4) M r * ‖O‖) := by
  have h1 := (h.code _ (adaptiveIndex_pos r)).buffered z r R hR O hO
  have h2 := (costs_le_flowError h.scale_pos h.coupling_nonneg (Nat.cast_nonneg r)).1
  refine h1.mono (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [mul_right_comm, mul_comm]
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-- An operator `O` on a set `R` of links with `4 |R| (2 r - 1) ≤ L` is scalar on `W` up to the
error `(|R| / L) · flowError (g / 4) M r · ‖O‖`. The shape of `R` is arbitrary. -/
theorem sparse (h : HasUniformCodeBounds W g M)
    (hR : 4 * (R.card * (2 * r - 1)) ≤ L) (hO : O ∈ (linkNet G L).region R) :
    ScalarCompression W O (R.card / (L : ℝ) * flowError (g / 4) M r * ‖O‖) := by
  have h1 := (h.code _ (adaptiveIndex_pos r)).sparse R r hR O hO
  have h2 := (costs_le_flowError h.scale_pos h.coupling_nonneg (Nat.cast_nonneg r)).1
  refine h1.mono (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [mul_right_comm, mul_comm]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- If `2 r + k + 2 ≤ L`, an operator `O` on links with base points in `v + {0, …, k}²` is scalar on
`W` up to the error `L · flowError (g / 4) M r · ‖O‖`. -/
theorem square (h : HasUniformCodeBounds W g M) (v : ZMod L × ZMod L)
    (hk : 2 * r + k + 2 ≤ L)
    (hR : ∀ e ∈ R, ∃ i j : ℕ, i ≤ k ∧ j ≤ k ∧ e.1 = (v.1 + (i : ZMod L), v.2 + (j : ZMod L)))
    (hO : O ∈ (linkNet G L).region R) :
    ScalarCompression W O (L * flowError (g / 4) M r * ‖O‖) := by
  obtain ⟨z, hz⟩ := exists_clearance_of_square v hk
  exact h.buffered z (fun e he ↦ hz e (hR e he)) hO

/-- For `ε > 0` and `2 · flowBuffer (g / 4) M ε L + k + 2 ≤ L`, an operator `O` on links with base
points in `v + {0, …, k}²` is scalar on `W` up to the error `ε ‖O‖`. -/
theorem tolerance (h : HasUniformCodeBounds W g M) (hε : 0 < ε) (v : ZMod L × ZMod L)
    (hk : 2 * flowBuffer (g / 4) M ε L + k + 2 ≤ L)
    (hR : ∀ e ∈ R, ∃ i j : ℕ, i ≤ k ∧ j ≤ k ∧ e.1 = (v.1 + (i : ZMod L), v.2 + (j : ZMod L)))
    (hO : O ∈ (linkNet G L).region R) :
    ScalarCompression W O (ε * ‖O‖) :=
  (h.square v hk hR hO).mono (mul_le_mul_of_nonneg_right
    (flowBuffer_spec h.scale_pos h.coupling_nonneg hε le_rfl) (norm_nonneg _))

/-- **Almost exponential indistinguishability on squares of a fixed fraction of the side.** Let
`0 < η ≤ 1`, `η L ≥ 8` and `k + η L ≤ L`. An operator `O` on links with base points in
`v + {0, …, k}²` is scalar on `W` up to the error
`regionCost (g / 4) M η * exp (-regionRate (g / 4) M η * L / (1 + log (1 + L))) * ‖O‖`. The
constants do not depend on `L`. -/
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
