/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubePhaseDiagram
import LGTLean.Models.PureGauge.TwoFieldSplitting

/-!
# The distance of the two levels at the crossing is exponentially small in the volume of space

The theory in two fields of a finite group on the torus `(ℤ/L)^d`, `L = 2 ℓ`, `d ≥ 2`. Let
`R = d a + D b + J + d h`, `D = d (d - 1) / 2`.

* `LGT.Hypercubic.hasGap_torus`: **on every torus and for all couplings `a > 0`, `b, J, h ≥ 0` there
  is one ground state with a gap of at least `a e^{- (R / a + d log |G|) L ^ d}`.**
* `LGT.Hypercubic.IsTransition.splitting`: **at a field `h_L` near a transition, on every large
  torus of even size, the gap is at least this number and at most
  `6 R L ^ (2 d + 1) e^{- L ^ d / 16}`.**

So the exponent is the volume `L ^ d` of space, up to constants, and not the area `L ^ (d - 1)`: in
space-time a passage from one regime to the other needs a wall transverse to time. The constants in
the two bounds are different, and the one in the lower bound grows with the order of the group.

The hypotheses hold for groups of large order: see `LGT.Hypercubic.exists_phase_diagram`.
-/

open Finset Filter Topology

noncomputable section

namespace LGT.Hypercubic

open GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

/-- **A lower bound for the gap on every torus and at every field.** -/
theorem hasGap_torus (hd : 2 ≤ d) (ℓ : ℕ) [NeZero ℓ] {a b J h : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hJ : 0 ≤ J) (hh : 0 ≤ h) :
    HasGapTwoField G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h
      (a * Real.exp (-(((d * a + squaresPerVertex d * b + J + d * h) / a +
        d * Real.log (Fintype.card G)) * (2 * ℓ) ^ d))) := by
  have h1 := TwoFieldSplitting.hasGap (G := G) (Λ := hypercubicTorus (2 * ℓ) d)
    (plaq := hypercubicSquares (2 * ℓ) d) ha hb hJ hh
  refine h1.mono (le_of_eq ?_)
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have h2 : ((Fintype.card G : ℝ)⁻¹) ^ Fintype.card (Link (2 * ℓ) d) =
      Real.exp (-(d * Real.log (Fintype.card G) * (2 * ℓ) ^ d)) := by
    rw [← Real.exp_log (inv_pos.2 hG), ← Real.exp_natCast_mul, card_link, Real.log_inv]
    congr 1
    push_cast
    ring
  rw [totalCoupling_torus hd, h2, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **The distance of the two levels at the crossing**, from below and from above. -/
theorem IsTransition.splitting (hd : 2 ≤ d) {e : ℝ → ℝ} {a b J ε g r c : ℝ}
    (H : IsTransition G d e a b J ε g r c) (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 ≤ J) {δ : ℝ}
    (hδ : 0 < δ) : ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
      ∃ h_L : ℝ, 0 ≤ h_L ∧ |h_L - c| < δ ∧
      HasGapTwoField G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h_L
        (a * Real.exp (-(((d * a + squaresPerVertex d * b + J + d * h_L) / a +
          d * Real.log (Fintype.card G)) * (2 * ℓ) ^ d))) ∧
      ∀ g',
        HasGapTwoField G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h_L g' →
        g' ≤ 6 * (d * a + squaresPerVertex d * b + J + d * h_L) * (2 * ℓ) ^ (2 * d + 1) *
          Real.exp (-((2 * ℓ) ^ d / 16)) := by
  obtain ⟨L₀, hL₀⟩ := H.rounding δ hδ
  refine ⟨L₀, fun ℓ _ hℓ ↦ ?_⟩
  obtain ⟨h_L, h0, h1, -, h3⟩ := hL₀ ℓ hℓ
  refine ⟨h_L, h0, h1, hasGap_torus hd ℓ ha hb hJ h0, fun g' hg' ↦ ?_⟩
  obtain ⟨E₀, f, hf, -, W, hW, hlow⟩ := h3.levels
  refine (TwoFieldCut.hasGap_contra hg' hf hW hlow).trans (le_of_eq ?_)
  ring

end LGT.Hypercubic

end
