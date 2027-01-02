/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubePhaseDiagram
import LGTLean.Models.PureGauge.TwoFieldPersistence

/-!
# At the crossing each regime persists for an exponentially long time, in every space dimension

The theory in two fields of a finite group of large order on the torus `(ℤ/L)^d`, `L = 2 ℓ`,
`d ≥ 2`, near the field `h_c` of a transition, `LGT.Hypercubic.IsTransition`.

* `LGT.Hypercubic.IsTransition.persistence`: **on every large torus of even size there is a field
  `h_L` near `h_c` at which each of the two parts of the configurations, few links equal to one or
  most of them, has a lowest state `f` that stays near itself**: if the field at the time `t` is
  `η t`, and `ψ` is a solution of the Schrödinger equation with `ψ 0 = f`, then
  `‖ψ t - e^{-i E₀ t} f‖ ≤ 2 √(ε/g) + 2 ε t + d L^d ∫₀ᵗ |η - h_L|`, with
  `ε = 3 (d a + D b + J + d h_L) L ^ (2 d) e^{- L ^ (d - 1) / 16}`, `D = d (d - 1) / 2`, and `g` the
  gap of the transition. The weight of the other part in `ψ t` is at most the square of this.

So at the field `h_L` itself a state of one regime stays there for times much shorter than `1/ε`,
which is exponentially large in the area `L ^ (d - 1)` of a wall. This is not a statement on a
passage from one side of the transition to the other, and not one for the infinite volume.

The hypotheses hold for groups of large order: see `LGT.Hypercubic.exists_phase_diagram`.
-/

open Finset Filter Topology

noncomputable section

namespace LGT.Hypercubic

open GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

/-- **Each regime persists at the crossing of a large torus.** -/
theorem IsTransition.persistence [Nontrivial G] (hd : 2 ≤ d) {e : ℝ → ℝ} {a b J ε g r c : ℝ}
    (H : IsTransition G d e a b J ε g r c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hg : 0 < g)
    {δ : ℝ} (hδ : 0 < δ) : ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
      ∃ h_L : ℝ, 0 ≤ h_L ∧ |h_L - c| < δ ∧
        (∀ h, 0 ≤ h → r / (d * (2 * ℓ) ^ d) ≤ |h - h_L| →
          HasGapTwoField G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h g) ∧
        TwoFieldCut.Persists G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h_L
          (3 * (d * a + squaresPerVertex d * b + J + d * h_L) *
            (2 * ℓ) ^ (2 * d) * Real.exp (-((2 * ℓ) ^ (d - 1) / 16))) g := by
  obtain ⟨L₀, hL₀⟩ := H.rounding δ hδ
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1 ((tendsto_cost hd (2 * d) two_pos
    (2 * (3 * (d * a + squaresPerVertex d * b + J + d * (c + δ))))).eventually (gt_mem_nhds hg))
  refine ⟨max L₀ (2 * ℓ₀), fun ℓ _ hℓ ↦ ?_⟩
  obtain ⟨h_L, h0, h1, h2, h3⟩ := hL₀ ℓ ((le_max_left _ _).trans hℓ)
  have hD : 0 ≤ squaresPerVertex d := (squaresPerVertex_pos hd).le
  have hR : 0 ≤ d * a + squaresPerVertex d * b + J + d * h_L := by positivity
  refine ⟨h_L, h0, h1, h2, h3.persistence ?_ (by positivity) ?_ (H.two_levels h_L h0 ℓ)⟩
  · rw [card_link]
    have := NeZero.pos ℓ
    positivity
  · have h4 := hℓ₀ ℓ (by have := (le_max_right L₀ (2 * ℓ₀)).trans hℓ; omega)
    rw [show (8 * ((2 : ℕ) : ℝ)) = 16 by norm_num] at h4
    have h5 : h_L ≤ c + δ := by linarith [(abs_lt.1 h1).2]
    have h6 : d * a + squaresPerVertex d * b + J + d * h_L ≤
        d * a + squaresPerVertex d * b + J + d * (c + δ) := by gcongr
    have h7 := mul_le_mul_of_nonneg_right h6 (by positivity :
      (0 : ℝ) ≤ 6 * ((2 * ℓ) ^ (2 * d) * Real.exp (-((2 * ℓ) ^ (d - 1) / 16))))
    linarith

end LGT.Hypercubic

end
