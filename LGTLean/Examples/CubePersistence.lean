/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubePhaseDiagram
import LGTLean.Models.PureGauge.TwoFieldPersistence

/-!
# At the crossing each regime persists for an exponentially long time, in every dimension

The theory in two fields of a finite group of large order on the torus `(ℤ/L)^d`, `L = 2 ℓ`,
`d ≥ 2`, at the field `h_L` of `LGT.Hypercubic.IsTransition.rounding`, at which two levels are
exponentially close. Cut the configurations of the links at the density `1/2` of the links equal to
one: few of them (confinement) or most of them (the Higgs regime).

* `LGT.Hypercubic.exists_persistent_regimes`: **the lowest state `f` of each of the two parts stays
  near itself.** If the field at the time `t` is `η t`, and `ψ` is a solution of the Schrödinger
  equation with `ψ 0 = f`, then
  `‖ψ t - e^{-i E₀ t} f‖ ≤ 2 √(ε/g) + 2 ε t + d L^d ∫₀ᵗ |η - h_L|`, with
  `ε = 3 (d a + D b + J + d h_L) L^(2 d) e^{-L^(d-1)/16}`, `D = d (d - 1) / 2`, and the gap `g` of
  the transition. The weight of the other part in `ψ t` is at most the square of this.

So at the field `h_L` itself a state of one regime stays there for times much shorter than `1/ε`,
which is exponentially large in `L^(d-1)`, the area of a wall between the two regimes. This is not a
statement on a passage from one side of the transition to the other, and not one for the infinite
volume. That there is a transition is `LGT.Hypercubic.exists_phase_diagram`.
-/

open Finset Function Filter Topology MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace LGT.Hypercubic

open GroupElement

variable {d : ℕ}

/-- The cost of the cut of the configurations at the density `1/2`, on the torus `(ℤ/2ℓ)^d`. -/
def cutCost (d ℓ : ℕ) (a b J h : ℝ) : ℝ :=
  3 * (d * a + squaresPerVertex d * b + J + d * h) * (2 * ℓ) ^ (2 * d) *
    Real.exp (-((2 * ℓ) ^ (d - 1) / 16))

open scoped Classical in
/-- **Each regime persists at the crossing** for a time that is exponentially long in the area
`L ^ (d - 1)` of a wall. -/
theorem exists_persistent_regimes (hd : 2 ≤ d) {K : ℝ} (hK : 1 ≤ K) : ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s →
    s ≤ K * (d * a - squaresPerVertex d * b) → ∀ (e : ℝ → ℝ) (ε g r h_c : ℝ), 0 < g →
    IsTransition G d e a b J ε g r h_c →
    ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
      ∃ h_L : ℝ, 0 ≤ h_L ∧ |h_L - h_c| < δ ∧
      (∀ h, 0 ≤ h → r / (d * (2 * ℓ) ^ d) ≤ |h - h_L| →
        HasGapTwoField G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h g) ∧
      ∃ E₀ : ℝ, (∃ f₀, IsLowestTwoField (G := G) (hypercubicTorus (2 * ℓ) d)
          (hypercubicSquares (2 * ℓ) d) a b J h_L E₀ f₀) ∧
        ∀ A : Set (Link (2 * ℓ) d → G), A = TwoFieldCut.low G (Link (2 * ℓ) d) ∨
            A = TwoFieldCut.high G (Link (2 * ℓ) d) →
          ∃ f : EuclideanSpace ℂ (Link (2 * ℓ) d → G), ‖f‖ = 1 ∧ (∀ g ∉ A, f g = 0) ∧
            (∀ f' : EuclideanSpace ℂ (Link (2 * ℓ) d → G), (∀ g ∉ A, f' g = 0) →
              RCLike.re ⟪f, twoFieldHamiltonian (hypercubicTorus (2 * ℓ) d)
                  (hypercubicSquares (2 * ℓ) d) a b J h_L f⟫_ℂ * ‖f'‖ ^ 2 ≤
                RCLike.re ⟪f', twoFieldHamiltonian (hypercubicTorus (2 * ℓ) d)
                  (hypercubicSquares (2 * ℓ) d) a b J h_L f'⟫_ℂ) ∧
            ∀ η : ℝ → ℝ, Continuous η → ∀ ψ : ℝ → EuclideanSpace ℂ (Link (2 * ℓ) d → G),
              (∀ t, HasDerivAt ψ (-Complex.I • twoFieldHamiltonian (hypercubicTorus (2 * ℓ) d)
                (hypercubicSquares (2 * ℓ) d) a b J (η t) (ψ t)) t) →
              ψ 0 = f → ∀ t : ℝ, 0 ≤ t → ∀ B : ℝ,
              B = 2 * √(cutCost d ℓ a b J h_L / g) + 2 * cutCost d ℓ a b J h_L * t +
                d * (2 * ℓ) ^ d * ∫ x in (0 : ℝ)..t, |η x - h_L| →
              ‖ψ t - Complex.exp (-(Complex.I * E₀ * t)) • f‖ ≤ B ∧
                ∑ g with g ∉ A, ‖ψ t g‖ ^ 2 ≤ B ^ 2 := by
  obtain ⟨q₁, hq₁⟩ := exists_windowBound hd hK
  refine ⟨max q₁ 2, fun G _ _ _ hG s a b J hs hsa hsb hsJ haK hJK hab e ε g r h_c hg0 H δ hδ ↦ ?_⟩
  have : Nontrivial G :=
    Fintype.one_lt_card_iff_nontrivial.1 (by have := (le_max_right _ _).trans hG; omega)
  obtain ⟨L₁, hL₁⟩ := H.rounding δ hδ
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1 ((tendsto_cost hd (2 * d) two_pos
    (2 * (3 * (d * a + squaresPerVertex d * b + J + d * (h_c + δ))))).eventually
      (gt_mem_nhds hg0))
  refine ⟨max L₁ (max (2 * ℓ₀) 4), fun ℓ _ hℓ ↦ ?_⟩
  simp only [max_le_iff] at hℓ
  obtain ⟨hℓ1, hℓ2, hℓ3⟩ := hℓ
  obtain ⟨h_L, hL0, hLc, hgap, hcut, -⟩ := hL₁ ℓ hℓ1
  have hcost : totalCoupling (Fin d → ZMod (2 * ℓ)) (Link (2 * ℓ) d) (Square (2 * ℓ) d) a b J h_L *
      windowPart d ℓ 2 = cutCost d ℓ a b J h_L := by
    rw [cost_eq hd, cutCost, show (8 * ((2 : ℕ) : ℝ)) = 16 by norm_num]
  have hsmall : 2 * cutCost d ℓ a b J h_L < g := by
    refine lt_of_le_of_lt ?_ (hℓ₀ ℓ (by omega))
    rw [cutCost, show (8 * ((2 : ℕ) : ℝ)) = 16 by norm_num]
    have h3 := (abs_lt.1 hLc).2.le
    calc _ = 2 * (3 * (d * a + squaresPerVertex d * b + J + d * h_L)) * (2 * (ℓ : ℝ)) ^ (2 * d) *
          Real.exp (-((2 * ℓ) ^ (d - 1) / 16)) := by ring
      _ ≤ _ := by gcongr; linarith
  refine ⟨h_L, hL0, hLc, hgap, ?_⟩
  have h1 := TwoFieldCut.exists_persistent (G := G) (Λ := hypercubicTorus (2 * ℓ) d)
    (plaq := hypercubicSquares (2 * ℓ) d) (D := 2 * d) (ε := windowPart d ℓ 2) (g := g)
    (hs.trans_le hsa) (hs.le.trans hsb) (hs.le.trans hsJ) hL0 (by omega)
    (fun v ↦ by convert card_ends_le ℓ v) (four_mul_le_card hd hℓ3) (windowPart_nonneg _ _ _)
    (hq₁ G ((le_max_left _ _).trans hG) s a b J hs hsa hsb hsJ haK hJK hab 2 one_le_two
      (by norm_num) ℓ h_L hL0) hcut (H.two_levels h_L hL0 ℓ) (by rw [hcost]; exact hsmall)
  have hcard : (Fintype.card (Link (2 * ℓ) d) : ℝ) = d * (2 * ℓ) ^ d := by
    rw [card_link]
    push_cast
    rfl
  rw [hcost, hcard] at h1
  exact h1

end LGT.Hypercubic

end
