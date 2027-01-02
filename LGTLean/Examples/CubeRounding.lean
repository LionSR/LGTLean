/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubeExponential
import LGTLean.Examples.CubeOneLevel

/-!
# The transition on a finite torus, in every dimension

The theory in two fields of a finite group of large order on the torus `(ℤ/L)^d`, `L = 2 ℓ`,
`d ≥ 2`, as in `LGTLean/Examples/CubeLevels.lean`.

* `LGT.Hypercubic.exists_rounding`: **on every large torus of even size there is a field `h_L`,
  which tends to `h_c`, such that there is one ground state with a gap `g` at every field `h` with
  `|h - h_L| ≥ 128 g / (d L ^ d)`, and two levels at `h_L` are exponentially close.** The size from
  which this holds does not depend on `h`.

The place of the transition in large tori, the gap at all other fields and the gap at large fields
are hypotheses here. They hold for groups of large order: see
`LGTLean/Examples/CubePhaseDiagram.lean`.

*Proof.* At `h_L` the configurations with at most half of the links equal to one, and the others,
have the same lowest energy. The two energies change with the field with slopes on different sides
of `d L ^ d / 2`. So at a distance from `h_L` the ground state is in one of the parts, and the
lowest energy has the slope of one phase (`LGT.TwoFieldCut.exists_slope_of_crossing`). Then
`LGT.Hypercubic.exists_gap_of_slope` gives the gap. This is the proof for `d = 2` in
`LGTLean/Examples/TwoFieldRounding.lean`.
-/

open Finset Function Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LGT.Hypercubic

open GroupElement CutLevels

variable {d : ℕ}

open scoped Classical in
/-- **The transition on a finite torus.** -/
theorem exists_rounding (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 ≤ K → ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s →
    s ≤ K * (d * a - squaresPerVertex d * b) → ∀ h_c g : ℝ, 0 < h_c → 0 < g → g ≤ c * (s / K) →
    (∀ h, 0 ≤ h → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
      (f : EuclideanSpace ℂ (Link L d → G)),
      IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f →
        (h < h_c → 3 / 4 ≤ fieldMean f) ∧ (h_c < h → fieldMean f ≤ 1 / 4)) →
    (∀ h, 0 ≤ h → h ≠ h_c → ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
      HasGapTwoField G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h g) →
    (∀ h, h_c + s ≤ h → ∀ (ℓ : ℕ) [NeZero ℓ],
      HasGapTwoField G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h g) →
    ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
      ∃ h_L : ℝ, 0 ≤ h_L ∧ |h_L - h_c| < δ ∧
      (∀ h, 0 ≤ h → 128 * g / (d * (2 * ℓ) ^ d) ≤ |h - h_L| →
        HasGapTwoField G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h g) ∧
      cutTop (eventMatrix (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h_L)
          (TwoFieldCut.low G (Link (2 * ℓ) d)) =
        cutTop (eventMatrix (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h_L)
          (TwoFieldCut.high G (Link (2 * ℓ) d)) ∧
      ∃ (E₀ : ℝ) (f : EuclideanSpace ℂ (Link (2 * ℓ) d → G)),
        IsLowestTwoField (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h_L E₀ f ∧
        ∃ W : Submodule ℂ (EuclideanSpace ℂ (Link (2 * ℓ) d → G)), Module.finrank ℂ W = 2 ∧
          ∀ f ∈ W, RCLike.re ⟪f, twoFieldHamiltonian (hypercubicTorus (2 * ℓ) d)
            (hypercubicSquares (2 * ℓ) d) a b J h_L f⟫_ℂ ≤
              (E₀ + 6 * (d * a + squaresPerVertex d * b + J + d * h_L) * (2 * ℓ) ^ (2 * d) *
                Real.exp (-((2 * ℓ) ^ (d - 1) / 16))) * ‖f‖ ^ 2 := by
  obtain ⟨c, hc, H⟩ := exists_gap_of_slope hd
  refine ⟨c, hc, fun K hK ↦ ?_⟩
  obtain ⟨q₁, hq₁⟩ := H K hK
  obtain ⟨q₂, hq₂⟩ := exists_windowBound hd hK
  obtain ⟨q₃, hq₃⟩ := exists_close_levels hd hK
  refine ⟨max (max q₁ q₂) (max q₃ 2), fun G _ _ _ hG s a b J hs hsa hsb hsJ haK hJK hab h_c g hc0
    hg0 hg hden hgap hbig δ hδ ↦ ?_⟩
  simp only [max_le_iff] at hG
  obtain ⟨⟨hG1, hG2⟩, hG3, hG4⟩ := hG
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have ha := hs.trans_le hsa
  have hb := hs.le.trans hsb
  have hJ := hs.le.trans hsJ
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  obtain ⟨L₁, hL₁⟩ := hq₃ G hG3 s a b J hs hsa hsb hsJ haK hJK hab h_c g hc0 hg0 hden hgap
    (min δ s) (lt_min hδ hs)
  -- the cost of a cut for all fields up to `h_c + s`
  set R := d * a + squaresPerVertex d * b + J + d * (h_c + s) with hR
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1
    (((tendsto_cost hd (2 * d) (by norm_num : 0 < 64) (3 * R)).eventually
      (gt_mem_nhds (by positivity : 0 < g / 5))).and
        ((tendsto_cost hd d (by norm_num : 0 < 64) 3).eventually
          (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 500))))
  refine ⟨max L₁ (max (2 * ℓ₀) 4), fun ℓ _ hℓ ↦ ?_⟩
  simp only [max_le_iff] at hℓ
  obtain ⟨hℓ1, hℓ2, hℓ3⟩ := hℓ
  obtain ⟨h_L, hL0, hLc, hcut, hlev⟩ := hL₁ ℓ hℓ1
  refine ⟨h_L, hL0, hLc.trans_le (min_le_left _ _), fun h hh hfar ↦ ?_, hcut, hlev⟩
  rcases le_or_gt (h_c + s) h with h1 | h1
  · exact hbig h h1 ℓ
  have hLs := abs_lt.1 (hLc.trans_le (min_le_right _ _))
  obtain ⟨hw1, hw2⟩ := hℓ₀ ℓ (by omega)
  have hV : (0 : ℝ) < d * (2 * ℓ) ^ d := by
    have : (0 : ℝ) < ℓ := Nat.cast_pos.2 (NeZero.pos ℓ)
    positivity
  have hcard : (Fintype.card (Link (2 * ℓ) d) : ℝ) = d * (2 * ℓ) ^ d := by
    rw [card_link]
    push_cast
    rfl
  have hfar' : 64 * g ≤ |h - h_L| / 2 * (d * (2 * ℓ) ^ d) := by
    rw [div_le_iff₀ hV] at hfar
    linarith
  obtain ⟨κ, hκ, E₀, E₁, f, f', hf, hf', hsl⟩ := TwoFieldCut.exists_slope_of_crossing (G := G)
    (Λ := hypercubicTorus (2 * ℓ) d) (plaq := hypercubicSquares (2 * ℓ) d) (D := 2 * d)
    (w := windowPart d ℓ 64) ha hb hJ hh hL0 (by omega) (fun v ↦ by convert card_ends_le ℓ v)
    (four_mul_le_card hd hℓ3) hg0 (fun h hh l Ω hΩ hl ↦ hq₂ G hG2 s a b J hs hsa hsb hsJ haK hJK hab
      64 (by norm_num) le_rfl ℓ h hh l Ω hΩ hl) hw2.le (by
      rw [cost_eq hd]
      refine le_trans ?_ hw1.le
      have h2 : d * a + squaresPerVertex d * b + J + d * ((h + h_L) / 2) ≤ R := by
        have := mul_le_mul_of_nonneg_left (by linarith : (h + h_L) / 2 ≤ h_c + s) hd0.le
        rw [hR]
        linarith
      gcongr) hcut (by rw [hcard]; exact hfar')
  rw [hcard] at hsl
  exact hq₁ G hG1 s a b J hs hsa hsb hsJ haK hJK hab g h _ hg0 hg hh (by positivity) κ hκ ℓ hfar'
    E₀ E₁ f f' hf hf' hsl

end LGT.Hypercubic

end
