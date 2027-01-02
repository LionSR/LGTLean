/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubeLevels
import LGTLean.Examples.CubeWindow
import LGTLean.Models.PureGauge.TwoFieldCut

/-!
# Two levels are exponentially close near the transition, in every dimension

The theory in two fields of a finite group of large order on the torus `(ℤ/L)^d`, `L = 2 ℓ`,
`d ≥ 2`, as in `LGTLean/Examples/CubeLevels.lean`.

* `LGT.Hypercubic.exists_windowBound`: the densities between `1/(2 N)` and `1 - 1/(2 N)` have at
  most the part `3 L ^ d e^{- L ^ (d - 1) / (8 N)}` in the ground state.
* `LGT.Hypercubic.exists_close_levels`: **if the density of the links with `g_e ≠ 1` in the lowest
  states of large tori is at least `3/4` below the field `h_c` and at most `1/4` above it, and if at
  every other field there is one ground state with a gap `g > 0` on large tori, then for every `δ >
  0` and every large even `L` there is a field `h` with `|h - h_c| < δ` at which two levels are at
  most `E₀ + 6 (d a + D b + J + d h) L ^ (2 d) e^{- L ^ (d - 1) / 16}`**, `D = d (d - 1) / 2`. The
  exponent is proportional to the area of a wall between the two phases.

The hypotheses hold for groups of large order: see `LGTLean/Examples/CubePhaseDiagram.lean`.

**What is not proved.** A lower bound for the distance of the two levels, and that `h_c` itself is
such a field. The number `1/16` in the exponent is not the tension of a wall.
-/

open Finset Function Filter Topology
open scoped InnerProductSpace Matrix

noncomputable section

namespace LGT.Hypercubic

open GroupElement MatterVariables CutLevels

variable {d : ℕ}

theorem windowPart_nonneg (d ℓ N : ℕ) : 0 ≤ windowPart d ℓ N := by unfold windowPart; positivity

/-- The number of the couplings. -/
theorem totalCoupling_torus (hd : 2 ≤ d) (ℓ : ℕ) [NeZero ℓ] (a b J h : ℝ) :
    totalCoupling (Fin d → ZMod (2 * ℓ)) (Link (2 * ℓ) d) (Square (2 * ℓ) d) a b J h =
      (d * a + squaresPerVertex d * b + J + d * h) * (2 * ℓ) ^ d := by
  obtain ⟨c0, c1, c2⟩ := cards_hypercubic (L := 2 * ℓ) hd
  rw [totalCoupling, c0, c1, c2, squaresPerVertex]
  push_cast
  ring

/-- The cost of the cut. -/
theorem cost_eq (hd : 2 ≤ d) (ℓ N : ℕ) [NeZero ℓ] (a b J h : ℝ) :
    totalCoupling (Fin d → ZMod (2 * ℓ)) (Link (2 * ℓ) d) (Square (2 * ℓ) d) a b J h *
      windowPart d ℓ N = 3 * (d * a + squaresPerVertex d * b + J + d * h) *
        (2 * ℓ) ^ (2 * d) * Real.exp (-((2 * ℓ) ^ (d - 1) / (8 * N))) := by
  rw [totalCoupling_torus hd, windowPart]
  ring

theorem two_mul_cost (hd : 2 ≤ d) (ℓ : ℕ) [NeZero ℓ] (a b J h : ℝ) :
    2 * (totalCoupling (Fin d → ZMod (2 * ℓ)) (Link (2 * ℓ) d) (Square (2 * ℓ) d) a b J h *
      windowPart d ℓ 2) = 6 * (d * a + squaresPerVertex d * b + J + d * h) *
        (2 * ℓ) ^ (2 * d) * Real.exp (-((2 * ℓ) ^ (d - 1) / 16)) := by
  rw [cost_eq hd, show (8 * ((2 : ℕ) : ℝ)) = 16 by norm_num]
  ring

/-- The costs vanish for a large torus. -/
theorem tendsto_cost (hd : 2 ≤ d) (k : ℕ) {N : ℕ} (hN : 0 < N) (C : ℝ) :
    Tendsto (fun ℓ : ℕ ↦ C * (2 * (ℓ : ℝ)) ^ k * Real.exp (-((2 * ℓ) ^ (d - 1) / (8 * N)))) atTop
      (𝓝 0) := by
  have hN0 : (0 : ℝ) < 4 * N := by positivity
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const hN0)
  have h2 := h1.const_mul (|C| * (8 * N) ^ k)
  rw [mul_zero] at h2
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  have hℓ1 : (1 : ℝ) ≤ 2 * ℓ := by
    have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    linarith
  simp only [Function.comp_apply]
  have h3 : |C| * (8 * N) ^ k * ((ℓ / (4 * N)) ^ k * Real.exp (-(ℓ / (4 * N)))) =
      |C| * (2 * ℓ) ^ k * Real.exp (-(2 * ℓ / (8 * N))) := by
    rw [show (2 * (ℓ : ℝ)) ^ k = (8 * N) ^ k * (ℓ / (4 * N)) ^ k by
      rw [← mul_pow]; congr 1; field_simp; ring,
      show 2 * (ℓ : ℝ) / (8 * N) = ℓ / (4 * N) by field_simp; ring]
    ring
  rw [h3, Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp, abs_of_nonneg (by positivity :
    (0 : ℝ) ≤ (2 * ℓ) ^ k)]
  have h4 : 2 * (ℓ : ℝ) ≤ (2 * ℓ) ^ (d - 1) := le_self_pow₀ hℓ1 (by omega)
  gcongr

theorem card_link (ℓ : ℕ) [NeZero ℓ] : Fintype.card (Link (2 * ℓ) d) = d * (2 * ℓ) ^ d := by
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_comm]

open scoped Classical in
theorem card_ends_le (ℓ : ℕ) [NeZero ℓ] (v : Fin d → ZMod (2 * ℓ)) :
    #{e | (hypercubicTorus (2 * ℓ) d).src e = v ∨ (hypercubicTorus (2 * ℓ) d).dst e = v} ≤
      2 * d := by
  convert (card_filter_hypercubic_ends (L := 2 * ℓ) v).le

theorem four_mul_le_card (hd : 2 ≤ d) {ℓ : ℕ} [NeZero ℓ] (hℓ : 4 ≤ 2 * ℓ) :
    4 * (2 * d) ≤ Fintype.card (Link (2 * ℓ) d) := by
  have hpow : 8 ≤ (2 * ℓ) ^ d := calc
    8 ≤ 4 ^ 2 := by norm_num
    _ ≤ 4 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    _ ≤ _ := Nat.pow_le_pow_left hℓ d
  rw [card_link]
  calc 4 * (2 * d) = d * 8 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hpow

open scoped Classical in
/-- **The densities between `1/(2 N)` and `1 - 1/(2 N)` are improbable in the ground state**, for
groups of large order. -/
theorem exists_windowBound (hd : 2 ≤ d) {K : ℝ} (hK : 1 ≤ K) : ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s →
    s ≤ K * (d * a - squaresPerVertex d * b) → ∀ N : ℕ, 1 ≤ N → N ≤ 64 → ∀ (ℓ : ℕ) [NeZero ℓ],
    ∀ h, 0 ≤ h → ∀ (l : ℝ) (Ω : (Link (2 * ℓ) d → G) → ℝ), (∀ g, 0 < Ω g) →
      eventMatrix (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h *ᵥ Ω = l • Ω →
        ∑ g with g ∈ TwoFieldCut.middle G (Link (2 * ℓ) d) (2 * N), Ω g ^ 2 ≤
          windowPart d ℓ N * ∑ g, Ω g ^ 2 := by
  set C := TorusClusters.largeness d 1 with hC
  have hC0 : 0 ≤ C := by rw [hC]; unfold TorusClusters.largeness; positivity
  obtain ⟨T, hT, c₀, hc₀, H⟩ := exists_offBound hd (by positivity : 0 < 1 / (8192 * (C + 1))) (by
    rw [div_le_one (by positivity)]
    linarith)
  refine ⟨⌈(K * K) ^ 8 / c₀⌉₊, fun G _ _ _ hG s a b J hs hsa hsb hsJ haK hJK hab N hN hN64 ℓ _ h hh
    l Ω hΩ hl ↦ ?_⟩
  have hK0 : 0 < K := by linarith
  have hμ : 0 < s / K := div_pos hs hK0
  have hμs : s / K ≤ s := div_le_self hs.le hK
  have hKs : K * K * (s / K) = K * s := by field_simp
  have hKq : (K * K) ^ 8 ≤ c₀ * Fintype.card G := by
    rw [← div_le_iff₀' hc₀]
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 hG)
  have hoff := H G (K * K) (one_le_mul_of_one_le_of_one_le hK hK) hKq (h := h) hμ (hμs.trans hsa)
    (hμs.trans hsb) (hμs.trans hsJ) (hKs ▸ haK) (hKs ▸ hJK) hh (fun _ ↦ True) (fun τ hτ ↦ by
      cases τ with
      | order =>
        refine ⟨false, trivial, ?_⟩
        rw [div_le_iff₀' hK0]
        change s ≤ K * (d * a + J - (squaresPerVertex d * b + J))
        linarith
      | confined => exact absurd rfl (hτ false trivial)
      | higgs => exact absurd rfl (hτ true trivial)) ℓ
  have hN64' : (N : ℝ) ≤ 64 := by exact_mod_cast hN64
  refine le_trans (le_of_eq ?_) (window_le (hd := hd) (N := N) (div_pos hT hμ) (hs.trans_le hsa)
    (hs.trans_le hsJ) (by positivity) (hoff.mono fun m hm _ ↦ hm.mono fun r hr _ ↦ hr) hN
      (by
        have h1 : TorusClusters.largeness d (8 * (1 / (8192 * (C + 1)))) =
            C * (8 * (1 / (8192 * (C + 1)))) := by
          rw [hC]
          unfold TorusClusters.largeness
          ring
        rw [h1]
        calc 16 * N * (C * (8 * (1 / (8192 * (C + 1))))) ≤
              16 * 64 * ((C + 1) * (8 * (1 / (8192 * (C + 1))))) := by gcongr; linarith
          _ = 1 := by field_simp; norm_num) hΩ hl)
  refine sum_congr (filter_congr fun g _ ↦ ?_) fun _ _ ↦ rfl
  simp only [IsIntermediate, ← card_link]
  exact Iff.rfl

open scoped Classical in
/-- **Two levels near a transition are exponentially close.** -/
theorem exists_close_levels (hd : 2 ≤ d) {K : ℝ} (hK : 1 ≤ K) : ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s →
    s ≤ K * (d * a - squaresPerVertex d * b) → ∀ h_c g : ℝ, 0 < h_c → 0 < g →
    (∀ h, 0 ≤ h → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
      (f : EuclideanSpace ℂ (Link L d → G)),
      IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f →
        (h < h_c → 3 / 4 ≤ fieldMean f) ∧ (h_c < h → fieldMean f ≤ 1 / 4)) →
    (∀ h, 0 ≤ h → h ≠ h_c → ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
      HasGapTwoField G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h g) →
    ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
      ∃ h : ℝ, 0 ≤ h ∧ |h - h_c| < δ ∧
      cutTop (eventMatrix (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h)
          (TwoFieldCut.low G (Link (2 * ℓ) d)) =
        cutTop (eventMatrix (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h)
          (TwoFieldCut.high G (Link (2 * ℓ) d)) ∧
      ∃ (E₀ : ℝ) (f : EuclideanSpace ℂ (Link (2 * ℓ) d → G)),
        IsLowestTwoField (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h E₀ f ∧
        ∃ W : Submodule ℂ (EuclideanSpace ℂ (Link (2 * ℓ) d → G)), Module.finrank ℂ W = 2 ∧
          ∀ f ∈ W, RCLike.re ⟪f, twoFieldHamiltonian (hypercubicTorus (2 * ℓ) d)
            (hypercubicSquares (2 * ℓ) d) a b J h f⟫_ℂ ≤
              (E₀ + 6 * (d * a + squaresPerVertex d * b + J + d * h) * (2 * ℓ) ^ (2 * d) *
                Real.exp (-((2 * ℓ) ^ (d - 1) / 16))) * ‖f‖ ^ 2 := by
  obtain ⟨q₀, hq₀⟩ := exists_windowBound hd hK
  refine ⟨max 2 q₀, fun G _ _ _ hG s a b J hs hsa hsb hsJ haK hJK hab h_c g hc0
    hg0 hden hgap δ hδ ↦ ?_⟩
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hw := hq₀ G ((le_max_right _ _).trans hG) s a b J hs hsa hsb hsJ haK hJK hab 2 one_le_two
    (by norm_num)
  -- two fields near `h_c`
  set δ' := min δ h_c / 2 with hδ'
  have hδ0 : 0 < δ' := half_pos (lt_min hδ hc0)
  have hδ1 : δ' < δ := lt_of_lt_of_le (half_lt_self (lt_min hδ hc0)) (min_le_left _ _)
  have hδ2 : δ' ≤ h_c := (half_lt_self (lt_min hδ hc0)).le.trans (min_le_right _ _)
  have hh₁ : 0 ≤ h_c - δ' := by linarith
  have hh₂ : 0 ≤ h_c + δ' := by linarith
  obtain ⟨L₁, hL₁⟩ := hgap _ hh₁ (by linarith)
  obtain ⟨L₂, hL₂⟩ := hgap _ hh₂ (by linarith)
  obtain ⟨L₃, hL₃⟩ := eventually_atTop.1 ((hden _ hh₁).and (hden _ hh₂))
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1 ((tendsto_cost hd (2 * d) two_pos
    (2 * (3 * (d * a + squaresPerVertex d * b + J + d * (h_c + δ'))))).eventually
      (gt_mem_nhds hg0))
  refine ⟨max (max L₁ L₂) (max L₃ (max (2 * ℓ₀) 4)), fun ℓ _ hℓ ↦ ?_⟩
  simp only [max_le_iff] at hℓ
  obtain ⟨⟨hℓ1, hℓ2⟩, hℓ3, hℓ4, hℓ5⟩ := hℓ
  obtain ⟨d₁, d₂⟩ := hL₃ _ hℓ3
  obtain ⟨h, hmem, hcut, E₀, f, hf, W, hW, hlow⟩ := TwoFieldCut.exists_crossing_field (G := G)
    (Λ := hypercubicTorus (2 * ℓ) d) (plaq := hypercubicSquares (2 * ℓ) d) (D := 2 * d)
    (ε := windowPart d ℓ 2) (g := g) (hs.trans_le hsa) (hs.le.trans hsb) (hs.le.trans hsJ) hh₁
    (by linarith : h_c - δ' ≤ h_c + δ') (by omega) (fun v ↦ by convert card_ends_le ℓ v)
    (four_mul_le_card hd hℓ5) (windowPart_nonneg _ _ _) (hw ℓ)
    (fun E₀ f hf ↦ (d₁ E₀ f hf).1 (by linarith)) (fun E₀ f hf ↦ (d₂ E₀ f hf).2 (by linarith))
    (hL₁ ℓ hℓ1) (hL₂ ℓ hℓ2) (by
      rw [cost_eq hd]
      refine (le_of_eq ?_).trans_lt (hℓ₀ ℓ (by omega))
      ring)
  refine ⟨h, hh₁.trans hmem.1, ?_, hcut, E₀, f, hf, W, hW, fun f hf ↦ ?_⟩
  · rw [abs_lt]
    constructor <;> linarith [hmem.1, hmem.2]
  · rw [← two_mul_cost hd]
    exact hlow f hf

end LGT.Hypercubic

end
