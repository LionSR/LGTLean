/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryTilt
import LGTLean.Examples.LargeGroupGap

/-!
# Tilting in a window of width inverse to the side

The magnetic coupling may now depend on the side. The surface estimate on
the eigenvalue and the entropy of the time trace both cost order `L²` in
the log partition sum. A tilt of order `1/L` across the density gap pays for
both. Only the threshold for the time mesh depends on the individual torus.
-/

open Filter Topology LGT.LinkPotential

noncomputable section

namespace LGT.HistoryCells

open GroupElement TorusDensity

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ : ℕ} [NeZero ℓ]
  {a b c B : ℝ} {e : ℝ → ℝ}

/-- The limiting physical ground energy per plaquette. -/
def IsBulkEnergy (G : Type*) [Group G] [Fintype G] [DecidableEq G] (a : ℝ)
    (e : ℝ → ℝ) : Prop :=
  ∀ b, 0 ≤ b → ∀ E : ℕ → ℝ, (∀ (M : ℕ) [NeZero M], 2 ≤ M →
    ∃ φ, IsGroundState (G := G) (L := M) a b (E M) φ) →
    Tendsto (fun M ↦ E M / (M : ℝ) ^ 2) atTop (𝓝 (e b))

/-- Uniform surface correction for the ratio of two history sums. -/
theorem IsBulkEnergy.sum_le (he : IsBulkEnergy G a e) (ha : 0 < a)
    (hb : b ∈ Set.Icc 0 B) (hc : c ∈ Set.Icc 0 B) (ℓ : ℕ) [NeZero ℓ] :
    ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      ∑ g : Site ℓ r → G, tilted ((r : ℝ)⁻¹ * (a / Fintype.card G)) c g ≤
        Real.exp (((c - b) - (e c - e b)) * (2 * ℓ) ^ 3 +
          4 * (B + Real.log (Fintype.card G)) * (2 * ℓ) ^ 2 + 2) *
          ∑ g : Site ℓ r → G, tilted ((r : ℝ)⁻¹ * (a / Fintype.card G)) b g := by
  obtain ⟨E, hE⟩ := exists_groundEnergies G a
  let l := fun x (L : ℕ) ↦ 2 * a * L ^ 2 + x * L ^ 2 - E x L
  have ht : ∀ x, ∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      IsTop a (fun h ↦ x * flatNumber L h) (l x L) φ := fun x L _ ↦ by
    obtain ⟨φ, hφ⟩ := hE x L
    exact hφ.isTop ha
  have hL : 2 ≤ 2 * ℓ := by have := NeZero.pos ℓ; omega
  have hs : ∀ x ∈ Set.Icc 0 B, |E x (2 * ℓ) - e x * (2 * (ℓ : ℝ)) ^ 2| ≤
      B * (2 * (2 * ℓ)) := by
    intro x hx
    have H := abs_energy_sub_le_of_tendsto ha hx.1 (fun M _ _ ↦ hE x M)
      (he x hx.1 _ (fun M _ _ ↦ hE x M)) hL
    push_cast at H
    have hℓ : (1 : ℝ) ≤ ℓ := by exact_mod_cast NeZero.pos ℓ
    exact H.trans (mul_le_mul hx.2 (by linarith) (by linarith) (hx.1.trans hx.2))
  filter_upwards [eventually_sum_le ha (ht b) (ht c) ℓ] with r hr inst
  refine hr.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (Finset.sum_nonneg fun g _ ↦ tilted_nonneg (by positivity) _ g))
  dsimp only [l]
  push_cast
  have hL' : 0 ≤ 2 * (ℓ : ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hs c hc)).1 hL',
    mul_le_mul_of_nonneg_left (abs_le.mp (hs b hb)).2 hL']

private theorem pay_surface {L d u : ℝ} (hL : 1 ≤ L) (hd : 32 * (u + 1) ≤ d * L)
    (hu : 0 ≤ u) : 4 * u * L ^ 2 + 2 ≤ d / 4 * L ^ 3 - L ^ 2 := by
  linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg L),
    mul_nonneg hu (sq_nonneg L), one_le_pow₀ hL (n := 2)]

open scoped Classical in
/-- On the high magnetic side the histories with few flat plaquettes are rare. -/
theorem IsBulkEnergy.low_le (he : IsBulkEnergy G a e) (ha : 0 < a)
    (hb : b ∈ Set.Icc 0 B) (hc : c ∈ Set.Icc 0 B) (hcb : c < b)
    (hs : e b - e c ≤ 1 / 4 * (b - c))
    (hd : 32 * (B + Real.log (Fintype.card G) + 1) ≤ (b - c) * (2 * ℓ)) :
    ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], ∀ b₁, b ≤ b₁ → b₁ ≤ b + (b - c) →
      ∑ g : Site ℓ r → G, (if flatDensity g ≤ 1 / 4 then
        tilted ((r : ℝ)⁻¹ * (a / Fintype.card G)) b₁ g else 0) ≤
          Real.exp (-((2 * ℓ : ℝ) ^ 2)) *
            ∑ g : Site ℓ r → G, tilted ((r : ℝ)⁻¹ * (a / Fintype.card G)) b₁ g := by
  filter_upwards [he.sum_le ha hb hc ℓ] with r h7 inst b₁ h8 h9
  have hx : 0 ≤ (r : ℝ)⁻¹ * (a / Fintype.card G) := by positivity
  refine (sum_low_le hx (hcb.le.trans h8)).trans ?_
  refine (mul_le_mul_of_nonneg_left (h7.trans (mul_le_mul_of_nonneg_left (sum_tilted_mono hx h8)
    (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (Finset.sum_nonneg fun g _ ↦ tilted_nonneg hx _ g)
  have hcub : 0 ≤ (2 * ℓ : ℝ) ^ 3 := by positivity
  have hL : 1 ≤ 2 * (ℓ : ℝ) := by exact_mod_cast (show 1 ≤ 2 * ℓ by have := NeZero.pos ℓ; omega)
  have hu := add_nonneg (hb.1.trans hb.2)
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos : 1 ≤ (Fintype.card G : ℝ)))
  linarith only [pay_surface hL hd hu, mul_le_mul_of_nonneg_right hs hcub,
    mul_le_mul_of_nonneg_right h9 hcub]

open scoped Classical in
/-- On the low magnetic side the histories with many flat plaquettes are rare. -/
theorem IsBulkEnergy.high_le (he : IsBulkEnergy G a e) (ha : 0 < a)
    (hb : b ∈ Set.Icc 0 B) (hc : c ∈ Set.Icc 0 B) (hbc : b < c)
    (hs : 3 / 4 * (c - b) ≤ e c - e b)
    (hd : 32 * (B + Real.log (Fintype.card G) + 1) ≤ (c - b) * (2 * ℓ)) :
    ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], ∀ b₁, b₁ ≤ b → b - (c - b) / 2 ≤ b₁ →
      ∑ g : Site ℓ r → G, (if 3 / 4 ≤ flatDensity g then
        tilted ((r : ℝ)⁻¹ * (a / Fintype.card G)) b₁ g else 0) ≤
          Real.exp (-((2 * ℓ : ℝ) ^ 2)) *
            ∑ g : Site ℓ r → G, tilted ((r : ℝ)⁻¹ * (a / Fintype.card G)) b₁ g := by
  filter_upwards [he.sum_le ha hb hc ℓ] with r h7 inst b₁ h8 h9
  have hx : 0 ≤ (r : ℝ)⁻¹ * (a / Fintype.card G) := by positivity
  refine (sum_high_le hx (h8.trans hbc.le)).trans ?_
  refine (mul_le_mul_of_nonneg_left (h7.trans (mul_le_mul_of_nonneg_left (sum_tilted_le hx h8)
    (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (Finset.sum_nonneg fun g _ ↦ tilted_nonneg hx _ g)
  have hcub : 0 ≤ (2 * ℓ : ℝ) ^ 3 := by positivity
  have hL : 1 ≤ 2 * (ℓ : ℝ) := by exact_mod_cast (show 1 ≤ 2 * ℓ by have := NeZero.pos ℓ; omega)
  have hu := add_nonneg (hb.1.trans hb.2)
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos : 1 ≤ (Fintype.card G : ℝ)))
  linarith only [pay_surface hL hd hu, mul_le_mul_of_nonneg_right hs hcub,
    mul_le_mul_of_nonneg_right h9 hcub, mul_le_mul_of_nonneg_right hbc.le hcub]

end LGT.HistoryCells

end
