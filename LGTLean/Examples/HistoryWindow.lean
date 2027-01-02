/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryTilt
import LGTLean.Examples.LargeGroupGap

/-!
# The density of flat plaquettes at a distance `O(1/L)` from the transition

Let `G` be a finite group of order `q`, and let `H = a ∑_e (1 - P_e) + b ∑_p (1 - Q_p)` be the
Hamiltonian of the pure gauge theory on a square torus, where `P_e` projects the link `e` on zero
electric flux and `Q_p` projects the plaquette `p` on trivial holonomy. The trace `tr e^{-2ℓ H}`
on the torus of side `2 ℓ` is approximated by a sum over histories: the values `g : Site ℓ r → G`
of all links at the `2 ℓ r` times of a closed time circle, with `r` steps in a unit of time. The
weight of a history at the magnetic coupling `b` is `tilted (a / (r q)) b g`, and its flat density
`Y` is the fraction of the pairs (plaquette, time) with trivial holonomy (`flatDensity`). Let
`e(b)` be the limit of the ground-state energy per plaquette (`IsBulkEnergy`).

Write `L = 2 ℓ`, `Z_b` for the sum of the weights, and let `a > 0` and `0 ≤ b, c ≤ B`. For all large
`r`

    Z_c ≤ exp (((c - b) - (e(c) - e(b))) L³ + 4 (B + log q) L² + 2) Z_b.

Here the finite-size corrections of the energy and the number of states cost only terms of order
`L²`. Hence, if `e` has a slope at most `1/4` between `c` and `b > c`, and
`(b - c) L ≥ 32 (B + log q + 1)`, then the histories with `Y ≤ 1/4` have at most the fraction
`e^{-L²}` of the weight at the couplings in `[b, 2 b - c]`. Likewise, if `e` has a slope at least
`3/4` between `b` and `c > b`, and `c - b` satisfies the same condition, the histories with
`Y ≥ 3/4` have at most this fraction at the couplings in `[b - (c - b) / 2, b]`. Thus the distance
of the coupling from a corner of `e` can be as small as a constant divided by `L`. The bound on `r`
depends on `ℓ`.

## Main definitions

* `LGT.HistoryCells.IsBulkEnergy`: the energy per plaquette.

## Main results

* `LGT.HistoryCells.IsBulkEnergy.sum_le`, `LGT.HistoryCells.IsBulkEnergy.low_le`,
  `LGT.HistoryCells.IsBulkEnergy.high_le`.
-/

open Filter Topology LGT.LinkPotential

noncomputable section

namespace LGT.HistoryCells

open GroupElement TorusDensity

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ : ℕ} [NeZero ℓ]
  {a b c B : ℝ} {e : ℝ → ℝ}

/-- For every `b ≥ 0`, `e b` is the limit, as `M → ∞`, of the gauge-invariant ground-state energy at
the couplings `a`, `b` on the `M × M` torus, divided by the number `M²` of plaquettes. -/
def IsBulkEnergy (G : Type*) [Group G] [Fintype G] [DecidableEq G] (a : ℝ)
    (e : ℝ → ℝ) : Prop :=
  ∀ b, 0 ≤ b → ∀ E : ℕ → ℝ, (∀ (M : ℕ) [NeZero M], 2 ≤ M →
    ∃ φ, IsGroundState (G := G) (L := M) a b (E M) φ) →
    Tendsto (fun M ↦ E M / (M : ℝ) ^ 2) atTop (𝓝 (e b))

/-- For `b, c ∈ [0, B]` and all sufficiently large `r`, the sum of the weights at `c` is at most
`exp (((c - b) - (e c - e b)) (2 ℓ)³ + 4 (B + log q) (2 ℓ)² + 2)` times that at `b`. -/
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
/-- **Few flat plaquettes are improbable above an interval of small slope.** Let `c < b` in `[0, B]`
with `e b - e c ≤ (b - c) / 4` and `32 (B + log q + 1) ≤ (b - c) 2 ℓ`. For all sufficiently large
`r` and all couplings `b₁ ∈ [b, 2 b - c]`, the histories of flat density at most `1/4` have at most
the fraction `e^{-(2 ℓ)²}` of the total weight. -/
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
/-- **Many flat plaquettes are improbable below an interval of large slope.** Let `b < c` in
`[0, B]` with `e c - e b ≥ (3/4) (c - b)` and `32 (B + log q + 1) ≤ (c - b) 2 ℓ`. For all
sufficiently large `r` and all couplings `b₁ ∈ [b - (c - b) / 2, b]`, the histories of flat density
at least `3/4` have at most the fraction `e^{-(2 ℓ)²}` of the total weight. -/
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
