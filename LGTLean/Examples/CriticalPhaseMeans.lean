/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LargeAbelianTwoPhases
import LGTLean.Net.PhaseDerivative

/-!
# Critical finite-volume means and phase derivatives

For the square torus at the large abelian endpoint, compare the part of the FK
law admitting a given nonidentity twist with two free boxes, and the remaining
part with two wired boxes. The bounds hold simultaneously for every such twist.
They also control the change of each restricted partition sum when the spatial
coupling varies, uniformly in the discretization. Comparing the box means with
each other and integrating to determine absolute trace weights are further steps.
-/

open Filter Finset

noncomputable section

namespace LGT.AbelianPotts

open SpaceTime HistoryCells AbelianFields

/-- The box comparisons and the two derivative estimates on all sufficiently
large even tori, uniformly as the time mesh goes to zero at each size. -/
def CriticalMeans (G : Type*) [CommGroup G] [Fintype G] (a b : ℝ) : Prop :=
  ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
    let L := 2 * ℓ
    let R := L / 32
    let n := 4 * (R + 1) + 4
    PhaseBounds (Dual G) (2 * ℓ) r (Fintype.card G) a b R n (Real.exp (-(L : ℝ) / 64)) ∧
    PhaseRates (Dual G) (2 * ℓ) r (Fintype.card G) a b R n
      (L ^ 3 * ((1 + 6 * a * (1 + 6 * a)) * Real.exp (-(L : ℝ) / 128)))

theorem Separated.criticalMeans {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {a b : ℝ} (H : Separated G a b) (ha : 0 < a) (hb : 0 < b) : CriticalMeans G a b := by
  filter_upwards [H, eventually_ge_atTop 64] with ℓ hℓ hsize inst
  filter_upwards [hℓ.1] with r hr inst'
  let L := 2 * ℓ
  let R := L / 32
  have hR : 3 ≤ R := by unfold R L; omega
  have hsize' : 2 * (2 * (4 * (R + 1) + 4) + 2 * (R + 1)) < 2 * ℓ := by unfold R L; omega
  have hq : (0 : ℝ) < Fintype.card G := by positivity
  have h := phaseBounds_of_mixed ha hb hq hsize' (Nat.le_add_right _ 4) hr
  refine ⟨h, ?_⟩
  have he : Real.exp (L / 128) * Real.exp (-(L : ℝ) / 64) +
      (6 * a) * (1 + 6 * a) / Real.exp (L / 128) =
      (1 + 6 * a * (1 + 6 * a)) * Real.exp (-(L : ℝ) / 128) := by
    rw [← Real.exp_add, div_eq_mul_inv _ (Real.exp _), ← Real.exp_neg,
      show (L : ℝ) / 128 + -(L : ℝ) / 64 = -(L : ℝ) / 128 by ring, neg_div, add_mul, one_mul]
  have h1 := h.rates hq ha hb (Real.exp_pos (L / 128)) hR
  change PhaseRates _ _ _ _ _ _ _ _ ((L : ℝ) ^ 3 * _) at h1
  rw [he] at h1
  exact h1

/-- **Local comparisons and phase derivatives exactly at the end of topological
order.** The same scale works for all three temperatures of the trace test. -/
theorem exists_critical_means : ∃ q₀ : ℕ,
    ∀ (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∃ lam : ℝ, 0 < lam ∧ |2 * lam - 1| ≤ 4 / √(Fintype.card G) ∧
      ∀ a b : ℝ, 0 < a → 0 < b → (a < lam * b → HasTopologicalOrder G a b) ∧
        (lam * b < a → ¬HasTopologicalOrder G a b) ∧ (a = lam * b → ∃ s : ℝ, 0 < s ∧
          FreeClustersDecay (Dual G) 2 (Fintype.card (Dual G)) (s * a) (s * b) ∧
            WiredBadDecays (Dual G) 2 (Fintype.card (Dual G)) (s * a) (s * b) ∧
            ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
              CriticalMeans G (k * (s * a)) (k * (s * b))) := by
  obtain ⟨q₀, h⟩ := exists_two_phases_and_separation
  refine ⟨q₀, fun G _ _ _ hG ↦ ?_⟩
  obtain ⟨lam, hp, hl, h₁⟩ := h G hG
  refine ⟨lam, hp, hl, fun a b ha hb ↦ ?_⟩
  obtain ⟨h₂, h₃, h₄⟩ := h₁ a b ha hb
  refine ⟨h₂, h₃, fun he ↦ ?_⟩
  obtain ⟨s, hs, hf, hw, h₅⟩ := h₄ he
  exact ⟨s, hs, hf, hw, fun k hk hk' ↦ (h₅ k hk hk').criticalMeans (by positivity) (by positivity)⟩

end LGT.AbelianPotts

end
