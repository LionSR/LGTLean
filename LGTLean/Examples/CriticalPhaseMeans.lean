/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryCriticalTorus
import LGTLean.Net.PhaseDerivative

/-!
# Critical finite-volume means and phase derivatives

For the square torus at the large abelian endpoint, compare the part of the FK
law admitting a given nonidentity twist with a free box, and the remaining part with the
same box wired. The bounds hold simultaneously for every such twist.
They also control the change of each restricted partition sum when the spatial
coupling varies, uniformly in the discretization. The magnetic coupling can depend on the side.
Determining absolute trace weights requires further control across sizes.
-/

open Filter Finset LGT.Clusters LGT.HomogeneousClusters LGT.BadChains LGT.DecisionTree

noncomputable section

namespace LGT.AbelianPotts

open SpaceTime HistoryCells AbelianFields

/-- The box comparisons and the two derivative estimates on all sufficiently
large even tori, throughout the indicated magnetic interval before refining the time mesh. -/
def CriticalMeans (G : Type*) [CommGroup G] [Fintype G] (a B : ℝ) : Prop :=
  ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ∀ b : ℝ, a < b → b ≤ B →
    ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
    let L := 2 * ℓ
    let R := L / 32
    let n := 4 * (L / 64 + 1) + 4
    PhaseBounds (Dual G) (2 * ℓ) r (Fintype.card G) a b R n (Real.exp (-(L : ℝ) / 64)) ∧
    PhaseRates (Dual G) (2 * ℓ) r (Fintype.card G) a b (R + n)
      (L ^ 3 * ((1 + 6 * a * (1 + 6 * a)) * Real.exp (-(L : ℝ) / 128)))

/-- **Single-box comparison for both phase derivatives.** The same cutoff is used
for the exploration and the resampling estimates. -/
theorem criticalMeans_of_large {G : Type*} [CommGroup G] [Fintype G]
    {p a B : ℝ} (hp : 1 ≤ p) (hG : IsLargeOrderFor (Fintype.card G) p)
    (h : a = p * (4 * Real.log (Fintype.card G))) (hB : 0 < B) : CriticalMeans G a B := by
  classical
  have ha := hG.positive hp h
  filter_upwards [eventually_control hp hG h hB,
    tendsto_two_mul.eventually (eventually_mixedBound_le_range (Fintype.card G)),
    eventually_ge_atTop 128] with ℓ hℓ hm hsize inst b hb hb'
  filter_upwards [hℓ b hb hb'] with r hr inst'
  let L := 2 * ℓ
  let R := L / 32
  let K := L / 64
  let n := 4 * (K + 1) + 4
  have hK : 1 ≤ K := by unfold K L; omega
  have hR : 3 < R := by unfold R L; omega
  have hsize' : 2 * (2 * n + 2 * (R + n + 1)) < 2 * ℓ := by unfold n R K L; omega
  have hq : (0 : ℝ) < Fintype.card G := by positivity
  have hmix : SpaceTime.prob (Dual G) (Fintype.card G) a b r (Mixed (ℓ := ℓ) (r := r) K) ≤
      Real.exp (-(L : ℝ) / 64) :=
    ((hr.2 (fun O ↦ if Mixed K O then 1 else 0) (fun O ↦ by split <;> norm_num)).trans
      (mul_le_mul_of_nonneg_left (historyMean_mixed_le hK (by unfold K L; omega) hr.1)
        (by positivity))).trans (hm K le_rfl (by unfold K L; omega))
  have hb0 := ha.trans hb
  have h := phaseBounds_of_mixed ha hb0 hq hsize' (Nat.le_add_right _ 4) hmix
  refine ⟨h, ?_⟩
  have he : Real.exp (L / 128) * Real.exp (-(L : ℝ) / 64) +
      (6 * a) * (1 + 6 * a) / Real.exp (L / 128) =
      (1 + 6 * a * (1 + 6 * a)) * Real.exp (-(L : ℝ) / 128) := by
    rw [← Real.exp_add, div_eq_mul_inv _ (Real.exp _), ← Real.exp_neg,
      show (L : ℝ) / 128 + -(L : ℝ) / 64 = -(L : ℝ) / 128 by ring, neg_div, add_mul, one_mul]
  have h1 := h.rates hq ha hb0 (Real.exp_pos (L / 128)) hR
  change PhaseRates _ _ _ _ _ _ _ ((L : ℝ) ^ 3 * _) at h1
  rw [he] at h1
  exact h1

end LGT.AbelianPotts

end
