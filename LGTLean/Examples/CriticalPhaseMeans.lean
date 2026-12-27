/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryCriticalTorus
import LGTLean.Net.PhaseTraceRates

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

/-- The box comparisons and the two derivative estimates on even tori
with sides between `2ℓ` and `4ℓ`, throughout the given magnetic interval. -/
def PhaseMeansAt (G : Type*) [CommGroup G] [Fintype G] (ℓ : ℕ) (a B : ℝ) : Prop :=
  ∀ j : ℕ, ℓ ≤ j → j ≤ 2 * ℓ → ∀ [NeZero j],
    ∀ b : ℝ, a < b → b ≤ B →
    ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
    let L := 2 * ℓ
    let R := L / 32
    let n := 4 * (L / 64 + 1) + 4
    PhaseBounds (Dual G) (2 * j) r (Fintype.card G) a b R n (Real.exp (-(L : ℝ) / 64)) ∧
    PhaseRates (Dual G) (2 * j) r (Fintype.card G) a b (R + n)
      (((2 * j : ℕ) : ℝ) ^ 3 * ((1 + 6 * a * (1 + 6 * a)) * Real.exp (-(L : ℝ) / 128)))

/-- The box comparisons for all sufficiently large sizes. -/
def CriticalMeans (G : Type*) [CommGroup G] [Fintype G] (a B : ℝ) : Prop :=
  ∀ᶠ ℓ : ℕ in atTop, PhaseMeansAt G ℓ a B

/-- **Single-box comparison for both phase derivatives.** The same cutoff is used
for the exploration and the resampling estimates. -/
theorem phaseMeans_on {G : Type*} [CommGroup G] [Fintype G]
    {p B : ℝ} (hp : 1 ≤ p) (hG : IsLargeOrderFor (Fintype.card G) p) (hB : 0 < B) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ a ∈ Set.Icc (4 * Real.log (Fintype.card G))
      (p * (4 * Real.log (Fintype.card G))), PhaseMeansAt G ℓ a B := by
  classical
  have ht := (eventually_control_on hp hG hB).and
    (tendsto_two_mul.eventually (eventually_mixedBound_le_range (Fintype.card G)))
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp ht
  filter_upwards [eventually_ge_atTop j₀, eventually_ge_atTop 128] with ℓ hℓ hsize
  intro a ha0 j hj hj' inst b hb hb'
  have ha := lt_of_lt_of_le ((hG.mono hp).positive le_rfl (one_mul _).symm) ha0.1
  obtain ⟨hctrl, hm⟩ := hj₀ j (hℓ.trans hj)
  filter_upwards [hctrl a ha0 b hb hb'] with r hr inst'
  let L := 2 * ℓ
  let R := L / 32
  let K := L / 64
  let n := 4 * (K + 1) + 4
  have hK : 1 ≤ K := by unfold K L; omega
  have hR : 3 < R := by unfold R L; omega
  have hsize' : 2 * (2 * n + 2 * (R + n + 1)) < 2 * j := by unfold n R K L; omega
  have hq : (0 : ℝ) < Fintype.card G := by positivity
  have hLj : (L : ℝ) ≤ ((2 * j : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.mul_le_mul_left 2 hj)
  have hmix : SpaceTime.prob (Dual G) (Fintype.card G) a b r (Mixed (ℓ := j) (r := r) K) ≤
      Real.exp (-(L : ℝ) / 64) :=
    (((hr.2 (fun O ↦ if Mixed K O then 1 else 0) (fun O ↦ by split <;> norm_num)).trans
      (mul_le_mul_of_nonneg_left (historyMean_mixed_le hK (by unfold K L; omega) hr.1)
        (by positivity))).trans (hm K (by unfold K L; omega) (by unfold K L; omega))).trans
          (Real.exp_le_exp.mpr (by linarith only [hLj]))
  have hb0 := ha.trans hb
  have h := phaseBounds_of_mixed ha hb0 hq hsize' (Nat.le_add_right _ 4) hmix
  refine ⟨h, ?_⟩
  have he : Real.exp (L / 128) * Real.exp (-(L : ℝ) / 64) +
      (6 * a) * (1 + 6 * a) / Real.exp (L / 128) =
      (1 + 6 * a * (1 + 6 * a)) * Real.exp (-(L : ℝ) / 128) := by
    rw [← Real.exp_add, div_eq_mul_inv _ (Real.exp _), ← Real.exp_neg,
      show (L : ℝ) / 128 + -(L : ℝ) / 64 = -(L : ℝ) / 128 by ring, neg_div, add_mul, one_mul]
  have h1 := h.rates hq ha hb0 (Real.exp_pos (L / 128)) hR
  rw [he] at h1
  exact h1

theorem criticalMeans_of_large {G : Type*} [CommGroup G] [Fintype G]
    {p a B : ℝ} (hp : 1 ≤ p) (hG : IsLargeOrderFor (Fintype.card G) p)
    (h : a = p * (4 * Real.log (Fintype.card G))) (hB : 0 < B) : CriticalMeans G a B := by
  have hz : 0 < 4 * Real.log (Fintype.card G) :=
    (hG.mono hp).positive le_rfl (one_mul _).symm
  filter_upwards [phaseMeans_on (G := G) hp hG hB] with ℓ hℓ
  exact hℓ a ⟨le_trans (le_mul_of_one_le_left hz.le hp) h.ge, h.le⟩

/-- **Common phase derivatives in continuous time.** One number per phase works
for every nonidentity spacetime twist on every even torus of side between
`2ℓ` and `4ℓ`. The error is measured against the untwisted trace. -/
theorem CriticalMeans.trace {G : Type*} [CommGroup G] [Fintype G] {a B : ℝ}
    (H : CriticalMeans G a B) (ha : 0 < a) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ b : ℝ, a < b → b ≤ B → ∀ u : Bool,
      ∃ F ∈ Set.Icc (0 : ℝ) (6 * a), ∀ j : ℕ, ℓ ≤ j → j ≤ 2 * ℓ → ∀ [NeZero j],
        ∀ (γ : Fin 2 → Dual G) (k : Dual G), γ ≠ 1 ∨ k ≠ 1 →
          let D := phaseTrace (2 * j) γ k u a b
          |deriv D 0 - ((2 * j : ℕ) : ℝ) ^ 3 * F * D 0| ≤
            (((2 * j : ℕ) : ℝ) ^ 3 * ((1 + 6 * a * (1 + 6 * a)) *
              Real.exp (-((2 * ℓ : ℕ) : ℝ) / 128))) *
            twistedTrace (2 * j) (1 : Fin 2 → Dual G) 1 a b := by
  classical
  filter_upwards [H, eventually_ge_atTop 128] with ℓ hℓ hsize b hb hb' u
  let R := 2 * ℓ / 32 + (4 * (2 * ℓ / 64 + 1) + 4)
  obtain ⟨F, hF, -, h⟩ := exists_trace_coefficient (Dual G) ha (ha.trans hb)
    (by unfold R; omega : 3 < R) u
  refine ⟨F, hF, fun j hj hj' inst γ k hγ ↦ h (2 * j) (by unfold R; omega) _ ?_ γ k hγ⟩
  rw [card_dual]
  filter_upwards [hℓ j hj hj' b hb hb'] with r hr inst'
  exact hr.2

end LGT.AbelianPotts

end
