/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.StringOscillation
import LGTLean.Reduction.StripStringBreaking

/-!
# The oscillation of a string of fermions with any number of colours

The theorems of `LGT.StringBreaking.IsModel` on all times for the chains of Young diagrams between
two static charges. The number of links with flux (`LGT.StripString.fluxNumber`) is `2 m + 1` in the
string and zero in the broken string, and a hop changes it by at most one, because it changes the
flux of one link only.

* `LGT.StripString.exists_rabi`: the formula of Rabi near the resonance.
* `LGT.StripString.exists_oscillation`: at the resonance the string breaks and forms again, with a
  frequency that is bounded from both sides.

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset

namespace LGT

namespace StripString

open StripPaths TwoLevel

noncomputable section

variable {N m : ℕ}

open Classical in
/-- The number of the links with flux between the vertices `1, …, 2 m + 2`. -/
def fluxNumber (m : ℕ) (x : ℕ → Finset (Fin N)) : ℕ :=
  #{v ∈ Ico 2 (2 * m + 3) | ∃ r s, count x v r ≠ count x v s}

/-- A hop changes the flux of one link only. -/
theorem fluxNumber_le_of_hopMatrix {v : ℕ} {x y : Chains N m}
    (h : hopMatrix N (2 * m + 4) (m + 2) v y x ≠ 0) :
    fluxNumber m y.val ≤ fluxNumber m x.val + 1 ∧ fluxNumber m x.val ≤ fluxNumber m y.val + 1 := by
  classical
  have h1 : ∀ w, w ≠ v + 1 → count y.val w = count x.val w := fun w hw ↦ by
    rw [hopMatrix, Matrix.of_apply] at h
    obtain ⟨r, -, hr⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h1, h2⟩ := rowHop_ne_zero hr
    funext s
    rw [h2, count_up h1, ite_eq_right (by tauto), add_zero]
  have key : ∀ x y : ℕ → Finset (Fin N), (∀ w, w ≠ v + 1 → count y w = count x w) →
      fluxNumber m y ≤ fluxNumber m x + 1 := fun x y hxy ↦ by
    refine (card_le_card (t := insert (v + 1) ({w ∈ Ico 2 (2 * m + 3) |
      ∃ r s, count x w r ≠ count x w s} : Finset ℕ)) fun w hw ↦ ?_).trans (card_insert_le _ _)
    obtain ⟨g1, g2⟩ := mem_filter.1 hw
    by_cases hv : w = v + 1
    · exact mem_insert.2 (.inl hv)
    · rw [hxy w hv] at g2
      exact mem_insert.2 (.inr (mem_filter.2 ⟨g1, g2⟩))
  exact ⟨key _ _ h1, key _ _ fun w hw ↦ (h1 w hw).symm⟩

variable [NeZero N]

theorem fluxNumber_string (hN : 2 ≤ N) : fluxNumber m (step N m 0).val = 2 * m + 1 := by
  classical
  rw [fluxNumber, filter_true_of_mem fun v hv ↦ ?_, Nat.card_Ico]
  · omega
  have hv := mem_Ico.1 hv
  refine ⟨0, ⟨1, hN⟩, ?_⟩
  have h1 : (⟨1, hN⟩ : Fin N) ≠ 0 := fun h ↦ by simp [Fin.ext_iff] at h
  rw [coe_step (by omega), count_pathVal (by omega) (by omega) (by omega),
    count_pathVal (by omega) (by omega) (by omega), ite_eq_left rfl, ite_eq_right h1]
  simp [pathBox]

theorem fluxNumber_broken : fluxNumber m (step N m (2 * m + 1)).val = 0 := by
  classical
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv ↦ ?_)
  have hv := mem_Ico.1 hv
  push Not
  intro r s
  have h3 : pathBox (2 * m + 1) v = 0 := by rw [pathBox, ite_eq_right (by omega)]
  rw [coe_step le_rfl, count_pathVal le_rfl (by omega) (by omega),
    count_pathVal le_rfl (by omega) (by omega), h3, ite_self, ite_self]

theorem fluxNumber_le_of_hops {w : ℕ → ℝ} {x y : sector N m} (h : hops N m w x y ≠ 0) :
    fluxNumber m x.val.val ≤ fluxNumber m y.val.val + 1 := by
  rw [hops_apply] at h
  obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases h1 : hopMatrix N (2 * m + 4) (m + 2) v x.val y.val = 0
  · rw [h1, zero_add] at hv
    exact (fluxNumber_le_of_hopMatrix (right_ne_zero_of_mul hv)).2
  · exact (fluxNumber_le_of_hopMatrix h1).1

/-- **The formula of Rabi for the string**, for `N ≥ 2` colours and `|2 M - (2 m + 1) a₀| ≤ a₀ / 4`,
with `a₀` the energy of the string on one link. -/
theorem exists_rabi (hN : 2 ≤ N) (hm : 1 ≤ m) (hB : HopBound N m) {a a₀ : ℝ} (ha : 0 ≤ a)
    (ha₀ : a * boxEnergy N = a₀) (ha' : 0 < a₀) {w : ℕ → ℝ} {θ M : ℝ}
    (hw₀ : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → 0 < w v) (hw : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → w v ≤ θ)
    (hθ : N * θ ≤ a₀ / 20) (hM : |2 * M - (2 * m + 1 : ℕ) * a₀| ≤ a₀ / 4) :
    ∃ Ω δ : ℝ, 0 ≤ Ω ∧ |δ - (2 * M - (2 * m + 1 : ℕ) * a₀)| ≤ 108 * (N * θ) ^ 2 / a₀ ∧ ∀ t : ℝ,
      |‖NormedSpace.exp ((t : ℂ) • (-Complex.I •
        (StringBreaking.ham (fun x : sector N m ↦ electric m a x.val.val)
          (fun x ↦ (quarkNumber m x.val.val : ℝ)) (hops N m w) M).map Complex.ofReal))
            (sectorStep N m (2 * m + 1)) (sectorStep N m 0)‖ ^ 2 -
        Ω ^ 2 / (Ω ^ 2 + δ ^ 2 / 4) * Real.sin (√(Ω ^ 2 + δ ^ 2 / 4) * t) ^ 2| ≤
          288 * (N * θ / a₀) ^ 2 ∧
      |‖NormedSpace.exp ((t : ℂ) • (-Complex.I •
        (StringBreaking.ham (fun x : sector N m ↦ electric m a x.val.val)
          (fun x ↦ (quarkNumber m x.val.val : ℝ)) (hops N m w) M).map Complex.ofReal))
            (sectorStep N m 0) (sectorStep N m 0)‖ ^ 2 -
        (1 - Ω ^ 2 / (Ω ^ 2 + δ ^ 2 / 4) * Real.sin (√(Ω ^ 2 + δ ^ 2 / 4) * t) ^ 2)| ≤
          576 * (N * θ / a₀) ^ 2 := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hθpos : 0 < θ := (hw₀ 1 le_rfl (by omega)).trans_le (hw 1 le_rfl (by omega))
  exact (isModel hN hm hB ha ha₀ ha' (fun v h1 h2 ↦ (hw₀ v h1 h2).le) hw).exists_rabi (by omega) ha'
    (by positivity) hθ hM fun hφ h0 ↦ groundState_pos hw₀ hφ h0

/-- **At the resonance the string breaks and forms again**, for `N ≥ 2` colours, with the
probabilities `sin² (Ω t)` and `cos² (Ω t)` up to an error of the second order at all times, and
with

`θ₁ (θ₁ / (5 M))^{k - 1} / (2 k) ≤ Ω ≤ 2 a₀ (6 N θ / (a₀ - 12 N θ))^k`,

`θ₁ = θ₀ / √N`, `k = 2 m + 1`. -/
theorem exists_oscillation (hN : 2 ≤ N) (hm : 1 ≤ m) (hB : HopBound N m) {a a₀ : ℝ} (ha : 0 ≤ a)
    (ha₀ : a * boxEnergy N = a₀) (ha' : 0 < a₀) {w : ℕ → ℝ} {θ₀ θ : ℝ} (hθ₀ : 0 < θ₀)
    (hw₀ : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → θ₀ ≤ w v) (hw : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → w v ≤ θ)
    (hθ : N * θ ≤ a₀ / 20) :
    ∃ M Ω : ℝ, |2 * M - (2 * m + 1 : ℕ) * a₀| ≤ 40 * (N * θ) ^ 2 / a₀ ∧
      θ₀ / √N * (θ₀ / √N / (5 * M)) ^ (2 * m) / (2 * (2 * m + 1 : ℕ)) ≤ Ω ∧
      Ω ≤ 2 * a₀ * (6 * (N * θ) / (a₀ - 12 * (N * θ))) ^ (2 * m + 1) ∧ ∀ t : ℝ,
      |‖NormedSpace.exp ((t : ℂ) • (-Complex.I •
        (StringBreaking.ham (fun x : sector N m ↦ electric m a x.val.val)
          (fun x ↦ (quarkNumber m x.val.val : ℝ)) (hops N m w) M).map Complex.ofReal))
            (sectorStep N m (2 * m + 1)) (sectorStep N m 0)‖ ^ 2 - Real.sin (Ω * t) ^ 2| ≤
          288 * (N * θ / a₀) ^ 2 ∧
      |‖NormedSpace.exp ((t : ℂ) • (-Complex.I •
        (StringBreaking.ham (fun x : sector N m ↦ electric m a x.val.val)
          (fun x ↦ (quarkNumber m x.val.val : ℝ)) (hops N m w) M).map Complex.ofReal))
            (sectorStep N m 0) (sectorStep N m 0)‖ ^ 2 - Real.cos (Ω * t) ^ 2| ≤
          576 * (N * θ / a₀) ^ 2 := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hθpos : 0 < θ := hθ₀.trans_le ((hw₀ 1 le_rfl (by omega)).trans (hw 1 le_rfl (by omega)))
  have hpos : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → 0 < w v := fun v h1 h2 ↦ hθ₀.trans_le (hw₀ v h1 h2)
  exact (isModel hN hm hB ha ha₀ ha' (fun v h1 h2 ↦ (hpos v h1 h2).le) hw).exists_oscillation
    (by omega) (by omega) ha' (by positivity) hθ (θ₀ := θ₀ / √N) (by positivity)
    (p := sectorStep N m) sectorStep_injOn rfl rfl
    (fun i hi ↦ hops_step_ge hθ₀ hw₀ hi) (fun {M} hM i hi ↦ electric_add_le ha ha₀ hM hi)
    (F := fun x ↦ fluxNumber m x.val.val) (fluxNumber_string hN) fluxNumber_broken
    (fun _ _ ↦ fluxNumber_le_of_hops) fun hφ h0 ↦ groundState_pos hpos hφ h0

end

end StripString

end LGT
