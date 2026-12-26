/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BilayerDimer.FluxCount

/-!
# Strong fragmentation of the bilayer dimer model at a given flux density

For the bilayer dimer model of arXiv:2011.10055v1 on a cylinder with open ends and even
circumference `2 r ≥ 4`: for every `η > 0` there are `C` and `ρ < 1` such that for every length `X`
every fragment with a flux `|W| ≤ (1 - η) X` has at most the part `C ρ ^ X` of the states with the
flux `W` (`exists_card_fragment_le_flux`).

**Comparison with the source.** The source concludes strong fragmentation at finite flux density
(`main.tex`, lines 497-506; the figure has the circumference 6 and `W / X = 0.4`). The theorem is
this conclusion for the fragments, by another route. The source samples the values of the single
`Q_φ` and takes them as independent (line 491), and from this it concludes that every set of states
with given values of all `Q_φ` is exponentially small (line 506). That claim is stronger, since such
a set is a union of fragments. It is proved in `LGTLean/Models/BilayerDimer/LabelSets.lean`, for
fluxes proportional to the length. As in line 490 of the source, only the flux is fixed, and not the
second global charge `𝒬`.

For `W = 0` the source comes to the opposite conclusion; see
`LGTLean/Models/BilayerDimer/FluxFreeSector.lean`, where `𝒬` is fixed as well.

The constants depend on the circumference and on `η` and are not explicit. For `|W|` close to `X`
there are few states, and nothing is said.

**Proof.** With a weight `u ^ W` for every state, a fragment has an exponentially small part of the
sum of all weights (`exists_card_fragment_mul_le`). For the right `u` the states with the flux `W`
have a part of this sum that is not exponentially small (`exists_weight`).
-/

open Finset
open scoped NNReal

namespace LGT.BilayerDimer

variable {r : ℕ} [NeZero r]

/-- **Strong fragmentation at every flux density below the largest one**, on a cylinder of even
circumference `2 r ≥ 4`: every fragment is exponentially small compared with the states of the same
flux. -/
theorem exists_card_fragment_le_flux (hr : 2 ≤ r) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (X : ℕ) (s : State X (2 * r)),
      |(flux X s.val 0 : ℝ)| ≤ (1 - η) * X → ((fragment s).ncard : ℝ) ≤
        C * ρ ^ X * #{s' : State X (2 * r) | flux X s'.val 0 = flux X s.val 0} := by
  classical
  obtain ⟨V, hV⟩ := exists_weight r hη hη1
  obtain ⟨C₁, ρ, h0, h1, h⟩ := exists_card_fragment_mul_le hr V
  -- one half of the decay pays for the comparison
  have hσ0 : 0 < √ρ := Real.sqrt_pos.2 h0
  have hσ1 : √ρ < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using h1
  obtain ⟨C₂, X₀, hC₂, hW⟩ := hV (√ρ) hσ0 hσ1
  refine ⟨|C₁| * C₂ + (√ρ ^ X₀)⁻¹, √ρ, hσ0, hσ1, fun X s hs ↦ ?_⟩
  have hN0 : (0 : ℝ) ≤ #{s' : State X (2 * r) | flux X s'.val 0 = flux X s.val 0} :=
    Nat.cast_nonneg _
  by_cases hX : X₀ ≤ X
  · obtain ⟨u, hu, h2⟩ := hW X _ hX hs
    have h3 := h u hu X s
    have hu0 : (0 : ℝ) < u := by
      have := pos_iff_ne_zero.2 hu.ne_zero
      exact_mod_cast this
    have hZ : (0 : ℝ) ≤ stateSum u X false (noMask : Mask r) := NNReal.coe_nonneg _
    rw [← card_flux_eq] at h2
    have h4 : ((fragment s).ncard : ℝ) * (u : ℝ) ^ flux X s.val 0 ≤ |C₁| * C₂ * √ρ ^ X *
        #{s' : State X (2 * r) | flux X s'.val 0 = flux X s.val 0} *
          (u : ℝ) ^ flux X s.val 0 := by
      calc _ ≤ C₁ * ρ ^ X * stateSum u X false (noMask : Mask r) := h3
        _ ≤ |C₁| * ρ ^ X * stateSum u X false (noMask : Mask r) := by
            gcongr
            exact le_abs_self C₁
        _ = |C₁| * √ρ ^ X * (√ρ ^ X * stateSum u X false (noMask : Mask r)) := by
            have : ρ ^ X = √ρ ^ X * √ρ ^ X := by rw [← mul_pow, Real.mul_self_sqrt h0.le]
            rw [this]
            ring
        _ ≤ |C₁| * √ρ ^ X * (C₂ *
              (#{s' : State X (2 * r) | flux X s'.val 0 = flux X s.val 0} *
                (u : ℝ) ^ flux X s.val 0)) := by gcongr
        _ = _ := by ring
    refine (le_of_mul_le_mul_right h4 (zpow_pos hu0 _)).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have h2 : fragment s ⊆
        ↑({s' | flux X s'.val 0 = flux X s.val 0} : Finset (State X (2 * r))) := by
      intro s' h'
      have := congrFun (Connected.conserved h').1 0
      simpa using this.symm
    have h3 := Set.ncard_le_ncard h2 (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h3
    have h4 : (1 : ℝ) ≤ (|C₁| * C₂ + (√ρ ^ X₀)⁻¹) * √ρ ^ X := by
      calc (1 : ℝ) ≤ (√ρ ^ X₀)⁻¹ * √ρ ^ X := by
            rw [← div_eq_inv_mul, one_le_div (by positivity)]
            exact pow_le_pow_of_le_one hσ0.le hσ1.le (not_le.1 hX).le
        _ ≤ _ := by
            gcongr
            exact le_add_of_nonneg_left (by positivity)
    calc ((fragment s).ncard : ℝ)
        ≤ #{s' : State X (2 * r) | flux X s'.val 0 = flux X s.val 0} := by exact_mod_cast h3
      _ ≤ _ := le_mul_of_one_le_left hN0 h4

end LGT.BilayerDimer
