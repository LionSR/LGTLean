/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingGaugeLinear

/-!
# The finite criterion in the whole deconfined phase

If the energy of two static charges of the `ℤ₂` gauge theory in two dimensions is bounded for all
`a < l |β|`, the finite criterion for the decay of the correlations of the dual spins holds for all
`a < l |β|` (`LGT.GroupElement.hasFiniteCriterion_of_lt`): if it failed at one coupling, there would
be linear confinement at slightly larger ones (`LGT.GroupElement.hasLinearEnergyLimit_of_not`).

So there is one number `l ∈ (0, ∞)` with the finite criterion below and linear confinement above
(`LGT.GroupElement.exists_sharp_criterion`); it is the number of
`LGT.GroupElement.exists_sharp_zeroTemperature_transition`.
-/

open LGT.YangMills LGT.Ising

noncomputable section

namespace LGT.GroupElement

/-- A bounded energy excludes linear confinement on large tori. -/
theorem HasBoundedEnergy.not_hasLinearEnergyLimit {a β : ℝ} (h : HasBoundedEnergy a β) :
    ¬ HasLinearEnergyLimit a β := by
  rintro ⟨σ, hσ, h'⟩
  obtain ⟨C, h⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt (C / σ)
  obtain ⟨L₀, h'⟩ := h' (n + 1)
  set L := L₀ + 2 * (n + 1) + 1 with hL
  set x : Fin 2 → ZMod L := 0 with hx
  set y : Fin 2 → ZMod L := Pi.single 0 ((n + 1 : ℕ) : ZMod L) with hy
  have hd : latticeDist y x = n + 1 := by
    rw [latticeDist_comm, latticeDist, Fin.sum_univ_two]
    have h1 : torusDist (x 0) (y 0) = n + 1 := by
      have h2 := torusDist_add_natCast (0 : ZMod L) (n := n + 1) (by omega)
      rwa [zero_add] at h2
    have h2 : torusDist (x 1) (y 1) = 0 := torusDist_self _
    rw [h1, h2]
  have hxy : x ≠ y := fun h ↦ by
    rw [h, latticeDist_self] at hd
    omega
  obtain ⟨J₀, J, _, _, φ₀, φ, ω₀, ω, h₀, h₁⟩ := exists_torusEnergies_two 2 L a β x y
  have := nonempty_of_isTorusEnergies h₀
  have := nonempty_of_isTorusPairEnergies hxy h₁
  obtain ⟨E₀, hE₀⟩ := exists_isLeast_range ω₀
  obtain ⟨E₁, hE₁⟩ := exists_isLeast_range ω
  have h1 := h L hxy h₀ h₁ E₀ E₁ hE₀ hE₁
  have h2 := h' L (by omega) hxy hd.le h₀ h₁ E₀ E₁ hE₀ hE₁
  rw [hd] at h2
  rw [div_lt_iff₀ hσ] at hn
  push_cast at h2
  nlinarith

/-- **The finite criterion holds in the whole deconfined phase.** -/
theorem hasFiniteCriterion_of_lt {l : ℝ} (hl : ∀ {a β : ℝ}, 0 < a → β < 0 → a < l * |β| →
    HasBoundedEnergy a β) {a β : ℝ} (ha : 0 < a) (hβ : β < 0) (h : a < l * |β|) :
    HasFiniteCriterion a β := by
  by_contra hno
  have hβ0 : 0 < |β| := abs_pos.2 hβ.ne
  -- `ρ³ a < l |β|`
  obtain ⟨ρ, hρ1, hρ⟩ : ∃ ρ : ℝ, 1 < ρ ∧ ρ * ρ * ρ * a < l * |β| := by
    have hc : Continuous fun ρ : ℝ ↦ ρ * ρ * ρ * a := by fun_prop
    have h1 : ∀ᶠ ρ in nhdsWithin (1 : ℝ) (Set.Ioi 1), ρ * ρ * ρ * a < l * |β| :=
      (hc.tendsto 1).eventually_lt_const (by linarith) |>.filter_mono nhdsWithin_le_nhds
    obtain ⟨ρ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ρ, h3, h2⟩
  have hρ0 : 0 < ρ := by linarith
  have h1 := hasLinearEnergyLimit_of_not (a₂ := ρ * ρ * a) ha hβ hno hρ1
    (by nlinarith [mul_pos hρ0 ha])
  refine (hl (a := ρ * ρ * a) (β := β / ρ) (by positivity) (div_neg_of_neg_of_pos hβ hρ0)
    ?_).not_hasLinearEnergyLimit h1
  rw [abs_div, abs_of_pos hρ0, ← mul_div_assoc, lt_div_iff₀ hρ0]
  linarith

/-- **One sharp transition**, with the finite criterion below it. -/
theorem exists_sharp_criterion : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (a < l * |β| → HasFiniteCriterion a β ∧ HasBoundedEnergy a β) ∧
      (l * |β| < a → HasLinearEnergyLimit a β) := by
  obtain ⟨l, hl, h⟩ := exists_sharp_zeroTemperature_transition
  exact ⟨l, hl, fun ha hβ ↦ ⟨fun h1 ↦ ⟨hasFiniteCriterion_of_lt
    (fun ha hβ ↦ (h ha hβ).1) ha hβ h1, (h ha hβ).1 h1⟩, (h ha hβ).2⟩⟩

end LGT.GroupElement

end
