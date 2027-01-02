/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubeCornerPure
import LGTLean.Examples.LargeGroupEnergyDensity

/-!
# The energy per vertex for the corners in every dimension

The theorems on the corners of the lowest energy per vertex on the tori `(ℤ/L)^d`
(`LGT.Hypercubic.exists_corner_field`, `LGT.Hypercubic.exists_corner_plaquette`,
`LGT.Hypercubic.exists_corner_pure` and their forms with a power of the order of the group) are
about every function `e` whose values are the limits of the energy per vertex. Here the function is
given, so these theorems hold for it without a hypothesis.

* `LGT.Hypercubic.exists_energyDensity`: for every finite group and every `d ≠ 0` there is a function
  `e a b J h` of the couplings `≥ 0` with these limits, for the theory with a matter field.
* `LGT.Hypercubic.exists_pureEnergyDensity`: the same for the gauge-invariant ground states of the
  pure theory, `a > 0`, `b ≥ 0`.

*Proof.* The first is `LGT.GroupElement.exists_energyDensity_dimensions`. A gauge-invariant ground
state of the pure theory is a ground state of the theory with matter for `h = 0`
(`LGT.GroupElement.IsPhysicalGround.isLowestTwoField`).
-/

noncomputable section

namespace LGT.Hypercubic

open GroupElement

/-- **The lowest energy per vertex converges**, at all couplings `≥ 0`. -/
theorem exists_energyDensity (G : Type) [Group G] [Fintype G] [DecidableEq G] {d : ℕ}
    (hd : d ≠ 0) : ∃ e : ℝ → ℝ → ℝ → ℝ → ℝ, ∀ a b J h, 0 ≤ a → 0 ≤ b → 0 ≤ J → 0 ≤ h →
      IsEnergyDensity G d a b J h (e a b J h) := by
  have H : ∀ a b J h : ℝ, ∃ x, 0 ≤ a → 0 ≤ b → 0 ≤ J → 0 ≤ h → IsEnergyDensity G d a b J h x :=
    fun a b J h ↦ by
      by_cases H : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ J ∧ 0 ≤ h
      · obtain ⟨ha, hb, hJ, hh⟩ := H
        obtain ⟨x, hx⟩ := exists_energyDensity_dimensions (G := G) ha hb hJ hh hd
        exact ⟨x, fun _ _ _ _ ↦ hx⟩
      · exact ⟨0, fun ha hb hJ hh ↦ absurd ⟨ha, hb, hJ, hh⟩ H⟩
  choose e he using H
  exact ⟨e, he⟩

/-- **The lowest energy per vertex of the pure gauge theory converges**, over the gauge-invariant
states. -/
theorem exists_pureEnergyDensity (G : Type) [Group G] [Fintype G] [DecidableEq G] {d : ℕ}
    (hd : d ≠ 0) : ∃ e : ℝ → ℝ → ℝ, ∀ a b, 0 < a → 0 ≤ b → IsPureEnergyDensity G d a b (e a b) := by
  obtain ⟨e, he⟩ := exists_energyDensity G hd
  refine ⟨fun a b ↦ e a b a 0, fun a b ha hb E₀ hE ↦ he a b a 0 ha.le hb ha.le le_rfl E₀ ?_⟩
  intro L _ hL
  obtain ⟨φ, hφ⟩ := hE L hL
  exact ⟨_, hφ.isLowestTwoField ha hb ha⟩

end LGT.Hypercubic

end
