/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.GroundWave
import LGTLean.Net.UniformMarginal.Indicator

/-!
# Two witnesses suffice for the full quantum code

The identity orbit detects cycles in the erased links. The sum over
all flat fields tests uniqueness of completion. Both witnesses belong
to the ground space, and conversely their two marginal tests suffice
for the entire space of transition matrices.
-/

open Matrix Finset ManyBody

noncomputable section

namespace LGT.GroupElement

variable {V E P G : Type*} [Group G] {Λ : Lattice V E}
  {plaq : P → Σ v : V, Λ.Path v v} {D : Finset E}
  {u w : (E → G) → ℂ}

/-- Configurations gauge equivalent to the identity. -/
def InVacuumOrbit (Λ : Lattice V E) (x : E → G) : Prop :=
  ∃ k : V → G, gaugeAct (Λ := Λ) k 1 = x

theorem inVacuumOrbit_one : InVacuumOrbit Λ (1 : E → G) := ⟨1, gaugeAct_one _⟩

theorem inVacuumOrbit_gauge_iff (k : V → G) (x : E → G) :
    InVacuumOrbit Λ (gaugeAct (Λ := Λ) k x) ↔ InVacuumOrbit Λ x := by
  constructor
  · rintro ⟨k', h⟩
    exact ⟨k⁻¹ * k', by rw [← gaugeAct_gaugeAct, h, gaugeAct_gaugeAct, inv_mul_cancel,
      gaugeAct_one]⟩
  rintro ⟨k', rfl⟩
  exact ⟨k * k', (gaugeAct_gaugeAct ..).symm⟩

theorem InVacuumOrbit.flat {x : E → G} (h : InVacuumOrbit Λ x) : IsFlat plaq x := by
  obtain ⟨k, rfl⟩ := h
  exact (isFlat_gaugeAct_iff _ _ _).2 fun i ↦ Lattice.Path.holonomy_one _

variable (G plaq)

theorem vacuum_ground : GroundWave plaq (indicatorWave (InVacuumOrbit Λ (G := G))) := by
  classical
  refine ⟨fun _ hx ↦ (indicatorWave_ne_zero.1 hx).flat, fun k x ↦ ?_⟩
  simp [indicatorWave, inVacuumOrbit_gauge_iff]

theorem flat_ground : GroundWave plaq (indicatorWave (IsFlat plaq (G := G))) := by
  classical
  refine ⟨fun _ hx ↦ indicatorWave_ne_zero.1 hx, fun k x ↦ ?_⟩
  simp [indicatorWave, isFlat_gaugeAct_iff]

variable [Finite V] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]
local notation "𝕏" => (fun _ : E ↦ G)

/-- The identity orbit detects a possible missing label. The sum over
all flat fields detects any two distinct completions. -/
theorem conditions_of_witnesses [Nontrivial G]
    (h1 : UniformMarginal 𝕏 D (indicatorWave (InVacuumOrbit Λ)))
    (h2 : UniformMarginal 𝕏 D (indicatorWave (IsFlat plaq))) :
    Λ.ForestOn D ∧ UniqueCompletion plaq G D := by
  refine ⟨(Lattice.forestOn_iff_gradient G).2 ?_, fun x y hx hy ↦ h2.no_collision hx hy⟩
  intro y
  obtain ⟨z, ⟨k, rfl⟩, hz⟩ := h1.full_support inVacuumOrbit_one ((cutEquiv 𝕏 D y).1)
  refine ⟨k, fun e he ↦ ?_⟩
  simpa only [gaugeAct, Pi.one_apply, mul_one] using cutEquiv_fst_eq_iff.1 hz e he

theorem ground_marginals_iff [Nontrivial G] :
    (∀ u : (E → G) → ℂ, GroundWave plaq u → UniformMarginal 𝕏 D u) ↔
      Λ.ForestOn D ∧ UniqueCompletion plaq G D := by
  constructor
  · exact fun h ↦ conditions_of_witnesses G plaq
      (h _ (vacuum_ground G plaq)) (h _ (flat_ground G plaq))
  rintro ⟨hf, hc⟩ u hu
  exact hu.transition hu hf hc

theorem ground_transitions_iff [Nontrivial G] :
    (∀ u w : (E → G) → ℂ, GroundWave plaq u → GroundWave plaq w → UniformTransition 𝕏 D u w) ↔
      Λ.ForestOn D ∧ UniqueCompletion plaq G D := by
  constructor
  · exact fun h ↦ (ground_marginals_iff G plaq).1 fun u hu ↦ h u u hu hu
  rintro ⟨hf, hc⟩ u w hu hw
  exact hu.transition hw hf hc

/-- **Two positive vectors suffice to certify every complex transition.** -/
theorem two_witnesses_iff [Nontrivial G] :
    (UniformMarginal 𝕏 D (indicatorWave (InVacuumOrbit Λ)) ∧
      UniformMarginal 𝕏 D (indicatorWave (IsFlat plaq))) ↔
      ∀ u w : (E → G) → ℂ, GroundWave plaq u → GroundWave plaq w → UniformTransition 𝕏 D u w := by
  constructor
  · exact fun h ↦ (ground_transitions_iff G plaq).2 (conditions_of_witnesses G plaq h.1 h.2)
  intro h
  have h1 := vacuum_ground G plaq
  have h2 := flat_ground G plaq
  exact ⟨h _ _ h1 h1, h _ _ h2 h2⟩

end LGT.GroupElement

end
