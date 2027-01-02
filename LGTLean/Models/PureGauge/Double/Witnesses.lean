/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.GroundWave
import LGTLean.Net.UniformMarginal.Indicator

/-!
# When all ground states of a quantum double have uniform marginals on a region

Let `Λ` be a finite lattice, `plaq` a family of closed paths, the plaquettes, and `G` a nontrivial
finite group. A configuration `x : links → G` is changed by a gauge transformation
`k : vertices → G` to `k (src e) * x e * (k (dst e))⁻¹` (`LGT.GroupElement.gaugeAct`). It is flat if
its product around every plaquette is `1` (`LGT.GroupElement.IsFlat`). The ground space consists of
the functions of the configurations that are gauge invariant and vanish off the flat ones
(`GroundWave`).

For a set `D` of links the following are equivalent:

* `D` is a forest in `Λ`, and flat configurations are determined by their values outside `D`
  (`UniqueCompletion`);
* for every ground function `u` the partial trace of `|u⟩⟨u|` onto `D` is a multiple of the identity
  (`UniformMarginal`);
* for all ground functions `u`, `w` the partial trace of `|u⟩⟨w|` onto `D` is a multiple of the
  identity (`UniformTransition`);
* the second condition holds for two functions: the indicator function of the configurations that
  are gauge equivalent to the constant configuration `1`, and the indicator function of the flat
  configurations.

The first of the two functions is used to show that `D` is a forest, and the second to show the
uniqueness.

## Main results

* `LGT.GroupElement.vacuum_ground`, `LGT.GroupElement.flat_ground`: the two indicator functions are
  ground functions.
* `LGT.GroupElement.ground_marginals_iff`, `LGT.GroupElement.ground_transitions_iff`,
  `LGT.GroupElement.two_witnesses_iff`: the equivalences.
-/

open Matrix Finset ManyBody

noncomputable section

namespace LGT.GroupElement

variable {V E P G : Type*} [Group G] {Λ : Lattice V E}
  {plaq : P → Σ v : V, Λ.Path v v} {D : Finset E}
  {u w : (E → G) → ℂ}

/-- The configuration `x` is a gauge transform of the constant configuration `1`. -/
def InVacuumOrbit (Λ : Lattice V E) (x : E → G) : Prop :=
  ∃ k : V → G, gaugeAct (Λ := Λ) k 1 = x

theorem inVacuumOrbit_one : InVacuumOrbit Λ (1 : E → G) := ⟨1, gaugeAct_one _⟩

/-- A gauge transform of `x` is gauge equivalent to `1` if and only if `x` is. -/
theorem inVacuumOrbit_gauge_iff (k : V → G) (x : E → G) :
    InVacuumOrbit Λ (gaugeAct (Λ := Λ) k x) ↔ InVacuumOrbit Λ x := by
  constructor
  · rintro ⟨k', h⟩
    exact ⟨k⁻¹ * k', by rw [← gaugeAct_gaugeAct, h, gaugeAct_gaugeAct, inv_mul_cancel,
      gaugeAct_one]⟩
  rintro ⟨k', rfl⟩
  exact ⟨k * k', (gaugeAct_gaugeAct ..).symm⟩

/-- A configuration that is gauge equivalent to `1` is flat. -/
theorem InVacuumOrbit.flat {x : E → G} (h : InVacuumOrbit Λ x) : IsFlat plaq x := by
  obtain ⟨k, rfl⟩ := h
  exact (isFlat_gaugeAct_iff _ _ _).2 fun i ↦ Lattice.Path.holonomy_one _

variable (G plaq)

/-- The indicator function of the configurations gauge equivalent to `1` is a ground function. -/
theorem vacuum_ground : GroundWave plaq (indicatorWave (InVacuumOrbit Λ (G := G))) := by
  classical
  refine ⟨fun _ hx ↦ (indicatorWave_ne_zero.1 hx).flat, fun k x ↦ ?_⟩
  simp [indicatorWave, inVacuumOrbit_gauge_iff]

/-- The indicator function of the flat configurations is a ground function. -/
theorem flat_ground : GroundWave plaq (indicatorWave (IsFlat plaq (G := G))) := by
  classical
  refine ⟨fun _ hx ↦ indicatorWave_ne_zero.1 hx, fun k x ↦ ?_⟩
  simp [indicatorWave, isFlat_gaugeAct_iff]

variable [Finite V] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]
local notation "𝕏" => (fun _ : E ↦ G)

/-- Let `G` be nontrivial. If the indicator function of the gauge orbit of `1` and that of the flat
configurations both have uniform marginals on `D`, then `D` is a forest and flat configurations are
determined by their values outside `D`. -/
theorem conditions_of_witnesses [Nontrivial G]
    (h1 : UniformMarginal 𝕏 D (indicatorWave (InVacuumOrbit Λ)))
    (h2 : UniformMarginal 𝕏 D (indicatorWave (IsFlat plaq))) :
    Λ.ForestOn D ∧ UniqueCompletion plaq G D := by
  refine ⟨(Lattice.forestOn_iff_gradient G).2 ?_, fun x y hx hy ↦ h2.no_collision hx hy⟩
  intro y
  obtain ⟨z, ⟨k, rfl⟩, hz⟩ := h1.full_support inVacuumOrbit_one ((cutEquiv 𝕏 D y).1)
  refine ⟨k, fun e he ↦ ?_⟩
  simpa only [gaugeAct, Pi.one_apply, mul_one] using cutEquiv_fst_eq_iff.1 hz e he

/-- For a nontrivial finite group, every ground function has a uniform marginal on `D` if and
only if `D` is a forest and flat configurations are determined by their values outside `D`. -/
theorem ground_marginals_iff [Nontrivial G] :
    (∀ u : (E → G) → ℂ, GroundWave plaq u → UniformMarginal 𝕏 D u) ↔
      Λ.ForestOn D ∧ UniqueCompletion plaq G D := by
  constructor
  · exact fun h ↦ conditions_of_witnesses G plaq
      (h _ (vacuum_ground G plaq)) (h _ (flat_ground G plaq))
  rintro ⟨hf, hc⟩ u hu
  exact hu.transition hu hf hc

/-- For a nontrivial finite group, the partial trace of `|u⟩⟨w|` onto `D` is a multiple of the
identity for all ground functions `u`, `w` if and only if `D` is a forest and flat
configurations are determined by their values outside `D`. -/
theorem ground_transitions_iff [Nontrivial G] :
    (∀ u w : (E → G) → ℂ, GroundWave plaq u → GroundWave plaq w → UniformTransition 𝕏 D u w) ↔
      Λ.ForestOn D ∧ UniqueCompletion plaq G D := by
  constructor
  · exact fun h ↦ (ground_marginals_iff G plaq).1 fun u hu ↦ h u u hu hu
  rintro ⟨hf, hc⟩ u w hu hw
  exact hu.transition hw hf hc

/-- **Two functions suffice.** For a nontrivial finite group, the indicator functions of the
gauge orbit of `1` and of the flat configurations have uniform marginals on `D` if and only
if the partial trace of `|u⟩⟨w|` onto `D` is a multiple of the identity for all ground
functions `u` and `w`. -/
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
