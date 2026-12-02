/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.KogutSusskind

/-!
# The gauge-invariant subspace and the charge sectors

Let a group `Γ` act on a module `M` by invertible operators `T γ`, such as the gauge
transformations `S.gauge k` of a gauge system on `Module.End 𝕜 M`. For a character
`ρ : Γ →* 𝕜ˣ`, the **sector** of `ρ` is the submodule of the vectors on which every `T γ` acts by
the scalar `ρ γ`; for the gauge group these are the states with prescribed static charges, and the
sector of the trivial character is the gauge-invariant subspace (the physical Hilbert space).

* every operator commuting with all `T γ` maps each sector into itself; in particular every
  gauge-invariant Hamiltonian preserves the gauge-invariant subspace and every sector of static
  charges;
* over a field, the sectors of distinct characters intersect trivially.

Source: Zohar and Burrello, arXiv:1409.3085v2, lines 367–370 (gauge invariance of the physical
states, `[H, Θ_g] = 0`) and the discussion of static charges, lines 380–392.

## Main definitions

* `LGT.sector` — the sector of a character.
* `LGT.GaugeSystem.physical` — the gauge-invariant subspace of a gauge system.

## Main results

* `LGT.mapsTo_sector_of_commute` — operators commuting with the action preserve the sectors.
* `LGT.sector_inf_sector_eq_bot` — distinct sectors intersect trivially.
* `LGT.GaugeSystem.KogutSusskind.mapsTo_physical` — the Hamiltonian preserves the physical
  subspace.
-/

namespace LGT

variable {𝕜 : Type*} [CommRing 𝕜] {M : Type*} [AddCommGroup M] [Module 𝕜 M] {Γ : Type*}
  [Group Γ] (T : Γ →* (Module.End 𝕜 M)ˣ)

/-- The sector of a character `ρ`: the vectors on which every `T γ` acts as `ρ γ`. -/
def sector (ρ : Γ →* 𝕜ˣ) : Submodule 𝕜 M where
  carrier := {ψ | ∀ γ, (T γ : Module.End 𝕜 M) ψ = (ρ γ : 𝕜) • ψ}
  add_mem' ha hb γ := by rw [map_add, ha γ, hb γ, smul_add]
  zero_mem' γ := by simp
  smul_mem' a ψ h γ := by rw [map_smul, h γ, smul_comm]

theorem mem_sector_iff (ρ : Γ →* 𝕜ˣ) (ψ : M) :
    ψ ∈ sector T ρ ↔ ∀ γ, (T γ : Module.End 𝕜 M) ψ = (ρ γ : 𝕜) • ψ :=
  Iff.rfl

/-- The sector of the trivial character is the subspace of invariant vectors. -/
theorem mem_sector_one_iff (ψ : M) :
    ψ ∈ sector T 1 ↔ ∀ γ, (T γ : Module.End 𝕜 M) ψ = ψ := by
  simp [mem_sector_iff]

/-- **Operators commuting with the action preserve every sector.** -/
theorem mapsTo_sector_of_commute {H : Module.End 𝕜 M}
    (hH : ∀ γ, Commute (T γ : Module.End 𝕜 M) H) (ρ : Γ →* 𝕜ˣ) {ψ : M}
    (hψ : ψ ∈ sector T ρ) : H ψ ∈ sector T ρ := fun γ ↦ by
  rw [← Module.End.mul_apply, (hH γ).eq, Module.End.mul_apply, hψ γ, map_smul]

/-- **Distinct sectors intersect trivially.** -/
theorem sector_inf_sector_eq_bot [IsDomain 𝕜] [Module.IsTorsionFree 𝕜 M] {ρ ρ' : Γ →* 𝕜ˣ}
    (h : ρ ≠ ρ') :
    sector T ρ ⊓ sector T ρ' = ⊥ := by
  rw [eq_bot_iff]
  rintro ψ ⟨hψ, hψ'⟩
  obtain ⟨γ, hγ⟩ := not_forall.mp fun hc ↦ h (MonoidHom.ext hc)
  have h2 := (hψ γ).symm.trans (hψ' γ)
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at h2
  exact h2.resolve_left fun he ↦ hγ (Units.ext he)

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  [Fintype V] [Fintype E]
  {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra 𝕜 (AM v)]
  (S : GaugeSystem Λ D AL AM (Module.End 𝕜 M))

/-- The physical, gauge-invariant subspace of a gauge system: the sector of the trivial
character of the gauge group. -/
def physical : Submodule 𝕜 M :=
  sector S.gauge 1

theorem mem_physical_iff (ψ : M) :
    ψ ∈ S.physical ↔ ∀ g, (S.gauge g : Module.End 𝕜 M) ψ = ψ :=
  mem_sector_one_iff S.gauge ψ

/-- **The Kogut–Susskind Hamiltonian preserves the physical subspace and every sector of static
charges.** Source: arXiv:1409.3085v2, line 367. -/
theorem KogutSusskind.mapsTo_sector {P H : Type*} [Fintype P] [Fintype H]
    (K : S.KogutSusskind P H) [DecidableEq V] [DecidableEq E] (ρ : (V → G) →* 𝕜ˣ) {ψ : M}
    (hψ : ψ ∈ sector S.gauge ρ) : K.interaction.hamiltonian ψ ∈ sector S.gauge ρ :=
  mapsTo_sector_of_commute S.gauge (fun g ↦ K.commute_gauge_hamiltonian g) ρ hψ

theorem KogutSusskind.mapsTo_physical {P H : Type*} [Fintype P] [Fintype H]
    (K : S.KogutSusskind P H) [DecidableEq V] [DecidableEq E] {ψ : M} (hψ : ψ ∈ S.physical) :
    K.interaction.hamiltonian ψ ∈ S.physical :=
  KogutSusskind.mapsTo_sector S K 1 hψ

end GaugeSystem

end LGT
