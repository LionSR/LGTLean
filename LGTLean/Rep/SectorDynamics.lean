/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DynamicsSymmetry
import LGTLean.Rep.Basic

/-!
# The dynamics of a gauge theory in the sectors of static charges

Let a gauge system act on a vector space `M` with a basis of configurations, and let the closure on
`ℓ²` of a Kogut–Susskind Hamiltonian `H` be self-adjoint, with the time evolution `V t = e^{-itH}`.

* A gauge transformation that is bounded in the norm of `ℓ²`, in particular a unitary one, commutes
  with `V t` (`LGT.GaugeSystem.KogutSusskind.extendL2_gauge_apply_comm`).
* Let the gauge transformations multiply the configurations by phases, as for an abelian gauge
  group in the flux basis. Then `V t` preserves the Hilbert space of the gauge-invariant states
  (`LGT.GaugeSystem.KogutSusskind.preserves_physicalL2`) and that of every sector of static charges
  (`LGT.GaugeSystem.KogutSusskind.preserves_sectorL2`). No unitarity is needed, so that the gauge
  group can be a complex one.

The Hilbert space of a sector is defined as the closure of the algebraic sector
(`LGT.GaugeSystem.sectorL2`). For gauge transformations by phases of modulus one it consists of the
square-summable states that satisfy the Gauss law (`LGT.GaugeSystem.mem_sectorL2_iff`).
For the representation basis of a non-abelian group, `LGT.PEPS.physicalL2` in
`LGTLean/States/PEPS/SquareSummable.lean` is the space of the invariant square-summable states.
-/

open ManyBody
open scoped lp

noncomputable section

namespace LGT.GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  [Fintype V] [Fintype E] {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*}
  {AM : V → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra ℂ (AM v)] {κ M : Type*} [AddCommGroup M] [Module ℂ M]
  (S : GaugeSystem Λ D AL AM (Module.End ℂ M)) (b : Module.Basis κ ℂ M)

/-- **The Hilbert space of a sector of static charges**: the closure in `ℓ²` of the finite
combinations of configurations on which the gauge group acts by the character `ρ`. -/
def sectorL2 (ρ : (V → G) →* ℂˣ) : Submodule ℂ ℓ²(κ, ℂ) :=
  ((sector S.gauge ρ).map (toL2 b)).topologicalClosure

/-- **The physical Hilbert space**: the closure in `ℓ²` of the gauge-invariant finite combinations
of configurations. -/
def physicalL2 : Submodule ℂ ℓ²(κ, ℂ) := S.sectorL2 b 1

variable {S b} {φ : (V → G) → κ → ℂ}
  (hφ : ∀ g k, (S.gauge g : Module.End ℂ M) (b k) = φ g k • b k)
include hφ

theorem gauge_eq_diagonalEnd (g : V → G) :
    (S.gauge g : Module.End ℂ M) = diagonalEnd b (φ g) :=
  b.ext fun k ↦ by rw [hφ, diagonalEnd_basis]

/-- If the gauge transformations multiply the configurations by phases, a sector consists of the
states supported on the configurations with the phases of the sector. -/
theorem sectorL2_eq_cutoffSpace (ρ : (V → G) →* ℂˣ) :
    S.sectorL2 b ρ = cutoffSpace fun k ↦ ∀ g, φ g k = ρ g := by
  refine topologicalClosure_map_toL2 fun x ↦ ?_
  rw [mem_sector_iff]
  have h1 : ∀ g, (S.gauge g : Module.End ℂ M) x = (ρ g : ℂ) • x ↔
      ∀ k, (φ g k - ρ g) * b.repr x k = 0 := fun g ↦ by
    rw [gauge_eq_diagonalEnd hφ, b.ext_elem_iff]
    refine forall_congr' fun k ↦ ?_
    rw [repr_diagonalEnd, map_smul, Finsupp.smul_apply, smul_eq_mul, sub_mul, sub_eq_zero]
  refine (forall_congr' h1).trans ⟨fun h k hk ↦ ?_, fun h g k ↦ ?_⟩
  · obtain ⟨g, hg⟩ := not_forall.mp hk
    exact (mul_eq_zero.mp (h g k)).resolve_left (sub_ne_zero.mpr hg)
  · by_cases hk : ∀ g, φ g k = ρ g
    · rw [hk, sub_self, zero_mul]
    · rw [h k hk, mul_zero]

theorem isL2Bounded_gauge {g : V → G} (h1 : ∀ k, ‖φ g k‖ = 1) :
    IsL2Bounded b (S.gauge g : Module.End ℂ M) 1 :=
  isL2Bounded_of_basis (σ := id) (hφ g) (fun _ _ _ _ h ↦ h) zero_le_one fun k ↦ (h1 k).le

/-- **Gauss law**: if the gauge transformations multiply the configurations by phases of modulus
one, the Hilbert space of a sector consists of the square-summable states on which the unitary gauge
transformations act by the character of the sector. -/
theorem mem_sectorL2_iff (h1 : ∀ g k, ‖φ g k‖ = 1) (ρ : (V → G) →* ℂˣ) (ψ : ℓ²(κ, ℂ)) :
    ψ ∈ S.sectorL2 b ρ ↔ ∀ g, extendL2 b (S.gauge g : Module.End ℂ M) ψ = (ρ g : ℂ) • ψ := by
  have h2 : ∀ g k, extendL2 b (S.gauge g : Module.End ℂ M) ψ k = φ g k * ψ k := fun g k ↦ by
    refine (denseRange_toL2 b).induction_on (p := fun ψ : ℓ²(κ, ℂ) ↦
      extendL2 b (S.gauge g : Module.End ℂ M) ψ k = φ g k * ψ k) ψ ?_ fun x ↦ ?_
    · exact isClosed_eq
        ((lp.evalCLM ℂ (fun _ : κ ↦ ℂ) 2 k).continuous.comp
          (extendL2 b (S.gauge g : Module.End ℂ M)).continuous)
        ((lp.evalCLM ℂ (fun _ : κ ↦ ℂ) 2 k).continuous.const_mul _)
    · rw [extendL2_toL2 (isL2Bounded_gauge hφ (h1 g)), toL2_apply, toL2_apply,
        gauge_eq_diagonalEnd hφ, repr_diagonalEnd]
  rw [sectorL2_eq_cutoffSpace hφ, mem_cutoffSpace]
  have h3 : ∀ g, extendL2 b (S.gauge g : Module.End ℂ M) ψ = (ρ g : ℂ) • ψ ↔
      ∀ k, (φ g k - ρ g) * ψ k = 0 := fun g ↦ by
    rw [lp.ext_iff, funext_iff]
    refine forall_congr' fun k ↦ ?_
    rw [h2, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, sub_mul, sub_eq_zero]
  refine Iff.trans ⟨fun h g k ↦ ?_, fun h k hk ↦ ?_⟩ (forall_congr' h3).symm
  · by_cases hk : ∀ g, φ g k = ρ g
    · rw [hk, sub_self, zero_mul]
    · rw [h k hk, mul_zero]
  · obtain ⟨g, hg⟩ := not_forall.mp hk
    exact (mul_eq_zero.mp (h g k)).resolve_left (sub_ne_zero.mpr hg)

omit hφ
variable [DecidableEq V] [DecidableEq E] {P H : Type*} [Fintype P] [Fintype H]
  {K : S.KogutSusskind P H} {U : UnitaryFlow ℓ²(κ, ℂ)}
  (h : IsSelfAdjoint (operatorOn (toL2 b) K.interaction.hamiltonian).closure)
  (hU : IsGeneratedBy b U K.interaction.hamiltonian)
include h hU

/-- **The time evolution commutes with the gauge transformations** that are bounded in the norm of
`ℓ²`. -/
theorem KogutSusskind.extendL2_gauge_apply_comm {g : V → G} {C : ℝ}
    (hg : IsL2Bounded b (S.gauge g : Module.End ℂ M) C) (t : ℝ) (ψ : ℓ²(κ, ℂ)) :
    extendL2 b (S.gauge g : Module.End ℂ M) (U t ψ) =
      U t (extendL2 b (S.gauge g : Module.End ℂ M) ψ) :=
  hU.extendL2_apply_comm h hg (K.commute_gauge_hamiltonian g) t ψ

include hφ

/-- **The time evolution preserves every sector of static charges**, for gauge transformations that
multiply the configurations by phases. -/
theorem KogutSusskind.preserves_sectorL2 (ρ : (V → G) →* ℂˣ) : U.Preserves (S.sectorL2 b ρ) := by
  rw [sectorL2_eq_cutoffSpace hφ]
  exact hU.preserves_cutoffSpace_of_commute h
    (fun g ↦ gauge_eq_diagonalEnd hφ g ▸ K.commute_gauge_hamiltonian g) fun g ↦ (ρ g : ℂ)

/-- **The time evolution preserves the physical Hilbert space**, for gauge transformations that
multiply the configurations by phases. -/
theorem KogutSusskind.preserves_physicalL2 : U.Preserves (S.physicalL2 b) :=
  K.preserves_sectorL2 hφ h hU 1

end LGT.GaugeSystem

end
