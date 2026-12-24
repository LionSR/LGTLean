/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FormCompactness
import LGTLean.Rep.SectorDynamics

/-!
# Discrete spectrum and states of lowest energy in the sectors of static charges

Let a gauge system act on a vector space with a basis of configurations, which the gauge
transformations multiply by phases, as for an abelian gauge group in the flux basis. If a
Kogut–Susskind Hamiltonian has a compact resolvent on `ℓ²`, then the Hilbert space of every sector
of static charges has an orthonormal basis of eigenvectors, with finitely many eigenvalues below
every level (`LGT.GaugeSystem.KogutSusskind.exists_hilbertBasis_sectorL2`), and every sector that
is not zero contains a state of lowest energy
(`LGT.GaugeSystem.KogutSusskind.exists_lowest_sectorL2`).
The physical Hilbert space is the sector of the trivial character.
-/

open ManyBody
open scoped lp InnerProductSpace

noncomputable section

namespace LGT.GaugeSystem

universe u

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  [Fintype V] [Fintype E] {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*}
  {AM : V → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra ℂ (AM v)] {κ : Type u} {M : Type*} [AddCommGroup M] [Module ℂ M]
  {S : GaugeSystem Λ D AL AM (Module.End ℂ M)} {b : Module.Basis κ ℂ M}
  {φ : (V → G) → κ → ℂ} (hφ : ∀ g k, (S.gauge g : Module.End ℂ M) (b k) = φ g k • b k)
  [DecidableEq V] [DecidableEq E] {P H : Type*} [Fintype P] [Fintype H]
  {K : S.KogutSusskind P H} {s : ℝ} {R : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
  (h : IsCompactResolvent (toL2 b) K.interaction.hamiltonian s R)

omit [DecidableEq V] [DecidableEq E] in
include hφ in
/-- A sector is not zero if it contains a configuration. -/
theorem sectorL2_ne_bot {ρ : (V → G) →* ℂˣ} {k : κ} (hk : ∀ g, φ g k = ρ g) :
    S.sectorL2 b ρ ≠ ⊥ := by
  refine Submodule.ne_bot_iff _ |>.mpr ⟨toL2 b (b k), ?_, fun h0 ↦ ?_⟩
  · refine Submodule.le_topologicalClosure _ ⟨b k, (mem_sector_iff _ _ _).mpr fun g ↦ ?_, rfl⟩
    rw [hφ, hk]
  · exact b.ne_zero k (toL2_injective b (h0.trans (map_zero _).symm))

include hφ h

/-- The resolvent preserves the sectors of static charges. -/
theorem KogutSusskind.resolvent_mem_sectorL2 (ρ : (V → G) →* ℂˣ) {y : ℓ²(κ, ℂ)}
    (hy : y ∈ S.sectorL2 b ρ) : R y ∈ S.sectorL2 b ρ := by
  classical
  rw [sectorL2_eq_cutoffSpace hφ] at hy ⊢
  exact h.mem_cutoffSpace (commute_cutoffEnd_of_commute_diagonalEnd
    (fun g ↦ gauge_eq_diagonalEnd hφ g ▸ K.commute_gauge_hamiltonian g) fun g ↦ (ρ g : ℂ)) hy

/-- **Discrete spectrum in every sector of static charges**: if the Hamiltonian has a compact
resolvent, then every sector has an orthonormal basis of eigenvectors, with finitely many
eigenvalues below every level. -/
theorem KogutSusskind.exists_hilbertBasis_sectorL2 (ρ : (V → G) →* ℂˣ) :
    ∃ (η : Type u) (v : HilbertBasis η ℂ (S.sectorL2 b ρ)) (ev : η → ℝ),
      (∀ j, ((v j : ℓ²(κ, ℂ)), (ev j : ℂ) • (v j : ℓ²(κ, ℂ))) ∈
        (operatorOn (toL2 b) K.interaction.hamiltonian).closure.graph) ∧
      ∀ e, {j | ev j ≤ e}.Finite :=
  h.exists_hilbertBasis_of_invariant (Submodule.isClosed_topologicalClosure _)
    fun _ ↦ KogutSusskind.resolvent_mem_sectorL2 hφ h ρ

/-- **A state of lowest energy in every sector of static charges** that contains a configuration,
if the Hamiltonian has a compact resolvent. The state need not be unique. -/
theorem KogutSusskind.exists_lowest_sectorL2 {ρ : (V → G) →* ℂˣ} {k : κ}
    (hk : ∀ g, φ g k = ρ g) :
    ∃ (E₀ : ℝ) (Ω : ℓ²(κ, ℂ)), Ω ∈ S.sectorL2 b ρ ∧ ‖Ω‖ = 1 ∧
      (Ω, (E₀ : ℂ) • Ω) ∈ (operatorOn (toL2 b) K.interaction.hamiltonian).closure.graph ∧
      ∀ x y, (x, y) ∈ (operatorOn (toL2 b) K.interaction.hamiltonian).closure.graph →
        x ∈ S.sectorL2 b ρ → E₀ * ‖x‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re :=
  h.exists_lowest_of_invariant (Submodule.isClosed_topologicalClosure _)
    (fun _ ↦ KogutSusskind.resolvent_mem_sectorL2 hφ h ρ) (sectorL2_ne_bot hφ hk)

end LGT.GaugeSystem

end
