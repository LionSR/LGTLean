/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.InfiniteVolumeDynamics
import LGTLean.Net.LocalCore

/-!
# The Hamiltonian of the infinite lattice is essentially self-adjoint on the local vectors

At strong coupling, `160 e N (d - 1) |β| ≤ ρ c a` with `ρ < 1`, the operator `O Ω ↦ [H, O] Ω` in the
Hilbert space of the vacuum `Ω` of the Yang–Mills theory on `ℤ^d`, defined for the bounded operators
`O` on finitely many links whose commutator with the electric energy is bounded, is essentially
self-adjoint: its closure is the self-adjoint generator of the dynamics
(`LGT.YangMills.IsLinkBasis.closure_infiniteVolumeHamiltonian`). So the Hamiltonian of the infinite
lattice, with its spectral gap, is determined by the local commutators
(`LGT.YangMills.IsLinkBasis.isGappedOperator_closure_infiniteVolumeHamiltonian`).

*Method.* For a finite set `Λ` of links let `O_Λ = e^{itH_Λ} O e^{-itH_Λ}`. It is an operator on the
links of `Λ`, and
`[H, O_Λ] = e^{itH_Λ} [H, O] e^{-itH_Λ} + Σ_p [β tr U_p + β̄ tr U_p†, O_Λ]`, where `p` ranges over
the plaquettes with links in `Λ` and outside `Λ`
(`LGT.YangMills.IsLinkBasis.IsLocalCommutator.conj_regionFlow`). By the Lieb–Robinson bound the sum
tends to zero for `Λ → ∞`. So the closure of the operator contains the evolved vectors `τ_t(O) Ω`,
and a dense domain with this property is a core.
-/

open Filter ManyBody MeasureTheory Topology
open scoped ComplexOrder TensorProduct Matrix InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {d : ℕ}
  (hb : IsLinkBasis μ hD hU T b ev o c)

/-- **The commutator of a local operator with the magnetic energy** of a region that contains the
plaquettes at its links. -/
theorem IsLinkBasis.totalOn_plaquettePotential_commutator (β : ℂ) {B Λ : Finset (IntLink d)}
    (hΛ : linksNear B ⊆ Λ) {O : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ}
    (hO : O ∈ (configNet (IntLink d) κ).region B) :
    Potential.totalOn Λ (hb.plaquettePotential β) * O -
        O * Potential.totalOn Λ (hb.plaquettePotential β) =
      ∑ q ∈ plaquettesAt B, (hb.magneticOperator β (plaquetteSteps q) * O -
        O * hb.magneticOperator β (plaquetteSteps q)) := by
  classical
  rw [hb.totalOn_plaquettePotential, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.sum_subset (fun q hq ↦ ?_) fun q hq hq' ↦ ?_).symm
  · have h1 : plaquetteLinks q ⊆ Λ := fun t ht ↦ by
      obtain ⟨s, hs, rfl⟩ := mem_plaquetteLinks.1 ht
      exact hΛ (mem_linksNear hq hs)
    obtain ⟨h2, s, hs, -⟩ := mem_plaquettesAt.1 hq
    exact Finset.mem_filter.2 ⟨mem_plaquettesAt.2
      ⟨h2, s, hs, h1 (mem_plaquetteLinks.2 ⟨s, hs, rfl⟩)⟩, h1⟩
  · have h1 : Disjoint (plaquetteLinks q) B := Finset.disjoint_left.2 fun t ht hB ↦ by
      obtain ⟨s, hs, rfl⟩ := mem_plaquetteLinks.1 ht
      exact hq' (mem_plaquettesAt.2
        ⟨(mem_plaquettesAt.1 (Finset.mem_filter.1 hq).1).1, s, hs, hB⟩)
    rw [sub_eq_zero]
    exact ((configNet _ κ).commute_of_disjoint h1
      (hb.magneticOperator_mem (fun t ht ↦ mem_plaquetteLinks.2 ⟨t, ht, rfl⟩) β) hO).eq

/-- **The commutator of the evolved local observable.** If `C = [H, O]`, and `Λ` contains the
plaquettes at the links of `O`, then `[H, O_Λ]` is the evolution `C_Λ` of `C`, plus the commutators
of `O_Λ` with the plaquettes that have links in `Λ` and outside `Λ`. -/
theorem IsLinkBasis.IsLocalCommutator.conj_regionFlow
    {hb : IsLinkBasis μ hD hU T b ev o c} {a : ℝ} {β : ℂ}
    {O C : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ}
    (h : hb.IsLocalCommutator a β O C) (t : ℝ) :
    ∃ B : Finset (IntLink d), O ∈ (configNet (IntLink d) κ).region B ∧ ∀ Λ, B ⊆ Λ →
      hb.IsLocalCommutator a β ((hb.regionFlow d a β Λ).conj t O)
        ((hb.regionFlow d a β Λ).conj t C +
          ((Potential.totalOn (linksNear Λ) (hb.plaquettePotential β) -
              Potential.totalOn Λ (hb.plaquettePotential β)) * (hb.regionFlow d a β Λ).conj t O -
            (hb.regionFlow d a β Λ).conj t O *
              (Potential.totalOn (linksNear Λ) (hb.plaquettePotential β) -
                Potential.totalOn Λ (hb.plaquettePotential β)))) := by
  classical
  obtain ⟨B, hO, K, hK, hC⟩ := h
  refine ⟨linksNear B, (configNet _ κ).mono (subset_linksNear B) hO, fun Λ hΛ ↦ ?_⟩
  have hp := hb.isDecayingPotential (d := d) β
  have hBΛ : B ⊆ Λ := (subset_linksNear B).trans hΛ
  set Φ := Potential.totalOn Λ (hb.plaquettePotential β) with hΦ
  set g : (IntLink d → κ) → ℝ := fun k ↦ ∑ t ∈ Λ, a * ev (k t) with hg
  have hsum : ∀ x y : IntLink d → κ, g x - g y = a * ∑ t ∈ Λ, (ev (x t) - ev (y t)) := fun x y ↦ by
    rw [hg, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ (mul_sub _ _ _).symm
  have h1 : (diagonalFlow g).IsFlowCommutator O (-Complex.I • K) :=
    isFlowCommutator_diagonalFlow_iff.2 fun x y ↦ by rw [hsum, hK.mono hO hBΛ]
  have h2 := (h1.perturb (isSymmetric_totalOn hp.star_eq Λ)).conj t
  have h3 : -Complex.I • K - Complex.I • (Φ * O - O * Φ) = -Complex.I • C := by
    rw [hC, ← hb.totalOn_plaquettePotential_commutator β hΛ hO]
    module
  rw [h3] at h2
  set N := hb.regionFlow d a β Λ with hN
  change N.IsFlowCommutator (N.conj t O) (N.conj t (-Complex.I • C)) at h2
  have h4 := UnitaryFlow.IsFlowCommutator.of_perturb (isSymmetric_totalOn hp.star_eq Λ) h2
  have h5 : N.conj t (-Complex.I • C) + Complex.I • (Φ * N.conj t O - N.conj t O * Φ) =
      -Complex.I • (N.conj t C - (Φ * N.conj t O - N.conj t O * Φ)) := by
    rw [show N.conj t (-Complex.I • C) = -Complex.I • N.conj t C by
      rw [UnitaryFlow.conj, UnitaryFlow.conj, mul_smul_comm, smul_mul_assoc]]
    module
  rw [h5] at h4
  have h6 : N.conj t O ∈ (configNet (IntLink d) κ).region Λ :=
    conj_onSiteFlow_mem_region _ hp.star_eq hp.isLocal hBΛ hO t
  refine ⟨Λ, h6, N.conj t C - (Φ * N.conj t O - N.conj t O * Φ), fun x y ↦ ?_, ?_⟩
  · rw [isFlowCommutator_diagonalFlow_iff.1 h4, hsum]
  · rw [← hb.totalOn_plaquettePotential_commutator β subset_rfl h6]
    noncomm_ring

variable {a : ℝ} {β : ℂ} {ρ : ℝ} (hs : IsUniformStrongCoupling (Fintype.card n) d c a β ρ)

/-- The closure of the local Hamiltonian contains the evolved vectors. -/
theorem IsLinkBasis.dynamics_mem_closure_gnsGraph
    {p : quasiLocalStarAlgebra (IntLink d) κ × quasiLocalStarAlgebra (IntLink d) κ}
    (hp : p ∈ hb.localCommutators d a β) (t : ℝ) :
    (gnsVector (hb.infiniteVolumeFunctional hs) (hb.infiniteVolumeDynamics d a β t p.1),
      gnsVector (hb.infiniteVolumeFunctional hs) (hb.infiniteVolumeDynamics d a β t p.2)) ∈
      (gnsGraph (hb.infiniteVolumeFunctional hs)
        (hb.localCommutators d a β)).topologicalClosure := by
  classical
  have hp' : hb.IsLocalCommutator a β p.1.val p.2.val := hp
  obtain ⟨B, hO, hB⟩ := IsLinkBasis.IsLocalCommutator.conj_regionFlow hp' t
  set X : Finset (IntLink d) → ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ := fun Λ ↦
    (hb.regionFlow d a β Λ).conj t p.1.val with hX
  set Y : Finset (IntLink d) → ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ := fun Λ ↦
    (hb.regionFlow d a β Λ).conj t p.2.val +
      ((Potential.totalOn (linksNear Λ) (hb.plaquettePotential β) -
          Potential.totalOn Λ (hb.plaquettePotential β)) * X Λ -
        X Λ * (Potential.totalOn (linksNear Λ) (hb.plaquettePotential β) -
            Potential.totalOn Λ (hb.plaquettePotential β))) with hY
  have hXY : ∀ Λ, B ⊆ Λ → hb.IsLocalCommutator a β (X Λ) (Y Λ) := hB
  have h1 : Tendsto X atTop (𝓝 (hb.infiniteVolumeDynamics d a β t p.1).val) :=
    hb.tendsto_infiniteVolumeDynamics a β t p.1
  have h2 : Tendsto Y atTop (𝓝 (hb.infiniteVolumeDynamics d a β t p.2).val) := by
    have h3 := (hb.tendsto_infiniteVolumeDynamics a β t p.2).add
      ((hb.isDecayingPotential (d := d) β).tendsto_boundary_commutator (fun _ k ↦ a * ev k) hO t
        subset_linksNear)
    rw [add_zero] at h3
    exact h3
  let X' : Finset (IntLink d) → quasiLocalStarAlgebra (IntLink d) κ := fun Λ ↦
    ⟨X (B ∪ Λ), (hXY _ Finset.subset_union_left).left_mem⟩
  let Y' : Finset (IntLink d) → quasiLocalStarAlgebra (IntLink d) κ := fun Λ ↦
    ⟨Y (B ∪ Λ), (hXY _ Finset.subset_union_left).right_mem⟩
  have h0 : Tendsto (fun Λ : Finset (IntLink d) ↦ B ∪ Λ) atTop atTop :=
    tendsto_atTop_mono (fun Λ ↦ Finset.subset_union_right) tendsto_id
  have h4 : Tendsto X' atTop (𝓝 (hb.infiniteVolumeDynamics d a β t p.1)) :=
    tendsto_subtype_rng.2 (h1.comp h0)
  have h5 : Tendsto Y' atTop (𝓝 (hb.infiniteVolumeDynamics d a β t p.2)) :=
    tendsto_subtype_rng.2 (h2.comp h0)
  have hc := continuous_gnsVector (hb.infiniteVolumeFunctional hs)
  refine mem_closure_of_tendsto
    (((hc.tendsto _).comp h4).prodMk_nhds ((hc.tendsto _).comp h5))
    (Eventually.of_forall fun Λ ↦ ?_)
  exact ⟨(X' Λ, Y' Λ), hXY _ Finset.subset_union_left, rfl⟩

/-- **The Hamiltonian of the infinite lattice is essentially self-adjoint on the local vectors**:
the closure of the operator `O Ω ↦ [H, O] Ω` is the self-adjoint generator of the dynamics. -/
theorem IsLinkBasis.closure_infiniteVolumeHamiltonian :
    (hb.infiniteVolumeHamiltonian hs).IsClosable ∧
      (hb.infiniteVolumeHamiltonian hs).closure = (hb.vacuumFlow hs).generator :=
  (hb.isStateFlow_infiniteVolumeDynamics hs).closure_gnsHamiltonian
    (hb.isSymmetricRelation_localCommutators hs) (hb.infiniteVolumeHamiltonian_le_generator hs)
    fun _ hp t ↦ hb.dynamics_mem_closure_gnsGraph hs hp t

/-- **The spectral gap of the closure of the local Hamiltonian**: it is self-adjoint, `0` is a
simple eigenvalue, and the rest of the spectrum is in `[(4/5) c a, ∞)`. -/
theorem IsLinkBasis.isGappedOperator_closure_infiniteVolumeHamiltonian :
    IsGappedOperator (hb.infiniteVolumeHamiltonian hs).closure 0 (4 / 5 * (c * a)) := by
  rw [(hb.closure_infiniteVolumeHamiltonian hs).2]
  exact hb.isGappedOperator_vacuumFlow_generator hs

end YangMills

end LGT

end
