/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkEnergyBridge
import LGTLean.Reduction.GroundStateInvariance
import LGTLean.Reduction.VacuumTransport

/-!
# From a ground state in the site picture to the Hamiltonian on the gauge-invariant states

Let the Hamiltonian of a gauge theory with fermions of masses `m_v` have, in the site picture, a
ground state `Ω` with `Q` fermions and energy `E₀`, and a gap `Δ`, on the gauge-invariant states.

* The closed Hamiltonian on the Hilbert space of the gauge-invariant states has the simple lowest
  eigenvalue `E₀`, and the rest of its spectrum is at least `E₀ + Δ`
  (`LGT.YangMills.isGappedOperator_of_isGappedGroundStateOn`).
* If the masses are `m_v - s`, with a chemical potential `s`, the lowest energies `E(N₁)` for the
  masses `m_v` satisfy `E(Q) - s Q = E₀` and `E(N₁) - s N₁ ≥ E₀ + Δ` for `N₁ ≠ Q`
  (`LGT.YangMills.add_le_of_mem_quarkEnergies`, `LGT.YangMills.isLeast_quarkEnergies`).
-/

open Filter ManyBody MeasureTheory Topology LGT.FluxTail LGT.LocalCutoff
open scoped TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem MatterSites FermionFock

section Spectrum

universe u

variable {G : Type u} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E P H : Type*} [LinearOrder V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] [Fintype H]
  {Λ : Lattice V E} {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {κM : V → Type*} [∀ v, Fintype (κM v)] {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)}
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))} {K : (system Λ matter).KogutSusskind P H}
  {τ : ∀ v, Module.End ℂ (MM v)} {w : ∀ v, κM v → ℝ} {a : E → ℝ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}

/-- **A gap of the Rayleigh bounds is a gap in the spectrum** of the closed Hamiltonian of a compact
gauge theory with fermions on the Hilbert space of the gauge-invariant states. -/
theorem isGappedOperator_fermionicHamiltonian [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hT : IsColourBasis T)
    (hE : ∀ e, K.electric e = (a e : ℂ) • casimir T) (ha : ∀ e, 0 < a e)
    (hm : ∀ v, (matter v).IsFermionSite (bM v) (τ v) (K.mass v) (w v)) (hK : K.IsHermitian)
    (hτ : ∀ v, τ v ∈ (matter v).invariants) {E₀ Δ : ℝ}
    (hval : minMaxValue bM μ (K.fermionicHamiltonian τ) (system Λ matter).physical 0 = E₀)
    (hΔ : 0 < Δ)
    (hne : (rayleighBounds bM μ (K.fermionicHamiltonian τ) (system Λ matter).physical 0).Nonempty)
    (hsec : ∀ e ∈ rayleighBounds bM μ (K.fermionicHamiltonian τ) (system Λ matter).physical 1,
      E₀ + Δ ≤ e) :
    IsGappedOperator (closedOperator bM μ hD (K.fermionicHamiltonian τ)
      (fermionicHamiltonian_mem_physical K hτ)) E₀ Δ := by
  obtain ⟨s', R', hR'⟩ := exists_isCompactResolvent_fermionicHamiltonian (hD := hD) (hU := hU) μ hT
    hE ha hm hK
    (fun _ hx ↦ mem_physical_of_commute_gauge (commute_gauge_electric_add_mass K hτ) hx)
    (fun _ hx ↦ mem_physical_of_commute_gauge (commute_gauge_couplings K hτ) hx)
    (fermionicHamiltonian_mem_physical K hτ)
  subst hval
  have key := hR'.isGappedOperator (Δ := Δ) (injective_toStateSpace bM μ hU)
    (by rw [ritzBounds_toStateSpace]; exact hne) hΔ fun e he ↦ by
      rw [ritzBounds_toStateSpace] at he
      rw [ritzValue_toStateSpace]
      exact hsec e he
  rwa [ritzValue_toStateSpace] at key

end Spectrum

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  {b : Module.Basis κ ℂ (Space D)} {o : κ} {Λ : Lattice V E} {f : κ → ℕ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D} {ev : κ → ℝ} {a₀ : ℝ} {m : V → ℝ}

local notation "𝐁" => productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b
local notation "𝐉" => modelL2 (V := V) (E := E) b (basis n) o ∅

/-- The plaquettes and the hopping terms are self-adjoint. -/
theorem isSelfAdjoint_sum_quarkTerm (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ) :
    IsSelfAdjoint (∑ i, quarkTerm b Λ plaq β t r i) := by
  classical
  rw [← sum_couplingFamily_apply r Finset.univ]
  exact isSelfAdjoint_sum _ fun X _ ↦ isSelfAdjoint_couplingFamily hU r hUl Finset.univ X

/-! ### The numbers of the fermions -/

section Numbers

variable {r : V ↪ ℕ} {s E₀ Δ : ℝ} {Q N₁ : ℕ} {Ω : ConfigL2 (E ⊕ V) (κ × Finset n)}
  (hΩ : IsGappedGroundStateOn
    (physicalSubspace b (basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
    (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ (m v - s) * S.card)
    (∑ i, quarkTerm b Λ plaq β t r i) Ω E₀ Δ)
  (hQ : Ω ∈ numberSubspace κ V E Finset.card Q)

omit [LinearOrder n] [DecidableEq V] [DecidableEq E] in
/-- The chemical potential in the energies of a configuration. -/
theorem latticeEnergy_sub (x : E ⊕ V → κ × Finset n) :
    MatterLattice.latticeEnergy ev (fun _ ↦ a₀) (fun v S ↦ (m v - s) * S.card) x =
      MatterLattice.latticeEnergy ev (fun _ ↦ a₀) (fun v S ↦ m v * S.card) x -
        s * (MatterSites.totalNumber Finset.card x : ℕ) := by
  rw [MatterLattice.latticeEnergy, MatterLattice.latticeEnergy, MatterSites.totalNumber,
    add_sub_assoc]
  congr 1
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ sub_mul _ _ _

/-- A trial state for the masses `m_v - s` with `N₁` fermions gives a mean energy for the masses
`m_v`. -/
theorem _root_.LGT.FluxTail.HasTrialState.mem_quarkEnergies {e : ℝ}
    (h : HasTrialState (physicalSubspace b (basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ ⊓
        numberSubspace κ V E Finset.card N₁)
      (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ (m v - s) * S.card)
      (∑ i, quarkTerm b Λ plaq β t r i) e) :
    ∃ e' ∈ quarkEnergies b ev o Λ plaq β t a₀ m r N₁, e' ≤ e + s * N₁ := by
  obtain ⟨ψ, hψ, hψ1, φ, hφ, hle⟩ := h
  refine ⟨_, ⟨ψ, hψ, hψ1, φ + ((s * N₁ : ℝ) : ℂ) • ψ, fun x ↦ ?_, rfl⟩, ?_⟩
  · change φ x + ((s * N₁ : ℝ) : ℂ) * ψ x = _
    rw [hφ, latticeEnergy_sub]
    by_cases hx : MatterSites.totalNumber Finset.card x = N₁
    · rw [hx]; push_cast; ring
    · rw [hψ.2 x hx]; ring
  · rw [add_right_comm, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ1,
      Complex.add_re]
    simpa using hle

include hΩ hQ

/-- **The energies of the states with another number of fermions** are above the gap. -/
theorem add_le_of_mem_quarkEnergies (hT : IsColourBasis T)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (hev0 : ∀ k, 0 ≤ ev k)
    (hfin : ∀ c, {k | ev k ≤ c}.Finite) (hN : N₁ ≠ Q) {e : ℝ}
    (he : e ∈ quarkEnergies b ev o Λ plaq β t a₀ m r N₁) : E₀ + Δ + s * N₁ ≤ e := by
  classical
  obtain ⟨ψ, hψ, hψ1, φ, hφ, rfl⟩ := he
  have h0 : ⟪Ω, ψ⟫_ℂ = 0 := by
    rw [lp.inner_eq_tsum]
    refine (tsum_congr fun x ↦ ?_).trans tsum_zero
    by_cases hx : MatterSites.totalNumber Finset.card x = Q
    · rw [hψ.2 x fun h ↦ hN (h.symm.trans hx), inner_zero_right]
    · rw [hQ x hx, inner_zero_left]
  have h1 := (hΩ.isGappedGroundSpaceOn).gap_of_forall_eq
    (B := MatterLattice.energyBox E V (Finset n) ev)
    (MatterLattice.finite_energyBox hfin) MatterLattice.monotone_energyBox
    (MatterLattice.exists_mem_energyBox hev0)
    (fun j ψ hψ ↦ MatterLattice.cut_energyBox_mem_physicalSubspace hl hr
      (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary hT hev j hψ) (x := ψ)
    (y := φ + (∑ i, quarkTerm b Λ plaq β t r i) ψ - ((s * N₁ : ℝ) : ℂ) • ψ) (fun x ↦ by
      change φ x + (∑ i, quarkTerm b Λ plaq β t r i) ψ x - ((s * N₁ : ℝ) : ℂ) * ψ x = _
      rw [hφ, latticeEnergy_sub]
      by_cases hx : MatterSites.totalNumber Finset.card x = N₁
      · rw [hx]; push_cast; ring
      · rw [hψ.2 x hx]; ring) hψ.1 fun _ ↦ h0
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ1, Complex.sub_re] at h1
  simp only [Complex.coe_algebraMap, one_pow, mul_one, Complex.ofReal_one, Complex.ofReal_re] at h1
  linarith

/-- **The energy of the ground state** is the least energy of the states with its number of
fermions. -/
theorem isLeast_quarkEnergies (hΔ : 0 ≤ Δ) (hT : IsColourBasis T)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (hev0 : ∀ k, 0 ≤ ev k)
    (hfin : ∀ c, {k | ev k ≤ c}.Finite) :
    IsLeast (quarkEnergies b ev o Λ plaq β t a₀ m r Q) (E₀ + s * Q) := by
  classical
  have key : ∀ (ψ φ : ConfigL2 (E ⊕ V) (κ × Finset n)),
      ψ ∈ numberSubspace κ V E Finset.card Q →
      (∀ x, φ x = ((MatterLattice.latticeEnergy ev (fun _ ↦ a₀) (fun v S ↦ m v * S.card) x : ℝ) :
        ℂ) * ψ x) → ∀ x, (φ + (∑ i, quarkTerm b Λ plaq β t r i) ψ - ((s * Q : ℝ) : ℂ) • ψ) x =
          ((MatterLattice.latticeEnergy ev (fun _ ↦ a₀) (fun v S ↦ (m v - s) * S.card) x : ℝ) :
            ℂ) * ψ x + (∑ i, quarkTerm b Λ plaq β t r i) ψ x := fun ψ φ hψ hφ x ↦ by
    change φ x + (∑ i, quarkTerm b Λ plaq β t r i) ψ x - ((s * Q : ℝ) : ℂ) * ψ x = _
    rw [hφ, latticeEnergy_sub]
    by_cases hx : MatterSites.totalNumber Finset.card x = Q
    · rw [hx]; push_cast; ring
    · rw [hψ x hx]; ring
  have hone : ∀ ψ : ConfigL2 (E ⊕ V) (κ × Finset n), ‖ψ‖ = 1 → ⟪ψ, ψ⟫_ℂ = 1 := fun ψ h ↦ by
    rw [inner_self_eq_norm_sq_to_K, h]; simp
  constructor
  · refine ⟨Ω, ⟨hΩ.mem, hQ⟩, hΩ.norm_eq_one, ((E₀ + s * Q : ℝ) : ℂ) • Ω -
      (∑ i, quarkTerm b Λ plaq β t r i) Ω, fun x ↦ ?_, ?_⟩
    · have h1 := hΩ.eigen x
      rw [latticeEnergy_sub] at h1
      change ((E₀ + s * Q : ℝ) : ℂ) * Ω x - (∑ i, quarkTerm b Λ plaq β t r i) Ω x = _
      by_cases hx : MatterSites.totalNumber Finset.card x = Q
      · rw [hx] at h1
        push_cast at h1 ⊢
        linear_combination -h1
      · rw [hQ x hx] at h1 ⊢
        rw [mul_zero, mul_zero, zero_add] at h1
        rw [h1]; ring
    · rw [sub_add_cancel, inner_smul_right, hone _ hΩ.norm_eq_one, mul_one, Complex.ofReal_re]
  · rintro e ⟨ψ, hψ, hψ1, φ, hφ, rfl⟩
    have h1 := hΩ.mul_norm_sq_le_inner hΔ (isSelfAdjoint_sum_quarkTerm hU hUl r)
      (MatterLattice.finite_energyBox (E := E) (V := V) (m := Finset n) hfin)
      MatterLattice.monotone_energyBox (MatterLattice.exists_mem_energyBox hev0)
      (fun j ψ hψ ↦ MatterLattice.cut_energyBox_mem_physicalSubspace hl hr
        (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary hT hev j hψ) hψ.1
      (key ψ φ hψ.2 hφ)
    rw [inner_sub_right, inner_smul_right, hone _ hψ1, hψ1, Complex.sub_re, mul_one,
      Complex.ofReal_re, one_pow, mul_one] at h1
    linarith

end Numbers

/-! ### The spectrum -/

/-- A linear form vanishes on a vector of a two-dimensional space. -/
theorem exists_mem_ne_zero_of_finrank_eq_two {M : Type*} [AddCommGroup M] [Module ℂ M]
    {W : Submodule ℂ M} (hW : Module.finrank ℂ W = 1 + 1) (φ : M →ₗ[ℂ] ℂ) :
    ∃ x ∈ W, x ≠ 0 ∧ φ x = 0 := by
  have : Module.Finite ℂ W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨⟨x, hx⟩, hxφ, hx0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := φ ∘ₗ W.subtype)
      (by rw [hW, Module.finrank_self]; omega))
  exact ⟨x, hx, fun h ↦ hx0 (Subtype.ext h), hxφ⟩

/-- **The Rayleigh bounds** of the Hamiltonian on the gauge-invariant states of the tensor product:
the lowest value is `E₀`, and every bound at level one is at least `E₀ + Δ`. -/
theorem minMaxBoundsOn_of_isGappedGroundStateOn [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) (hdet : ∀ g, (D g).det = 1)
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ) {E₀ Δ : ℝ} (hΔ : 0 < Δ) {Q : ℕ}
    {Ω : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hΩ : IsGappedGroundStateOn
      (physicalSubspace b (basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
      (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ m v * S.card)
      (∑ i, quarkTerm b Λ plaq β t r i) Ω E₀ Δ)
    (hQ : Ω ∈ numberSubspace κ V E Finset.card Q) :
    letI := rankOrder r
    (∀ ε > 0, ∃ e ∈ minMaxBoundsOn 𝐁 (massiveHamiltonian hT β plaq t (fun _ ↦ a₀) m)
        (system Λ fun v ↦ massiveMatter D (m v)).physical 0, e ≤ E₀ + ε) ∧
      (∀ e ∈ minMaxBoundsOn 𝐁 (massiveHamiltonian hT β plaq t (fun _ ↦ a₀) m)
        (system Λ fun v ↦ massiveMatter D (m v)).physical 0, E₀ ≤ e) ∧
      ∀ e ∈ minMaxBoundsOn 𝐁 (massiveHamiltonian hT β plaq t (fun _ ↦ a₀) m)
        (system Λ fun v ↦ massiveMatter D (m v)).physical 1, E₀ + Δ ≤ e := by
  classical
  let _ := rankOrder r
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hev0 : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hc.trans (hb.le_ev k hk)
  set H := massiveHamiltonian hT β plaq t (fun _ ↦ a₀) m with hH
  set d := MatterLattice.latticeEnergy (E := E) ev (fun _ ↦ a₀)
    (fun (v : V) (S : Finset n) ↦ m v * S.card) with hd
  set A := ∑ i, quarkTerm b Λ plaq β t r i with hA
  set L := (system Λ fun v ↦ massiveMatter D (m v)).physical with hLdef
  have hform : ∀ x, energyForm d A (𝐉 x) = (basisInner 𝐁 x (H x)).re := fun x ↦
    energyForm_modelL2_massive hT hdet hU hUl hb.casimir_eq r x
  have hnorm : ∀ x, ‖𝐉 x‖ ^ 2 = (basisInner 𝐁 x x).re := norm_modelL2_sq b (basis n) o ∅
  have hphys : ∀ x ∈ L, 𝐉 x ∈ physicalSubspace b (basis n) Λ (fun _ : V ↦ FermionFock.matter D)
      o ∅ := fun x hx ↦ (mem_physical_iff_modelL2 hl hr hU hdet m).1 hx
  have hsupp : ∀ x, (Function.support (𝐉 x)).Finite := fun x ↦
    (((𝐁).repr x).support.finite_toSet.image (modelConfig o ∅)).subset fun k hk ↦ by
      by_cases hkr : k ∈ Set.range (modelConfig (V := V) (E := E) o (∅ : Finset n))
      · obtain ⟨q, rfl⟩ := hkr
        refine ⟨q, Finset.mem_coe.2 (Finsupp.mem_support_iff.2 ?_), rfl⟩
        rwa [← modelL2_apply_modelConfig b (basis n) o ∅]
      · exact absurd (modelL2_apply_of_notMem b (basis n) o ∅ _ hkr) hk
  have hbox : ∀ j, ∀ ψ ∈ physicalSubspace b (basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
      cut (MatterLattice.energyBox E V (Finset n) ev j) ψ ∈
        physicalSubspace b (basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ := fun j ψ hψ ↦
    MatterLattice.cut_energyBox_mem_physicalSubspace hl hr
      (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary hT hb.casimir_eq j hψ
  have hpos : ∀ x ≠ 0, 0 < ‖𝐉 x‖ ^ 2 := fun x hx ↦ by
    have h1 : 𝐉 x ≠ 0 := fun h ↦ hx (modelL2_injective (h.trans (map_zero _).symm))
    positivity
  -- the lowest value
  have hlow : ∀ e ∈ minMaxBoundsOn 𝐁 H L 0, E₀ ≤ e := by
    rintro e ⟨W, hWL, hW, hWe⟩
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff W).1 (by
      rintro rfl
      simp at hW)
    have h1 := hΩ.le_energyForm
      (MatterLattice.finite_energyBox (E := E) (V := V) (m := Finset n) hb.finite)
      MatterLattice.monotone_energyBox (MatterLattice.exists_mem_energyBox hev0)
      (isSelfAdjoint_sum_quarkTerm hU hUl r) (fun j ↦ hbox j _ hΩ.mem) hΔ.le (hphys x (hWL hx))
      (hsupp x)
    have h2 := hWe x hx
    rw [← hform, ← hnorm] at h2
    exact le_of_mul_le_mul_right (h1.trans h2) (hpos x hx0)
  have hΩ' : IsGappedGroundStateOn
      (physicalSubspace b (basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
      (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ (m v - 0) * S.card)
      (∑ i, quarkTerm b Λ plaq β t r i) Ω E₀ Δ := by
    simpa only [sub_zero] using hΩ
  have hmem := (isLeast_quarkEnergies hΩ' hQ hΔ.le hT hl hr hU hUl hb.casimir_eq hev0 hb.finite).1
  rw [zero_mul, add_zero] at hmem
  have hup : ∀ ε > 0, ∃ e ∈ minMaxBoundsOn 𝐁 H L 0, e ≤ E₀ + ε := fun ε hε ↦ by
    obtain ⟨e, he, hle⟩ := (approx_quarkEnergies (o := o) (Λ := Λ) (plaq := plaq) (β := β) (t := t)
      (a₀ := a₀) (m := m) hT hdet hl hr hU hUl hb.casimir_eq hev0 hb.finite r Q).2 E₀ hmem ε hε
    exact ⟨e, minMaxBoundsOn_mono inf_le_left he, hle⟩
  -- the second value
  have hsec : ∀ e ∈ minMaxBoundsOn 𝐁 H L 1, E₀ + Δ ≤ e := by
    rintro e ⟨W, hWL, hW, hWe⟩
    obtain ⟨x, hx, hx0', hxφ⟩ := exists_mem_ne_zero_of_finrank_eq_two hW
      ((innerSL ℂ Ω).toLinearMap ∘ₗ modelL2 (V := V) (E := E) b (basis n) o ∅)
    have h1 := hΩ.gap (𝐉 x) (hphys x (hWL hx)) (hsupp x) hxφ
    have h2 := hWe x hx
    rw [← hform, ← hnorm] at h2
    exact le_of_mul_le_mul_right (h1.trans h2) (hpos x hx0')
  exact ⟨hup, hlow, hsec⟩

/-- **The spectrum on the gauge-invariant states.** A ground state in the site picture with a
definite number of fermions and a gap `Δ` on the gauge-invariant states gives a simple lowest
eigenvalue and the gap `Δ` of the closed Hamiltonian on the Hilbert space of the gauge-invariant
states. -/
theorem isGappedOperator_of_isGappedGroundStateOn [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hb : IsLinkBasis μ hD hU T b ev o c) (ha₀ : 0 < a₀)
    (hT : IsColourBasis T) (hdet : ∀ g, (D g).det = 1)
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ) {E₀ Δ : ℝ} (hΔ : 0 < Δ) {Q : ℕ}
    {Ω : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hΩ : IsGappedGroundStateOn
      (physicalSubspace b (basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
      (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ m v * S.card)
      (∑ i, quarkTerm b Λ plaq β t r i) Ω E₀ Δ)
    (hQ : Ω ∈ numberSubspace κ V E Finset.card Q) :
    letI := rankOrder r
    IsGappedOperator (closedOperator (fun _ : V ↦ basis n) μ hD
      (massiveHamiltonian hT β plaq t (fun _ ↦ a₀) m)
        (massiveHamiltonian_mem_physical (Λ := Λ) hT β plaq t (fun _ ↦ a₀) m)) E₀ Δ := by
  classical
  let _ := rankOrder r
  set H := massiveHamiltonian hT β plaq t (fun _ ↦ a₀) m with hH
  set L := (system Λ fun v ↦ massiveMatter D (m v)).physical with hLdef
  obtain ⟨hup, hlow, hsec⟩ := minMaxBoundsOn_of_isGappedGroundStateOn μ hc hb hT hdet hUl r hΔ hΩ hQ
  have hne : (minMaxBoundsOn 𝐁 H L 0).Nonempty := by
    obtain ⟨e, he, -⟩ := hup 1 one_pos
    exact ⟨e, he⟩
  have hval : minMaxValue (fun _ : V ↦ basis n) μ H L 0 = E₀ := by
    rw [minMaxValue, rayleighBounds_eq _ μ hD hU hb.haarInner_eq]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_csInf hne hlow)
    obtain ⟨e, he, hle⟩ := hup ε hε
    exact (csInf_le ⟨E₀, hlow⟩ he).trans hle
  exact isGappedOperator_fermionicHamiltonian μ hU hT
    (K := massiveCouplings Λ hT (fun _ ↦ a₀) β plaq m t) (a := fun _ ↦ a₀) (fun _ ↦ rfl)
    (fun _ ↦ ha₀) (fun v ↦ isFermionSite_massiveMatter D (m v)) isHermitian_massiveCouplings
    (fun v ↦ Matter.mem_twist_invariants _ _ (parity_mem_invariants D)) hval hΔ
    (by rw [rayleighBounds_eq _ μ hD hU hb.haarInner_eq]; exact hne)
    fun e he ↦ by
      rw [rayleighBounds_eq _ μ hD hU hb.haarInner_eq] at he
      exact hsec e he

end YangMills

end LGT

end
