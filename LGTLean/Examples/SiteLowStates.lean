/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SiteGroundState
import LGTLean.Net.LowEigenspace
import LGTLean.Reduction.LowStatesCut
import LGTLean.Reduction.SectorBounds

/-!
# From several low states in the site picture to the Hamiltonian on the gauge-invariant states

Let the Hamiltonian of a gauge theory with fermions of masses `m_v` have, in the site picture and on
the gauge-invariant states, `N` low states with energies in `[E₀, E₀ + δ]` and the gap `Δ > δ` above
`E₀`. Then the closed Hamiltonian on the Hilbert space of the gauge-invariant states has exactly
`N` eigenvalues, counted with multiplicity, below `E₀ + Δ`; they lie in `[E₀, E₀ + δ]`, and the rest
of the spectrum is in `[E₀ + Δ, ∞)`
(`LGT.YangMills.hasLowEigenspace_of_isGappedGroundSpaceOn`). For one state this is
`LGT.YangMills.isGappedOperator_of_isGappedGroundStateOn`.

If the masses are `m_v - s`, with a chemical potential `s`, and the low states have `Q` fermions,
the energies for the masses `m_v` of the states with `N₁` fermions are at least `E₀ + s N₁`, and at
least `E₀ + Δ + s N₁` for `N₁ ≠ Q`
(`LGT.YangMills.le_of_mem_quarkEnergies_of_groundSpace`).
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

/-- **The Rayleigh bounds give the low eigenvalues** of the closed Hamiltonian of a compact gauge
theory with fermions on the Hilbert space of the gauge-invariant states. -/
theorem hasLowEigenspace_fermionicHamiltonian [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hT : IsColourBasis T)
    (hE : ∀ e, K.electric e = (a e : ℂ) • casimir T) (ha : ∀ e, 0 < a e)
    (hm : ∀ v, (matter v).IsFermionSite (bM v) (τ v) (K.mass v) (w v)) (hK : K.IsHermitian)
    (hτ : ∀ v, τ v ∈ (matter v).invariants) {N : ℕ} {E₀ δ Δ : ℝ}
    (h0 : ∀ e ∈ rayleighBounds bM μ (K.fermionicHamiltonian τ) (system Λ matter).physical 0, E₀ ≤ e)
    (h1 : ∀ ε > 0, ∃ e ∈ rayleighBounds bM μ (K.fermionicHamiltonian τ)
      (system Λ matter).physical (N - 1), e ≤ E₀ + δ + ε)
    (h2 : ∀ e ∈ rayleighBounds bM μ (K.fermionicHamiltonian τ) (system Λ matter).physical N,
      E₀ + Δ ≤ e) :
    HasLowEigenspace (closedOperator bM μ hD (K.fermionicHamiltonian τ)
      (fermionicHamiltonian_mem_physical K hτ)) N E₀ δ Δ := by
  obtain ⟨s', R', hR'⟩ := exists_isCompactResolvent_fermionicHamiltonian (hD := hD) (hU := hU) μ hT
    hE ha hm hK
    (fun _ hx ↦ mem_physical_of_commute_gauge (commute_gauge_electric_add_mass K hτ) hx)
    (fun _ hx ↦ mem_physical_of_commute_gauge (commute_gauge_couplings K hτ) hx)
    (fermionicHamiltonian_mem_physical K hτ)
  refine hR'.hasLowEigenspace (injective_toStateSpace bM μ hU) ?_ ?_ ?_
  · rw [ritzBounds_toStateSpace]; exact h0
  · rw [ritzBounds_toStateSpace]; exact h1
  · rw [ritzBounds_toStateSpace]; exact h2

end Spectrum

/-- Finitely many linear forms vanish on a vector of a space of larger dimension. -/
theorem exists_mem_ne_zero_of_lt_finrank {M : Type*} [AddCommGroup M] [Module ℂ M]
    {W : Submodule ℂ M} {N : ℕ} (hW : Module.finrank ℂ W = N + 1) (φ : Fin N → M →ₗ[ℂ] ℂ) :
    ∃ x ∈ W, x ≠ 0 ∧ ∀ i, φ i x = 0 := by
  have : Module.Finite ℂ W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨⟨x, hx⟩, hxφ, hx0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (LinearMap.pi φ) ∘ₗ W.subtype)
      (by rw [hW, Module.finrank_fin_fun]; omega))
  exact ⟨x, hx, fun h ↦ hx0 (Subtype.ext h), fun i ↦ congrFun hxφ i⟩

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  {b : Module.Basis κ ℂ (Space D)} {o : κ} {Λ : Lattice V E} {f : κ → ℕ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D} {ev : κ → ℝ} {a₀ : ℝ} {m : V → ℝ}

local notation "𝐁" => productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b
local notation "𝐉" => modelL2 (V := V) (E := E) b (basis n) o ∅

/-- **The Rayleigh bounds** of the Hamiltonian on the gauge-invariant states of the tensor product,
for `N` low states in the site picture. -/
theorem minMaxBoundsOn_of_isGappedGroundSpaceOn [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) (hdet : ∀ g, (D g).det = 1)
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ) {N : ℕ} (hN : 0 < N)
    {Ψ : Fin N → ConfigL2 (E ⊕ V) (κ × Finset n)} {E' : Fin N → ℝ} {E₀ δ Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hΨ : IsGappedGroundSpaceOn
      (physicalSubspace b (basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
      (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ m v * S.card)
      (∑ i, quarkTerm b Λ plaq β t r i) Ψ E' E₀ δ Δ) :
    letI := rankOrder r
    (∀ e ∈ minMaxBoundsOn 𝐁 (massiveHamiltonian hT β plaq t (fun _ ↦ a₀) m)
        (system Λ fun v ↦ massiveMatter D (m v)).physical 0, E₀ ≤ e) ∧
      (∀ ε > 0, ∃ e ∈ minMaxBoundsOn 𝐁 (massiveHamiltonian hT β plaq t (fun _ ↦ a₀) m)
        (system Λ fun v ↦ massiveMatter D (m v)).physical (N - 1), e ≤ E₀ + δ + ε) ∧
      ∀ e ∈ minMaxBoundsOn 𝐁 (massiveHamiltonian hT β plaq t (fun _ ↦ a₀) m)
        (system Λ fun v ↦ massiveMatter D (m v)).physical N, E₀ + Δ ≤ e := by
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
  have hphys : ∀ x, x ∈ L ↔ 𝐉 x ∈ physicalSubspace b (basis n) Λ
      (fun _ : V ↦ FermionFock.matter D) o ∅ := fun x ↦ mem_physical_iff_modelL2 hl hr hU hdet m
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
  have hfin := MatterLattice.finite_energyBox (E := E) (V := V) (m := Finset n) hb.finite
  have hpos : ∀ x ≠ 0, 0 < ‖𝐉 x‖ ^ 2 := fun x hx ↦ by
    have h1 : 𝐉 x ≠ 0 := fun h ↦ hx (modelL2_injective (h.trans (map_zero _).symm))
    positivity
  refine ⟨?_, fun ε hε ↦ ?_, ?_⟩
  · -- the lowest value
    rintro e ⟨W, hWL, hW, hWe⟩
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff W).1 (by
      rintro rfl
      simp at hW)
    have := FiniteDimensional.span_of_finite ℂ (Set.finite_range Ψ)
    have h1 := hΨ.le_energyForm hfin MatterLattice.monotone_energyBox
      (MatterLattice.exists_mem_energyBox hev0) hbox (isSelfAdjoint_sum_quarkTerm hU hUl r)
      ((hphys x).1 (hWL hx)) (hsupp x)
    have h3 : 0 ≤ Δ * (‖𝐉 x‖ ^ 2 - ‖(Submodule.span ℂ (Set.range Ψ)).starProjection (𝐉 x)‖ ^ 2) :=
      mul_nonneg hΔ (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _)
        (Submodule.norm_starProjection_apply_le _ _) 2))
    have h2 := hWe x hx
    rw [← hform, ← hnorm] at h2
    exact le_of_mul_le_mul_right (by linarith) (hpos x hx0)
  · -- the restrictions of the low states to a finite set
    obtain ⟨M, hM⟩ := hΨ.exists_cut_energy_le hfin MatterLattice.monotone_energyBox
      (MatterLattice.exists_mem_energyBox hev0) hε
    have hex : ∀ i, ∃ x, 𝐉 x = cut (MatterLattice.energyBox E V (Finset n) ev M) (Ψ i) := fun i ↦
      exists_modelL2_eq ((hfin M).subset fun k hk ↦ by
        by_contra h
        exact hk (cut_apply_of_notMem h _)) (hbox M _ (hΨ.mem i)).2
    choose x hx using hex
    have hxc : ∀ c : Fin N → ℂ, 𝐉 (∑ i, c i • x i) =
        cut (MatterLattice.energyBox E V (Finset n) ev M) (∑ i, c i • Ψ i) := fun c ↦ by
      simp only [map_sum, map_smul, hx]
    have hlin : LinearIndependent ℂ x := by
      rw [Fintype.linearIndependent_iff]
      intro c hc0 i
      have h1 := (hM c).1 (by rw [← hxc, hc0, map_zero])
      rw [h1]; rfl
    refine ⟨E₀ + δ + ε, ⟨Submodule.span ℂ (Set.range x), ?_, ?_, fun y hy ↦ ?_⟩, le_rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (hphys _).2 (hx i ▸ hbox M _ (hΨ.mem i))
    · rw [finrank_span_eq_card hlin, Fintype.card_fin]; omega
    · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hy
      rw [← hform, ← hnorm, hxc]
      exact (hM c).2
  · -- the values above the gap
    rintro e ⟨W, hWL, hW, hWe⟩
    obtain ⟨x, hx, hx0', hxφ⟩ := exists_mem_ne_zero_of_lt_finrank hW fun i ↦
      ((innerSL ℂ (Ψ i)).toLinearMap ∘ₗ modelL2 (V := V) (E := E) b (basis n) o ∅)
    have h1 := hΨ.gap (𝐉 x) ((hphys x).1 (hWL hx)) (hsupp x) hxφ
    have h2 := hWe x hx
    rw [← hform, ← hnorm] at h2
    exact le_of_mul_le_mul_right (h1.trans h2) (hpos x hx0')

/-- **The spectrum on the gauge-invariant states.** `N` low states in the site picture with energies
in `[E₀, E₀ + δ]` and the gap `Δ` on the gauge-invariant states give exactly `N` eigenvalues of the
closed Hamiltonian on the Hilbert space of the gauge-invariant states below `E₀ + Δ`. -/
theorem hasLowEigenspace_of_isGappedGroundSpaceOn [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hb : IsLinkBasis μ hD hU T b ev o c) (ha₀ : 0 < a₀) (hT : IsColourBasis T)
    (hdet : ∀ g, (D g).det = 1) (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ)
    {N : ℕ} (hN : 0 < N) {Ψ : Fin N → ConfigL2 (E ⊕ V) (κ × Finset n)} {E' : Fin N → ℝ}
    {E₀ δ Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hΨ : IsGappedGroundSpaceOn
      (physicalSubspace b (basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
      (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ m v * S.card)
      (∑ i, quarkTerm b Λ plaq β t r i) Ψ E' E₀ δ Δ) :
    letI := rankOrder r
    HasLowEigenspace (closedOperator (fun _ : V ↦ basis n) μ hD
      (massiveHamiltonian hT β plaq t (fun _ ↦ a₀) m)
        (massiveHamiltonian_mem_physical (Λ := Λ) hT β plaq t (fun _ ↦ a₀) m)) N E₀ δ Δ := by
  classical
  let _ := rankOrder r
  obtain ⟨h0, h1, h2⟩ := minMaxBoundsOn_of_isGappedGroundSpaceOn μ hc hb hT hdet hUl r hN hΔ hΨ
  exact hasLowEigenspace_fermionicHamiltonian μ hU hT
    (K := massiveCouplings Λ hT (fun _ ↦ a₀) β plaq m t) (a := fun _ ↦ a₀) (fun _ ↦ rfl)
    (fun _ ↦ ha₀) (fun v ↦ isFermionSite_massiveMatter D (m v)) isHermitian_massiveCouplings
    (fun v ↦ Matter.mem_twist_invariants _ _ (parity_mem_invariants D))
    (by rw [rayleighBounds_eq _ μ hD hU hb.haarInner_eq]; exact h0)
    (by rw [rayleighBounds_eq _ μ hD hU hb.haarInner_eq]; exact h1)
    (by rw [rayleighBounds_eq _ μ hD hU hb.haarInner_eq]; exact h2)

/-! ### The numbers of the fermions -/

section Numbers

variable {r : V ↪ ℕ} {s E₀ δ Δ : ℝ} {Q N₁ N : ℕ} {Ψ : Fin N → ConfigL2 (E ⊕ V) (κ × Finset n)}
  {E' : Fin N → ℝ}
  (hΨ : IsGappedGroundSpaceOn
    (physicalSubspace b (basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
    (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ (m v - s) * S.card)
    (∑ i, quarkTerm b Λ plaq β t r i) Ψ E' E₀ δ Δ)
  (hQ : ∀ i, Ψ i ∈ numberSubspace κ V E Finset.card Q)

omit [DecidableEq V] [DecidableEq E] [LinearOrder n] [Fintype P] in
/-- The operator with the masses `m_v - s` on a state with `N₁` fermions. -/
private theorem apply_sub_smul {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ]
      ConfigL2 (E ⊕ V) (κ × Finset n)} {ψ φ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hψ : ψ ∈ numberSubspace κ V E Finset.card N₁)
    (hφ : ∀ x, φ x = ((MatterLattice.latticeEnergy ev (fun _ ↦ a₀) (fun v S ↦ m v * S.card) x : ℝ) :
      ℂ) * ψ x) (x : E ⊕ V → κ × Finset n) :
    (φ + A ψ - ((s * N₁ : ℝ) : ℂ) • ψ) x =
      ((MatterLattice.latticeEnergy ev (fun _ ↦ a₀) (fun v S ↦ (m v - s) * S.card) x : ℝ) : ℂ) *
        ψ x + A ψ x := by
  change φ x + A ψ x - ((s * N₁ : ℝ) : ℂ) * ψ x = _
  rw [hφ, latticeEnergy_sub]
  by_cases hx : MatterSites.totalNumber Finset.card x = N₁
  · rw [hx]; push_cast; ring
  · rw [hψ x hx]; ring

/-- **A lower bound in a sector** is one of the energies of its states for the masses `m_v`. -/
theorem _root_.LGT.FluxTail.HasEnergyBound.le_of_mem_quarkEnergies {e₀ e : ℝ}
    (h : HasEnergyBound (physicalSubspace b (basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ ⊓
        numberSubspace κ V E Finset.card N₁)
      (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ (m v - s) * S.card)
      (∑ i, quarkTerm b Λ plaq β t r i) e₀)
    (he : e ∈ quarkEnergies b ev o Λ plaq β t a₀ m r N₁) : e₀ + s * N₁ ≤ e := by
  obtain ⟨ψ, hψ, hψ1, φ, hφ, rfl⟩ := he
  have h1 := h ψ hψ hψ1 (φ - ((s * N₁ : ℝ) : ℂ) • ψ) fun x ↦ by
    have h2 := apply_sub_smul (A := 0) (s := s) hψ.2 hφ x
    simpa using h2
  rw [sub_add_eq_add_sub, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ1,
    Complex.sub_re] at h1
  simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one, Complex.ofReal_re] at h1
  linarith

include hΨ

/-- **The energies of all states** are at least `E₀`, and those of the states with another number of
fermions than the low states are above the gap. -/
theorem le_of_mem_quarkEnergies_of_groundSpace (hΔ : 0 ≤ Δ) (hT : IsColourBasis T)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (hev0 : ∀ k, 0 ≤ ev k)
    (hfin : ∀ c, {k | ev k ≤ c}.Finite) {e : ℝ}
    (he : e ∈ quarkEnergies b ev o Λ plaq β t a₀ m r N₁) :
    E₀ + s * N₁ ≤ e ∧ ((∀ i, Ψ i ∈ numberSubspace κ V E Finset.card Q) → N₁ ≠ Q →
      E₀ + Δ + s * N₁ ≤ e) := by
  classical
  obtain ⟨ψ, hψ, hψ1, φ, hφ, rfl⟩ := he
  have hbox : ∀ j, ∀ ψ ∈ physicalSubspace b (basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
      cut (MatterLattice.energyBox E V (Finset n) ev j) ψ ∈
        physicalSubspace b (basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ := fun j ψ hψ ↦
    MatterLattice.cut_energyBox_mem_physicalSubspace hl hr
      (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary hT hev j hψ
  have hB := MatterLattice.finite_energyBox (E := E) (V := V) (m := Finset n) hfin
  have h0 := apply_sub_smul (A := ∑ i, quarkTerm b Λ plaq β t r i) (s := s) hψ.2 hφ
  have hre : (⟪ψ, φ + (∑ i, quarkTerm b Λ plaq β t r i) ψ - ((s * N₁ : ℝ) : ℂ) • ψ⟫_ℂ).re =
      (⟪ψ, φ + (∑ i, quarkTerm b Λ plaq β t r i) ψ⟫_ℂ).re - s * N₁ := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ1, Complex.sub_re]
    simp
  constructor
  · have := FiniteDimensional.span_of_finite ℂ (Set.finite_range Ψ)
    have h1 := hΨ.le_inner_of_forall_eq hB MatterLattice.monotone_energyBox
      (MatterLattice.exists_mem_energyBox hev0) hbox (isSelfAdjoint_sum_quarkTerm hU hUl r) h0 hψ.1
    have h3 : 0 ≤ Δ * (‖ψ‖ ^ 2 - ‖(Submodule.span ℂ (Set.range Ψ)).starProjection ψ‖ ^ 2) :=
      mul_nonneg hΔ (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _)
        (Submodule.norm_starProjection_apply_le _ _) 2))
    rw [hre] at h1
    rw [hψ1, one_pow, mul_one] at h1
    rw [hψ1, one_pow] at h3
    linarith
  · intro hQ hN
    have h1 := hΨ.gap_of_forall_eq hB MatterLattice.monotone_energyBox
      (MatterLattice.exists_mem_energyBox hev0) hbox h0 hψ.1 fun i ↦ by
        rw [lp.inner_eq_tsum]
        refine (tsum_congr fun x ↦ ?_).trans tsum_zero
        by_cases hx : MatterSites.totalNumber Finset.card x = Q
        · rw [hψ.2 x fun h ↦ hN (h.symm.trans hx), inner_zero_right]
        · rw [hQ i x hx, inner_zero_left]
    rw [hre, hψ1, one_pow, mul_one] at h1
    linarith

include hQ in
/-- **The energies of the low states** are mean energies of states with `Q` fermions. -/
theorem mem_quarkEnergies_of_groundSpace (i : Fin N) :
    E' i + s * Q ∈ quarkEnergies b ev o Λ plaq β t a₀ m r Q := by
  classical
  refine ⟨Ψ i, ⟨hΨ.mem i, hQ i⟩, hΨ.orthonormal.1 i, ((E' i + s * Q : ℝ) : ℂ) • Ψ i -
      (∑ i, quarkTerm b Λ plaq β t r i) (Ψ i), fun x ↦ ?_, ?_⟩
  · have h1 := hΨ.eigen i x
    rw [latticeEnergy_sub] at h1
    change ((E' i + s * Q : ℝ) : ℂ) * Ψ i x - (∑ i, quarkTerm b Λ plaq β t r i) (Ψ i) x = _
    by_cases hx : MatterSites.totalNumber Finset.card x = Q
    · rw [hx] at h1
      push_cast at h1 ⊢
      linear_combination -h1
    · rw [hQ i x hx] at h1 ⊢
      rw [mul_zero, mul_zero, zero_add] at h1
      rw [h1]; ring
  · rw [sub_add_cancel, inner_smul_right, inner_self_eq_norm_sq_to_K, hΨ.orthonormal.1 i]
    simp

end Numbers

end YangMills

end LGT

end
