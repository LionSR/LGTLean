/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.BoundedInteraction
import LGTLean.Models.YangMills.StaggeredMassGap
import LGTLean.Realization.U1Irreps

/-!
# The evolution of a compact gauge theory with fermions

For a compact gauge group with a continuous unitary matrix representation `D`, fermions at the
vertices with a Jordan–Wigner ordering, and any finite lattice, let

  `H = Σ_e a_e E_e² + Σ_v B_v + Σ_p β_p Tr U_p + Σ_h t_h ψ†_{x_h} W(p_h) ψ_{y_h}`

with symmetric on-site energies `B_v`, Hermitian couplings
(`LGT.GaugeSystem.KogutSusskind.IsHermitian`) and any real numbers `a_e`, also zero or negative
ones. The links are not truncated. The masses, loops and hopping terms together are a bounded
symmetric operator (`LGT.YangMills.exists_fermionicHamiltonian_eq_electric_add`). Hence, by
`LGTLean/Models/YangMills/BoundedInteraction.lean`:

* `H` is essentially self-adjoint on every space of algebraic states that it and its electric term
  preserve (`LGT.YangMills.isSelfAdjoint_closedOperator_fermionicHamiltonian`), and for a faithful
  `D` on the algebraic states in `L²(G^E; ℂ^m)`
  (`LGT.YangMills.isSelfAdjoint_closure_fermionicHamiltonian`) and on the gauge-invariant ones in
  the physical Hilbert space
  (`LGT.YangMills.isSelfAdjoint_physicalOperatorL2_fermionicHamiltonian`);
* for a faithful `D` the Schrödinger equation on the algebraic states has exactly one evolution
  `e^{-itH}`, which commutes with the gauge transformations and preserves the physical Hilbert space
  (`LGT.YangMills.exists_isPhysicalEvolution_fermionicHamiltonian`).

For `a_e > 0` the resolvent is compact, by `LGTLean/Models/YangMills/FermionSpectrum.lean`; this is
in general false if some `a_e` is zero.

**Examples.** Fermions with masses of any sign and hopping terms along the links, for example
staggered fermions, with the gauge group `SU(N)`
(`LGT.YangMills.exists_isPhysicalEvolution_massiveHamiltonian_specialUnitary`) and `U(1)`
(`LGT.YangMills.exists_isPhysicalEvolution_massiveHamiltonian_circle`), for all masses and all
couplings, also outside the strong-coupling region of
`LGTLean/Models/YangMills/StaggeredMassGap.lean`.

The lattice is finite and its spacing is fixed. The statements are not taken from a source.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct InnerProductSpace

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance high] LinearOrder.toDecidableEq

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem

section General

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type*} [∀ v, Fintype (κM v)]
  {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)} [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] (μ : Measure G) [IsFiniteMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {Λ : Lattice V E}
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))} {hD : Continuous D} {ι : Type*} [Fintype ι]
  [DecidableEq ι] {T : ι → lieAlgebra D} {P H : Type*} [Fintype P] [Fintype H]
  {K : (system Λ matter).KogutSusskind P H} {τ : ∀ v, Module.End ℂ (MM v)} {w : ∀ v, κM v → ℝ}
  {a : E → ℝ} (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hT : IsColourBasis T)
  (hE : ∀ e, K.electric e = (a e : ℂ) • casimir T)
  (hm : ∀ v, (matter v).IsFermionSite (bM v) (τ v) (K.mass v) (w v)) (hK : K.IsHermitian)

include hU hE hm hK

omit [DecidableEq ι] in
/-- **The Hamiltonian is the electric term plus a bounded symmetric operator**: the masses, the
loops and the hopping terms. -/
theorem exists_fermionicHamiltonian_eq_electric_add (hD : Continuous D) :
    ∃ (B : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) (C : ℝ),
      K.fermionicHamiltonian τ =
        (system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) + B ∧
      (∀ x y, latticeInner bM μ (B x) y = latticeInner bM μ x (B y)) ∧
      ∀ x, ‖stateL2 bM μ hD (B x)‖ ≤ C * ‖stateL2 bM μ hD x‖ := by
  obtain ⟨κ, b, -, hb, -⟩ := exists_haar_eigenbasis μ hD hU
    (T := (Empty.elim : Empty → lieAlgebra D)) fun a ↦ a.elim
  have hS := isUnitary_of_isFermionSite (Λ := Λ) μ hb hm
  -- the masses are diagonal, with finitely many eigenvalues
  have hw := fun p ↦ sum_linkEmb_add_sum_matterEmb_apply Λ (fun _ ↦ gaugeLink D) matter bM
    (fun _ : E ↦ b) (A := 0) (a := 0) (by simp) (fun v ↦ (hm v).energy_apply) p
  simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, zero_add] at hw
  obtain ⟨C, hC⟩ := (Set.finite_range fun m : ∀ v, κM v ↦ |∑ v, w v (m v)|).bddAbove
  have h1 : IsL2Bounded (productBasis bM fun _ : E ↦ b)
      (∑ v, (system Λ matter).matterEmb v (K.mass v)) (max C 0) :=
    isL2Bounded_of_basis (σ := id) hw Function.injective_id.injOn (le_max_right _ _) fun p ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (hC ⟨p.1, rfl⟩).trans (le_max_left _ _)
  have h2 := h1.add (IsL2Bounded.sum Finset.univ (A := fun i ↦ K.fermionicTerm τ (.inr (.inr i)))
    (C := Sum.elim (fun p ↦ ‖K.plaquetteCoupling p‖ * Fintype.card n)
      fun h ↦ ‖K.hopCoupling h‖ * Fintype.card n) fun i _ ↦ by
        rcases i with p | h
        · exact (hS.isL2Bounded_wilsonLoop _).smul _
        · exact (hS.isL2Bounded_fermionHopping _).smul _)
  have h3 := (isAdjoint_of_eigenbasis _ hw).add (hS.isAdjoint_sum_couplings hK)
  have hn : ∀ x, ‖stateL2 (E := E) bM μ hD x‖ = ‖toL2 (productBasis bM fun _ : E ↦ b) x‖ :=
    fun x ↦ norm_toStateSpace_eq μ (hU := hU) hb (⟨x, Submodule.mem_top⟩ : (⊤ : Submodule ℂ _))
  refine ⟨_, _, ?_, fun x y ↦ ?_, fun x ↦ ((hn _).trans_le (h2 x)).trans_eq
    (congrArg _ (hn x).symm)⟩
  · rw [KogutSusskind.fermionicHamiltonian, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [GaugeSystem.electric, ← hE]
    rfl
  · rw [latticeInner_eq_basisInner bM μ hD hU hb, latticeInner_eq_basisInner bM μ hD hU hb]
    exact h3 x y

include hT

/-- **The Kogut–Susskind Hamiltonian with fermions is essentially self-adjoint** on every space `L`
of algebraic states that it and its electric term preserve, for all real `a_e` and all Hermitian
couplings. The representation need not be faithful. -/
theorem isSelfAdjoint_closedOperator_fermionicHamiltonian
    {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hEL : ∀ ψ ∈ L, (system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) ψ ∈ L)
    (hL : ∀ ψ ∈ L, K.fermionicHamiltonian τ ψ ∈ L) :
    IsSelfAdjoint (closedOperator bM μ hD (K.fermionicHamiltonian τ) hL) := by
  obtain ⟨B, C, h, hB, hC⟩ := exists_fermionicHamiltonian_eq_electric_add μ hU hE hm hK hD
  revert hL
  rw [h]
  intro hL
  exact isSelfAdjoint_closedOperator_electric_add bM μ matter hU hT a hEL
    (fun x hx ↦ by simpa using L.sub_mem (hL x hx) (hEL x hx)) (fun x _ y _ ↦ hB x y)
    fun x _ ↦ hC x

variable (hinj : Function.Injective D)
include hinj

/-- **The Kogut–Susskind Hamiltonian with fermions is essentially self-adjoint on the algebraic
states** in `L²(G^E; ℂ^m)`, for a faithful representation, all real `a_e` and all Hermitian
couplings. -/
theorem isSelfAdjoint_closure_fermionicHamiltonian :
    IsSelfAdjoint (operatorOn (stateL2 (E := E) bM μ hD) (K.fermionicHamiltonian τ)).closure := by
  obtain ⟨B, C, h, hB, hC⟩ := exists_fermionicHamiltonian_eq_electric_add μ hU hE hm hK hD
  rw [h]
  exact isSelfAdjoint_closure_electric_add bM μ matter hU hT a hinj hB hC

variable (hτ : ∀ v, τ v ∈ (matter v).invariants)

/-- **The Kogut–Susskind Hamiltonian with fermions is essentially self-adjoint on the
gauge-invariant algebraic states** in the physical Hilbert space, for a faithful representation, all
real `a_e` and all Hermitian couplings. -/
theorem isSelfAdjoint_physicalOperatorL2_fermionicHamiltonian :
    IsSelfAdjoint (physicalOperatorL2 bM μ hD matter (K.fermionicHamiltonian τ)
      (fermionicHamiltonian_mem_physical K hτ)) := by
  obtain ⟨B, C, h, hB, hC⟩ := exists_fermionicHamiltonian_eq_electric_add μ hU hE hm hK hD
  have hL := fermionicHamiltonian_mem_physical K hτ
  change IsSelfAdjoint (physicalOperatorL2 bM μ hD matter (K.fermionicHamiltonian τ) hL)
  revert hL
  rw [h]
  intro hL
  exact isSelfAdjoint_physicalOperatorL2_electric_add bM μ matter hU hT a hinj
    (fun x hx ↦ by
      simpa using Submodule.sub_mem _ (hL x hx) (electric_mem_physical matter hT a hx))
    (fun x _ y _ ↦ hB x y) fun x _ ↦ hC x

/-- **The dynamics of a compact gauge theory with fermions**, for a faithful representation, all
real `a_e` and all Hermitian couplings: there is a strongly continuous unitary group on
`L²(G^E; ℂ^m)` that solves the Schrödinger equation of the Hamiltonian on the algebraic states; it
is the only one, its generator is the closure of the Hamiltonian, it commutes with the gauge
transformations, and it preserves the physical Hilbert space. -/
theorem exists_isPhysicalEvolution_fermionicHamiltonian :
    ∃ W, IsPhysicalEvolution bM μ (hD := hD) matter (fermionicHamiltonian_mem_physical K hτ) W ∧
      ∀ W' : UnitaryFlow (L2State E κM μ), (∀ x, (stateL2 bM μ hD x,
        -Complex.I • stateL2 bM μ hD (K.fermionicHamiltonian τ x)) ∈ W'.generatorGraph) →
          W' = W :=
  exists_isPhysicalEvolution bM μ matter hU hinj
    (isSelfAdjoint_closure_fermionicHamiltonian μ hU hT hE hm hK hinj)
    (isSelfAdjoint_physicalOperatorL2_fermionicHamiltonian μ hU hT hE hm hK hinj hτ)
    (K.commute_gauge_fermionicHamiltonian τ hτ)

end General

/-! ### Fermions with masses, for `SU(N)` and `U(1)` -/

section Massive

open FermionFock

variable {n : Type*} [Fintype n] [LinearOrder n] {V E : Type*} [LinearOrder V] [Fintype V]
  [DecidableEq E] [Fintype E] {Λ : Lattice V E} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : Type*} [Fintype P]

/-- **The dynamics of fermions with masses** `m_v` of any sign and hopping amplitudes `ε_e` along
the links, for example staggered fermions, in a faithful continuous unitary representation of a
compact group, with all real electric coefficients `a_e` and all complex `β_p`, `ε_e`. -/
theorem exists_isPhysicalEvolution_massiveHamiltonian {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {D : G →* Matrix n n ℂ} (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hinj : Function.Injective D) {T : ι → lieAlgebra D} (hT : IsColourBasis T) (a : E → ℝ)
    (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x) (m : V → ℝ) (ε : E → ℂ) :
    ∃ W, IsPhysicalEvolution (fun _ : V ↦ basis n) μ (hD := hD) (fun v ↦ massiveMatter D (m v))
        (massiveHamiltonian_mem_physical hT β plaq ε a m) W ∧
      ∀ W' : UnitaryFlow (L2State E (fun _ : V ↦ Finset n) μ),
        (∀ x, (stateL2 (fun _ : V ↦ basis n) μ hD x,
          -Complex.I • stateL2 (fun _ : V ↦ basis n) μ hD
            (massiveHamiltonian hT β plaq ε a m x)) ∈ W'.generatorGraph) → W' = W :=
  exists_isPhysicalEvolution_fermionicHamiltonian (K := massiveCouplings Λ hT a β plaq m ε) μ hU hT
    (fun _ ↦ rfl) (fun v ↦ isFermionSite_massiveMatter D (m v)) isHermitian_massiveCouplings hinj
    fun _ ↦ Matter.mem_twist_invariants _ _ (parity_mem_invariants D)

/-- **The dynamics of `SU(N)` lattice gauge theory with fermions** in the defining representation,
for all masses and all couplings. As the determinants are `1`, the gauge action on the fermions is
the usual one at every vertex (`LGT.FermionFock.massiveMatter_eq_matter`). -/
theorem exists_isPhysicalEvolution_massiveHamiltonian_specialUnitary
    (μ : Measure (specialUnitaryGroup n ℂ)) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (a : E → ℝ) (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x) (m : V → ℝ) (ε : E → ℂ) :
    ∃ W, IsPhysicalEvolution (fun _ : V ↦ basis n) μ (hD := continuous_specialUnitaryHom)
        (fun v ↦ massiveMatter (specialUnitaryHom n) (m v))
        (massiveHamiltonian_mem_physical hT β plaq ε a m) W ∧
      ∀ W' : UnitaryFlow (L2State E (fun _ : V ↦ Finset n) μ),
        (∀ x, (stateL2 (fun _ : V ↦ basis n) μ continuous_specialUnitaryHom x,
          -Complex.I • stateL2 (fun _ : V ↦ basis n) μ continuous_specialUnitaryHom
            (massiveHamiltonian hT β plaq ε a m x)) ∈ W'.generatorGraph) → W' = W :=
  exists_isPhysicalEvolution_massiveHamiltonian μ specialUnitaryHom_mem Subtype.val_injective hT a β
    plaq m ε

/-- **The dynamics of `U(1)` lattice gauge theory with fermions** of charge one, for all masses and
all couplings. The normalization `Tr T² = 1/2` of the generator makes `E_e²` half the square of the
electric flux. -/
theorem exists_isPhysicalEvolution_massiveHamiltonian_circle
    {T : ι → lieAlgebra (CircleIrreps.zpowHom 1)} (hT : IsColourBasis T)
    (a : E → ℝ) (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x) (m : V → ℝ) (ε : E → ℂ) :
    ∃ W, IsPhysicalEvolution (fun _ : V ↦ basis Unit) CircleIrreps.haarCircle
        (hD := CircleIrreps.continuous_chargeRep _)
        (fun v ↦ massiveMatter (CircleIrreps.zpowHom 1) (m v))
        (massiveHamiltonian_mem_physical hT β plaq ε a m) W ∧
      ∀ W' : UnitaryFlow (L2State E (fun _ : V ↦ Finset Unit) CircleIrreps.haarCircle),
        (∀ x, (stateL2 (fun _ : V ↦ basis Unit) CircleIrreps.haarCircle
            (CircleIrreps.continuous_chargeRep _) x,
          -Complex.I • stateL2 (fun _ : V ↦ basis Unit) CircleIrreps.haarCircle
            (CircleIrreps.continuous_chargeRep _)
            (massiveHamiltonian hT β plaq ε a m x)) ∈ W'.generatorGraph) → W' = W :=
  exists_isPhysicalEvolution_massiveHamiltonian CircleIrreps.haarCircle
    (CircleIrreps.chargeRep_mem_unitaryGroup _) CircleIrreps.injective_zpowHom_one hT a β plaq m ε

end Massive

end YangMills

end LGT

end
