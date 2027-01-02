/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PhysicalHamiltonian
import LGTLean.Net.InvariantSector
import LGTLean.Net.SelfAdjointPerturbation

/-!
# The electric energy with any bounded symmetric interaction

For a compact gauge group with a continuous unitary matrix representation `D`, a finite lattice and
arbitrary matter with finitely many states at every vertex, let

  `H = Σ_e a_e E_e² + B`

with a symmetric operator `B` that is bounded in the norm of `L²(G^E; ℂ^m)` and any real numbers
`a_e`, also zero or negative ones. The links carry all polynomials in the entries of `D` and their
conjugates; there is no truncation. Then the closure of `H` is self-adjoint

* on every space `L` of algebraic states that the electric term and `B` preserve, in the closure of
  `L` (`LGT.YangMills.isSelfAdjoint_closedOperator_electric_add`);
* for a faithful `D`, on all algebraic states, in `L²(G^E; ℂ^m)`
  (`LGT.YangMills.isSelfAdjoint_closure_electric_add`);
* for a faithful `D`, and `B` preserving the gauge-invariant algebraic states, on these, in the
  physical Hilbert space (`LGT.YangMills.isSelfAdjoint_physicalOperatorL2_electric_add`).

For `a_e > 0` and the magnetic term as `B` the resolvent is compact, by
`LGTLean/Models/YangMills/PhysicalHamiltonian.lean`. If some `a_e` is negative, `H` is in general
not bounded from below, and if some `a_e` is zero, its resolvent is in general not compact.

**The evolution.** Let `D` be faithful and let an operator `H` on the algebraic states have a
self-adjoint closure. Its evolution `W` is unique
(`LGT.YangMills.existsUnique_unitaryFlow_stateL2`). If `H` commutes with the gauge transformations,
so does `W` (`LGT.YangMills.gaugeStateL2_apply_comm`), and `W` preserves the physical Hilbert space
(`LGT.YangMills.preserves_physicalStateL2`); if `H` is also essentially self-adjoint on the
gauge-invariant algebraic states, its closure there generates the restriction of `W`
(`LGT.YangMills.generator_restrict_physicalStateL2`). These properties are collected in
`LGT.YangMills.IsPhysicalEvolution` and `LGT.YangMills.exists_isPhysicalEvolution`.

The statements are not taken from a source.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Λ : Lattice V E} {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {κM : V → Type*} [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) (μ : Measure G)
  [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  (matter : ∀ v, Matter D (Module.End ℂ (MM v)))

/-- **The gauge-invariant algebraic states are dense in the physical Hilbert space**, for a faithful
representation. -/
theorem denseRange_toPhysicalL2 (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hinj : Function.Injective D) :
    DenseRange (toPhysicalL2 Λ bM μ hD matter) :=
  physicalL2_of_stateSpace hU hinj (P := fun _ J ↦ DenseRange J) (denseRange_toStateSpace bM μ hD _)

/-! ### Essential self-adjointness -/

section SelfAdjoint

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}
  (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hT : IsColourBasis T) (a : E → ℝ)
  {B : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}

include hD hU hT

/-- The electric term plus a bounded symmetric operator on a space `L` of algebraic states, in any
Hilbert space in which `L` is isometrically and densely embedded. -/
theorem isSelfAdjoint_closure_electric_add_restrict {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))} {J : L →ₗ[ℂ] 𝓗}
    (hJ : DenseRange J) (hin : ∀ x y : L, ⟪J x, J y⟫_ℂ = latticeInner bM μ x.val y.val)
    (hEL : ∀ ψ ∈ L, (system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) ψ ∈ L)
    (hBL : ∀ ψ ∈ L, B ψ ∈ L)
    (hB : ∀ x ∈ L, ∀ y ∈ L, latticeInner bM μ (B x) y = latticeInner bM μ x (B y)) {C : ℝ}
    (hC : ∀ x : L, ‖J ⟨B x, hBL x x.property⟩‖ ≤ C * ‖J x‖) :
    IsSelfAdjoint (operatorOn (M := L) J
      (((system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) + B).restrict
        fun x hx ↦ L.add_mem (hEL x hx) (hBL x hx))).closure := by
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  obtain ⟨κ, b, ev, hb, hev⟩ := exists_haar_eigenbasis μ hD hU hTh
  rw [casimir_eq_casimir hT hT'] at hev
  exact isSelfAdjoint_closure_restrict_add (b := productBasis bM fun _ : E ↦ b) hJ
    (fun x y ↦ by rw [hin, latticeInner_eq_basisInner bM μ hD hU hb])
    (electric_link_productBasis bM Λ matter hev a) hEL hBL
    (fun x y ↦ by rw [hin, hin]; exact hB x x.property y y.property) hC

/-- **The electric term plus a bounded symmetric operator `B` is essentially self-adjoint** on every
space `L` of algebraic states that both preserve, for all real `a_e`. The representation need not be
faithful. -/
theorem isSelfAdjoint_closedOperator_electric_add
    {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hEL : ∀ ψ ∈ L, (system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) ψ ∈ L)
    (hBL : ∀ ψ ∈ L, B ψ ∈ L)
    (hB : ∀ x ∈ L, ∀ y ∈ L, latticeInner bM μ (B x) y = latticeInner bM μ x (B y)) {C : ℝ}
    (hC : ∀ x ∈ L, ‖stateL2 bM μ hD (B x)‖ ≤ C * ‖stateL2 bM μ hD x‖) :
    IsSelfAdjoint (closedOperator bM μ hD
      ((system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) + B)
        fun x hx ↦ L.add_mem (hEL x hx) (hBL x hx)) :=
  isSelfAdjoint_closure_electric_add_restrict bM μ (hD := hD) matter hU hT a
    (denseRange_toStateSpace bM μ hD L) (inner_toStateSpace bM μ hD L) hEL hBL hB
    fun x ↦ hC x x.property

variable (hinj : Function.Injective D)
include hinj

/-- **The electric term plus any bounded symmetric operator `B` is essentially self-adjoint on the
algebraic states** in `L²(G^E; ℂ^m)`, for a faithful representation and all real `a_e`. -/
theorem isSelfAdjoint_closure_electric_add
    (hB : ∀ x y, latticeInner bM μ (B x) y = latticeInner bM μ x (B y)) {C : ℝ}
    (hC : ∀ x, ‖stateL2 bM μ hD (B x)‖ ≤ C * ‖stateL2 bM μ hD x‖) :
    IsSelfAdjoint (operatorOn (stateL2 (E := E) bM μ hD)
      ((system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) + B)).closure := by
  have h := isSelfAdjoint_closure_electric_add_restrict bM μ (hD := hD) (Λ := Λ) matter hU hT a
    (B := B) (L := ⊤) (J := (stateL2 bM μ hD).domRestrict ⊤) (fun ψ ↦ ?_)
    (fun x y ↦ inner_stateL2 bM μ hD _ _) (fun _ _ ↦ Submodule.mem_top)
    (fun _ _ ↦ Submodule.mem_top) (fun x _ y _ ↦ hB x y) fun x ↦ hC x
  · rwa [operatorOn_domRestrict_top] at h
  · refine closure_mono ?_ (denseRange_stateL2 bM μ hD hU hinj ψ)
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x, Submodule.mem_top⟩, rfl⟩

/-- **The electric term plus any bounded symmetric operator `B` is essentially self-adjoint on the
gauge-invariant algebraic states** in the physical Hilbert space, for a faithful representation and
all real `a_e`, if `B` preserves the gauge-invariant states. Symmetry and boundedness of `B` are
only needed there. -/
theorem isSelfAdjoint_physicalOperatorL2_electric_add
    (hBL : ∀ ψ ∈ (system Λ matter).physical, B ψ ∈ (system Λ matter).physical)
    (hB : ∀ x ∈ (system Λ matter).physical, ∀ y ∈ (system Λ matter).physical,
      latticeInner bM μ (B x) y = latticeInner bM μ x (B y)) {C : ℝ}
    (hC : ∀ x ∈ (system Λ matter).physical,
      ‖stateL2 bM μ hD (B x)‖ ≤ C * ‖stateL2 bM μ hD x‖) :
    IsSelfAdjoint (physicalOperatorL2 bM μ hD matter
      ((system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) + B)
        fun x hx ↦ Submodule.add_mem _ (electric_mem_physical matter hT a hx) (hBL x hx)) :=
  isSelfAdjoint_closure_electric_add_restrict bM μ (hD := hD) matter hU hT a
    (J := toPhysicalL2 Λ bM μ hD matter)
    (denseRange_toPhysicalL2 bM μ matter hU hinj)
    (fun _ _ ↦ inner_stateL2 bM μ hD _ _) (fun _ hx ↦ electric_mem_physical matter hT a hx) hBL hB
    fun x ↦ hC x x.property

end SelfAdjoint

/-! ### The evolution -/

section Evolution

variable {H : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
  (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hinj : Function.Injective D)
  (h : IsSelfAdjoint (operatorOn (stateL2 (E := E) bM μ hD) H).closure)
include hU hinj h

omit [DecidableEq E] in
/-- **The evolution of a Hamiltonian with a self-adjoint closure**: exactly one strongly continuous
unitary group satisfies `d/dt W t x = -i H x` at `t = 0` for all algebraic states `x`. -/
theorem existsUnique_unitaryFlow_stateL2 :
    ∃! W : UnitaryFlow (L2State E κM μ), ∀ x,
      (stateL2 bM μ hD x, -Complex.I • stateL2 bM μ hD (H x)) ∈ W.generatorGraph :=
  existsUnique_unitaryFlow_operatorOn (denseRange_stateL2 bM μ hD hU hinj) h
    (inner_symm_operatorOn_of_isSelfAdjoint (stateL2_injective bM μ hU) h)

variable {W : UnitaryFlow (L2State E κM μ)}
  (hW : ∀ x, (stateL2 bM μ hD x, -Complex.I • stateL2 bM μ hD (H x)) ∈ W.generatorGraph)
  (hg : ∀ g, Commute ((system Λ matter).gauge g : Module.End ℂ _) H)
include hW hg

/-- **The evolution commutes with the gauge transformations** if its Hamiltonian does. The matter
need not be unitary. -/
theorem gaugeStateL2_apply_comm (g : V → G) (t : ℝ) (ψ : L2State E κM μ) :
    gaugeStateL2 bM μ Λ matter g (W t ψ) = W t (gaugeStateL2 bM μ Λ matter g ψ) :=
  apply_comm_of_operatorOn (denseRange_stateL2 bM μ hD hU hinj) h hW
    (gaugeStateL2_stateL2 bM μ matter g) (hg g) t ψ

/-- **The evolution of a gauge-invariant Hamiltonian preserves the physical Hilbert space.** -/
theorem preserves_physicalStateL2 : W.Preserves (physicalStateL2 bM μ Λ matter) := fun t ψ hψ ↦ by
  rw [mem_physicalStateL2_iff] at hψ ⊢
  intro g
  rw [gaugeStateL2_apply_comm bM μ matter hU hinj h hW hg, hψ]

/-- **The evolution of the physical states**: if the Hamiltonian is also essentially self-adjoint on
the gauge-invariant algebraic states, its closure there is the generator of the restriction of the
evolution to the physical Hilbert space. -/
theorem generator_restrict_physicalStateL2
    {hH : ∀ x ∈ (system Λ matter).physical, H x ∈ (system Λ matter).physical}
    (h' : IsSelfAdjoint (physicalOperatorL2 bM μ hD matter H hH)) :
    (UnitaryFlow.restrict (preserves_physicalStateL2 bM μ matter hU hinj h hW hg)).generator =
      physicalOperatorL2 bM μ hD matter H hH := by
  have hP := preserves_physicalStateL2 bM μ matter hU hinj h hW hg
  have h1 : ∀ x : (system Λ matter).physical, (toPhysicalL2 Λ bM μ hD matter x,
      -Complex.I • toPhysicalL2 Λ bM μ hD matter (H.restrict hH x)) ∈
        (UnitaryFlow.restrict hP).generatorGraph := fun x ↦
    (UnitaryFlow.mem_graph_generator _).1 ((UnitaryFlow.mem_generator_graph_restrict hP).2
      (W.mem_graph_generator.2 (hW x)))
  exact generator_eq_closure_operatorOn (M := (system Λ matter).physical)
    (denseRange_toPhysicalL2 bM μ matter hU hinj) h' h1

omit hW hg h

/-- **The evolution of a gauge-invariant Hamiltonian** `H`: a unitary group `W` on `L²(G^E; ℂ^m)`
that solves the Schrödinger equation of `H` on the algebraic states, whose generator is the closure
of `H` and which commutes with the gauge transformations; it preserves the physical Hilbert space,
where its generator is the closure of `H` on the gauge-invariant algebraic states. -/
structure IsPhysicalEvolution
    (hH : ∀ x ∈ (system Λ matter).physical, H x ∈ (system Λ matter).physical)
    (W : UnitaryFlow (L2State E κM μ)) : Prop where
  /-- `d/dt W t x = -i H x` at `t = 0` for all algebraic states `x`. -/
  solves : ∀ x, (stateL2 bM μ hD x, -Complex.I • stateL2 bM μ hD (H x)) ∈ W.generatorGraph
  /-- The generator is the closure of `H`. -/
  generator_eq : W.generator = (operatorOn (stateL2 (E := E) bM μ hD) H).closure
  /-- The evolution commutes with the gauge transformations. -/
  gauge_comm : ∀ g t ψ, gaugeStateL2 bM μ Λ matter g (W t ψ) = W t (gaugeStateL2 bM μ Λ matter g ψ)
  /-- The evolution preserves the physical Hilbert space. -/
  preserves : W.Preserves (physicalStateL2 bM μ Λ matter)
  /-- The generator on the physical Hilbert space is the closure of `H` on the gauge-invariant
  algebraic states. -/
  generator_restrict : (UnitaryFlow.restrict preserves).generator =
    physicalOperatorL2 bM μ hD matter H hH

/-- **Existence and uniqueness of the evolution** of a gauge-invariant Hamiltonian that is
essentially self-adjoint on all algebraic states and on the gauge-invariant ones. The Schrödinger
equation on the algebraic states determines it. -/
theorem exists_isPhysicalEvolution
    {hH : ∀ x ∈ (system Λ matter).physical, H x ∈ (system Λ matter).physical}
    (h : IsSelfAdjoint (operatorOn (stateL2 (E := E) bM μ hD) H).closure)
    (h' : IsSelfAdjoint (physicalOperatorL2 bM μ hD matter H hH))
    (hg : ∀ g, Commute ((system Λ matter).gauge g : Module.End ℂ _) H) :
    ∃ W, IsPhysicalEvolution bM μ (hD := hD) matter hH W ∧
      ∀ W' : UnitaryFlow (L2State E κM μ), (∀ x, (stateL2 bM μ hD x,
        -Complex.I • stateL2 bM μ hD (H x)) ∈ W'.generatorGraph) → W' = W := by
  obtain ⟨W, hW, hu⟩ := existsUnique_unitaryFlow_stateL2 bM μ hU hinj h
  exact ⟨W, ⟨hW, generator_eq_closure_operatorOn (denseRange_stateL2 bM μ hD hU hinj) h hW,
    gaugeStateL2_apply_comm bM μ matter hU hinj h hW hg,
    preserves_physicalStateL2 bM μ matter hU hinj h hW hg,
    generator_restrict_physicalStateL2 bM μ matter hU hinj h hW hg h'⟩, hu⟩

end Evolution

/-! ### The Yang–Mills Hamiltonian -/

section YangMills

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}
  (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hT : IsColourBasis T) (a : E → ℝ) {P : Type*} [Fintype P]
  (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x)

include hD hU in
/-- The magnetic term is symmetric. -/
theorem latticeInner_magnetic_comm (x y : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    latticeInner bM μ (magnetic Λ matter β plaq x) y =
      latticeInner bM μ x (magnetic Λ matter β plaq y) := by
  obtain ⟨κ, b, -, hb, -⟩ := exists_haar_eigenbasis μ hD hU
    (T := (Empty.elim : Empty → lieAlgebra D)) fun a ↦ a.elim
  have h : IsAdjoint (productBasis bM fun _ : E ↦ b) (magnetic Λ matter β plaq)
      (magnetic Λ matter β plaq) := .sum _ fun p _ ↦
    ((isAdjoint_wilsonLoop bM μ hD hU Λ matter hb (plaq p).2).smul (β p)).add_self
  rw [latticeInner_eq_basisInner bM μ hD hU hb, latticeInner_eq_basisInner bM μ hD hU hb]
  exact h x y

include hU hT

/-- **The Yang–Mills Hamiltonian is essentially self-adjoint for all real `a_e`**, on every space
`L` of algebraic states that its electric and its magnetic term preserve. For `a_e > 0` this is
`LGT.YangMills.isSelfAdjoint_couplingHamiltonian`. -/
theorem isSelfAdjoint_closedOperator_couplingHamiltonian
    {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hEL : ∀ ψ ∈ L, (system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) ψ ∈ L)
    (hML : ∀ ψ ∈ L, magnetic Λ matter β plaq ψ ∈ L) :
    IsSelfAdjoint (closedOperator bM μ hD (couplingHamiltonian Λ matter T a β plaq)
      (couplingHamiltonian_mem hEL hML)) :=
  isSelfAdjoint_closedOperator_electric_add bM μ matter hU hT a hEL hML
    (fun x _ y _ ↦ latticeInner_magnetic_comm bM μ (hD := hD) matter hU β plaq x y)
    fun x _ ↦ norm_stateL2_magnetic_le bM μ hD matter hU β plaq x

variable (hinj : Function.Injective D)
include hinj

/-- The Yang–Mills Hamiltonian is essentially self-adjoint on the algebraic states in
`L²(G^E; ℂ^m)`, for a faithful representation and all real `a_e`. For `a_e > 0` this is
`LGT.YangMills.isSelfAdjoint_closure_stateL2`. -/
theorem isSelfAdjoint_closure_couplingHamiltonian :
    IsSelfAdjoint (operatorOn (stateL2 (E := E) bM μ hD)
      (couplingHamiltonian Λ matter T a β plaq)).closure :=
  isSelfAdjoint_closure_electric_add bM μ matter hU hT a hinj
    (latticeInner_magnetic_comm bM μ (hD := hD) matter hU β plaq)
    (norm_stateL2_magnetic_le bM μ hD matter hU β plaq)

/-- The Yang–Mills Hamiltonian is essentially self-adjoint on the gauge-invariant algebraic states
in the physical Hilbert space, for a faithful representation and all real `a_e`. For `a_e > 0` this
is `LGT.YangMills.isSelfAdjoint_physicalOperatorL2`. -/
theorem isSelfAdjoint_physicalOperatorL2_couplingHamiltonian :
    IsSelfAdjoint (physicalOperatorL2 bM μ hD matter (couplingHamiltonian Λ matter T a β plaq)
      (couplingHamiltonian_mem_physical matter hT a β plaq)) :=
  isSelfAdjoint_physicalOperatorL2_electric_add bM μ matter hU hT a hinj
    (fun _ hx ↦ magnetic_mem_physical matter β plaq hx)
    (fun x _ y _ ↦ latticeInner_magnetic_comm bM μ (hD := hD) matter hU β plaq x y)
    fun x _ ↦ norm_stateL2_magnetic_le bM μ hD matter hU β plaq x

end YangMills

end YangMills

end LGT

end
