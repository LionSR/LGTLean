/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PhysicalSpace
import LGTLean.Models.YangMills.StrongCouplingSpectrum
import LGTLean.Net.ResolventFlow

/-!
# The Yang–Mills Hamiltonian on the physical Hilbert space, and its evolution

Let `D` be a continuous unitary matrix representation of a compact group `G`, and

`H = Σ_e a_e E_e² + Σ_p (β_p Tr U_p + β̄_p Tr U_p†)`, `a_e > 0`,

on a finite lattice with arbitrary matter. In `LGTLean/Models/YangMills/HilbertSpace.lean` the
operator `H` is closed in the closure of the algebraic states. If `D` is injective, that closure is
the full space, by `LGTLean/Models/YangMills/PhysicalSpace.lean`. Hence, for a faithful `D`:

* `H`, defined on the algebraic states, is essentially self-adjoint in `L²(G^E; ℂ^m)`
  (`LGT.YangMills.isSelfAdjoint_closure_stateL2`);
* `H`, defined on the gauge-invariant algebraic states, is essentially self-adjoint in the physical
  Hilbert space `{ψ ∈ L²(G^E; ℂ^m) | Θ_h ψ = ψ for all h}`
  (`LGT.YangMills.isSelfAdjoint_physicalOperatorL2`), and has there an orthonormal basis of
  eigenvectors whose eigenvalues are the min–max values on algebraic states
  (`LGT.YangMills.exists_hilbertBasis_physicalOperatorL2`);
* the mass gap and the bounds on the static potential at strong coupling hold in the physical
  Hilbert space, with unchanged constants (`LGT.YangMills.strongCoupling_physicalL2_hypercubicTorus`
  and `LGT.YangMills.strongCoupling_physicalL2_hypercubicOpen` for a compact group with a link gap,
  and their cases for `SU(N)` and `U(N)`).

**The evolution.** For every `D`, faithful or not, and every space `L` of algebraic states preserved
by the electric and by the magnetic term, there is exactly one strongly continuous unitary group on
the closure of `L` that solves the Schrödinger equation of `H` on `L`
(`LGT.YangMills.existsUnique_unitaryFlow_stateSpace`); for faithful `D`, on the physical Hilbert
space (`LGT.YangMills.existsUnique_unitaryFlow_physicalL2`). Its generator is `-i` times the
self-adjoint Hamiltonian (`LGT.YangMills.mem_generatorGraph_physicalL2_iff`).

**Scope restriction (finite lattice):** the source works on the infinite lattice, at order zero in
the magnetic term. See `docs/paper-gaps/zcr16_sun_strong_coupling_gap.tex`.

Source of the Hamiltonian: arXiv:1503.02312v2, `eq:KS_Ham` (line 699); of the strong-coupling
picture: lines 1095–1157. The bounds with the magnetic term are ours.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

section Transport

variable {M 𝓗 : Type*} [AddCommGroup M] [Module ℂ M] [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℂ 𝓗] {S : M →ₗ[ℂ] 𝓗} {L : Submodule ℂ M} {K K' : Submodule ℂ 𝓗}

/-- Two equal subspaces of a Hilbert space, with the embeddings of a space `L` in them, satisfy the
same statements. -/
theorem codRestrict_of_eq (hK : K = K') (h₁ : ∀ x : L, S.domRestrict L x ∈ K)
    (h₂ : ∀ x : L, S.domRestrict L x ∈ K') {P : ∀ K : Submodule ℂ 𝓗, (L →ₗ[ℂ] K) → Prop}
    (h : P K ((S.domRestrict L).codRestrict K h₁)) :
    P K' ((S.domRestrict L).codRestrict K' h₂) := by
  subst hK
  exact h

variable [CompleteSpace K] [CompleteSpace K'] {T : Module.End ℂ M} {hL : ∀ x ∈ L, T x ∈ L}

private theorem isGappedOperator_codRestrict (hK : K = K') (h₁ : ∀ x : L, S.domRestrict L x ∈ K)
    (h₂ : ∀ x : L, S.domRestrict L x ∈ K') {E₀ Δ : ℝ}
    (h : IsGappedOperator (operatorOn (M := L) ((S.domRestrict L).codRestrict K h₁)
      (T.restrict hL)).closure E₀ Δ) :
    IsGappedOperator (operatorOn (M := L) ((S.domRestrict L).codRestrict K' h₂)
      (T.restrict hL)).closure E₀ Δ := by
  subst hK
  exact h

private theorem isGroundEnergy_codRestrict (hK : K = K') (h₁ : ∀ x : L, S.domRestrict L x ∈ K)
    (h₂ : ∀ x : L, S.domRestrict L x ∈ K') {E₀ : ℝ}
    (h : IsGroundEnergy (operatorOn (M := L) ((S.domRestrict L).codRestrict K h₁)
      (T.restrict hL)).closure E₀) :
    IsGroundEnergy (operatorOn (M := L) ((S.domRestrict L).codRestrict K' h₂)
      (T.restrict hL)).closure E₀ := by
  subst hK
  exact h

end Transport

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ}

section Lattice

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type*}
  [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) (μ : Measure G)
  [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (hD : Continuous D)
  (matter : ∀ v, Matter D (Module.End ℂ (MM v)))

/-! ### Operators on the physical Hilbert space -/

variable (Λ) in
/-- The gauge-invariant algebraic states as vectors of the physical Hilbert space. -/
def toPhysicalL2 : (system Λ matter).physical →ₗ[ℂ] physicalStateL2 bM μ Λ matter :=
  ((stateL2 bM μ hD).domRestrict _).codRestrict _ fun x ↦
    stateL2_mem_physicalStateL2 bM μ (hD := hD) matter x.property

@[simp]
theorem coe_toPhysicalL2 (x : (system Λ matter).physical) :
    (toPhysicalL2 Λ bM μ hD matter x : L2State E κM μ) = stateL2 bM μ hD x := rfl

/-- **The closed operator on the physical Hilbert space** of an algebraic operator that preserves
the gauge-invariant states: its closure, defined on the gauge-invariant algebraic states. -/
def physicalOperatorL2 (H : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)))
    (hH : ∀ x ∈ (system Λ matter).physical, H x ∈ (system Λ matter).physical) :
    physicalStateL2 bM μ Λ matter →ₗ.[ℂ] physicalStateL2 bM μ Λ matter :=
  (operatorOn (M := (system Λ matter).physical) (toPhysicalL2 Λ bM μ hD matter)
    (H.restrict hH)).closure

variable {hD} (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hinj : Function.Injective D)

variable {bM μ matter} in
include hU hinj in
/-- **For a faithful representation the closure of the gauge-invariant algebraic states and the
physical Hilbert space are the same**, with their embeddings of the algebraic states: every
statement about the first holds for the second. -/
theorem physicalL2_of_stateSpace
    {P : ∀ K : Submodule ℂ (L2State E κM μ), ((system Λ matter).physical →ₗ[ℂ] K) → Prop}
    (h : P _ (toStateSpace bM μ hD (system Λ matter).physical)) :
    P _ (toPhysicalL2 Λ bM μ hD matter) :=
  codRestrict_of_eq (S := stateL2 bM μ hD) (L := (system Λ matter).physical)
    (topologicalClosure_map_physical_eq_physicalStateL2 bM μ matter hU hinj) _ _ (P := P) h

variable {bM μ matter} {H : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
  {hH : ∀ x ∈ (system Λ matter).physical, H x ∈ (system Λ matter).physical}

include hU hinj in
theorem isGappedOperator_physicalOperatorL2 {E₀ Δ : ℝ}
    (h : IsGappedOperator (closedOperator bM μ hD H hH) E₀ Δ) :
    IsGappedOperator (physicalOperatorL2 bM μ hD matter H hH) E₀ Δ :=
  isGappedOperator_codRestrict (S := stateL2 bM μ hD) (L := (system Λ matter).physical)
    (topologicalClosure_map_physical_eq_physicalStateL2 bM μ matter hU hinj) _ _ h

include hU hinj in
theorem isGroundEnergy_physicalOperatorL2 {E₀ : ℝ}
    (h : IsGroundEnergy (closedOperator bM μ hD H hH) E₀) :
    IsGroundEnergy (physicalOperatorL2 bM μ hD matter H hH) E₀ :=
  isGroundEnergy_codRestrict (S := stateL2 bM μ hD) (L := (system Λ matter).physical)
    (topologicalClosure_map_physical_eq_physicalStateL2 bM μ matter hU hinj) _ _ h

/-! ### The Hamiltonian -/

variable (bM μ matter) {P : Type*} [Fintype P] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D} (hT : IsColourBasis T) {a : E → ℝ} (ha : ∀ e, 0 < a e) (β : P → ℂ)
  (plaq : P → Σ x : V, Λ.Path x x)

include hU hinj hT ha

/-- **The Hamiltonian has a compact resolvent on the physical Hilbert space**, for a faithful
representation. -/
theorem exists_isCompactResolvent_physicalL2 :
    ∃ s R, IsCompactResolvent (M := (system Λ matter).physical)
      (toPhysicalL2 Λ bM μ hD matter)
      ((couplingHamiltonian Λ matter T a β plaq).restrict
        (couplingHamiltonian_mem_physical matter hT a β plaq)) s R :=
  physicalL2_of_stateSpace hU hinj
    (P := fun K J ↦ ∃ s, ∃ R : K →L[ℂ] K, IsCompactResolvent (M := (system Λ matter).physical) J
      ((couplingHamiltonian Λ matter T a β plaq).restrict
        (couplingHamiltonian_mem_physical matter hT a β plaq)) s R)
    (exists_isCompactResolvent_couplingHamiltonian bM μ (hD := hD) matter hU hT ha β plaq
      (fun ψ hψ ↦ electric_mem_physical (Λ := Λ) matter hT a (ψ := ψ) hψ)
      (fun ψ hψ ↦ magnetic_mem_physical (Λ := Λ) matter β plaq (ψ := ψ) hψ))

/-- **The Yang–Mills Hamiltonian is essentially self-adjoint on the gauge-invariant algebraic
states** in the physical Hilbert space, for a faithful continuous unitary matrix representation of a
compact group, arbitrary matter and couplings with `a_e > 0`. -/
theorem isSelfAdjoint_physicalOperatorL2 :
    IsSelfAdjoint (physicalOperatorL2 bM μ hD matter (couplingHamiltonian Λ matter T a β plaq)
      (couplingHamiltonian_mem_physical matter hT a β plaq)) := by
  obtain ⟨s, R, h⟩ := exists_isCompactResolvent_physicalL2 bM μ (hD := hD) matter hU hinj hT ha β
    plaq
  exact h.isSelfAdjoint_closure

/-- **The spectral theorem on the physical Hilbert space**: there is an orthonormal basis of
eigenvectors, the `k`-th with the `k`-th min–max value on the gauge-invariant algebraic states as
its eigenvalue, and finitely many of them lie below every level. -/
theorem exists_hilbertBasis_physicalOperatorL2 :
    ∃ v : HilbertBasis {k | (rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq)
        (system Λ matter).physical k).Nonempty} ℂ (physicalStateL2 bM μ Λ matter),
      (∀ k, (v k, (minMaxValue bM μ (couplingHamiltonian Λ matter T a β plaq)
          (system Λ matter).physical k : ℂ) • v k) ∈
        (physicalOperatorL2 bM μ hD matter (couplingHamiltonian Λ matter T a β plaq)
          (couplingHamiltonian_mem_physical matter hT a β plaq)).graph) ∧
      ∀ e, {k : {k | (rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq)
        (system Λ matter).physical k).Nonempty} | minMaxValue bM μ
          (couplingHamiltonian Λ matter T a β plaq) (system Λ matter).physical k ≤ e}.Finite :=
  physicalL2_of_stateSpace (bM := bM) (μ := μ) (hD := hD) hU hinj
    (P := fun K J ↦ ∃ v : HilbertBasis {k | (rayleighBounds bM μ
        (couplingHamiltonian Λ matter T a β plaq) (system Λ matter).physical k).Nonempty} ℂ K,
      (∀ k, (v k, (minMaxValue bM μ (couplingHamiltonian Λ matter T a β plaq)
          (system Λ matter).physical k : ℂ) • v k) ∈
        (operatorOn (M := (system Λ matter).physical) J
          ((couplingHamiltonian Λ matter T a β plaq).restrict
          (couplingHamiltonian_mem_physical matter hT a β plaq))).closure.graph) ∧
      ∀ e, {k : {k | (rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq)
        (system Λ matter).physical k).Nonempty} | minMaxValue bM μ
          (couplingHamiltonian Λ matter T a β plaq) (system Λ matter).physical k ≤ e}.Finite)
    (exists_hilbertBasis_minMaxValue bM μ (hD := hD) matter hU hT ha β plaq
      (fun ψ hψ ↦ electric_mem_physical (Λ := Λ) matter hT a (ψ := ψ) hψ)
      (fun ψ hψ ↦ magnetic_mem_physical (Λ := Λ) matter β plaq (ψ := ψ) hψ))

/-- **The Hamiltonian has a compact resolvent on `L²(G^E; ℂ^m)`**, for a faithful
representation. -/
theorem exists_isCompactResolvent_stateL2 :
    ∃ s R, IsCompactResolvent (stateL2 (E := E) bM μ hD) (couplingHamiltonian Λ matter T a β plaq)
      s R := by
  obtain ⟨s, R, h⟩ := exists_isCompactResolvent_couplingHamiltonian bM μ (hD := hD) matter hU hT ha
    β plaq (L := ⊤) (fun _ _ ↦ Submodule.mem_top) (fun _ _ ↦ Submodule.mem_top)
  have htop : ((⊤ : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))).map
      (stateL2 bM μ hD)).topologicalClosure = ⊤ := by
    rw [Submodule.map_top]
    refine Submodule.dense_iff_topologicalClosure_eq_top.1 ?_
    rw [LinearMap.coe_range]
    exact denseRange_stateL2 bM μ hD hU hinj
  exact ⟨s, _, h.congr Submodule.topEquiv (LinearIsometryEquiv.ofTop _ _ htop)
    (fun _ ↦ rfl) fun _ ↦ rfl⟩

/-- **The Yang–Mills Hamiltonian is essentially self-adjoint on the algebraic states** in
`L²(G^E; ℂ^m)`, for a faithful continuous unitary matrix representation of a compact group,
arbitrary matter and couplings with `a_e > 0`. -/
theorem isSelfAdjoint_closure_stateL2 :
    IsSelfAdjoint (operatorOn (stateL2 (E := E) bM μ hD)
      (couplingHamiltonian Λ matter T a β plaq)).closure := by
  obtain ⟨s, R, h⟩ := exists_isCompactResolvent_stateL2 bM μ (hD := hD) matter hU hinj hT ha β plaq
  exact h.isSelfAdjoint_closure

/-! ### The evolution -/

omit hinj in
/-- **The evolution of the Yang–Mills Hamiltonian** on the closure of a space `L` of algebraic
states preserved by the electric and by the magnetic term: exactly one strongly continuous unitary
group satisfies `d/dt V t x = -i H x` at `t = 0` for `x` in `L`. The representation need not be
faithful. -/
theorem existsUnique_unitaryFlow_stateSpace
    {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hEL : ∀ ψ ∈ L, (system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) ψ ∈ L)
    (hML : ∀ ψ ∈ L, magnetic Λ matter β plaq ψ ∈ L) :
    ∃! W : UnitaryFlow (StateSpace bM μ hD L), ∀ x : L, (toStateSpace bM μ hD L x,
      -Complex.I • toStateSpace bM μ hD L ⟨couplingHamiltonian Λ matter T a β plaq x,
        couplingHamiltonian_mem hEL hML x x.property⟩) ∈ W.generatorGraph := by
  obtain ⟨s, R, h⟩ := exists_isCompactResolvent_couplingHamiltonian bM μ (hD := hD) matter hU hT ha
    β plaq hEL hML
  exact h.existsUnique_unitaryFlow

/-- **The evolution of the Yang–Mills Hamiltonian on the physical Hilbert space**: exactly one
strongly continuous unitary group satisfies `d/dt V t x = -i H x` at `t = 0` for all gauge-invariant
algebraic states `x`. -/
theorem existsUnique_unitaryFlow_physicalL2 :
    ∃! W : UnitaryFlow (physicalStateL2 bM μ Λ matter), ∀ x : (system Λ matter).physical,
      (toPhysicalL2 Λ bM μ hD matter x, -Complex.I • toPhysicalL2 Λ bM μ hD matter
        ⟨couplingHamiltonian Λ matter T a β plaq x,
          couplingHamiltonian_mem_physical matter hT a β plaq x x.property⟩) ∈
        W.generatorGraph := by
  obtain ⟨s, R, h⟩ := exists_isCompactResolvent_physicalL2 bM μ (hD := hD) matter hU hinj hT ha β
    plaq
  exact h.existsUnique_unitaryFlow

/-- **The generator of the evolution on the physical Hilbert space is `-iH`**, for the self-adjoint
Hamiltonian `H`. -/
theorem mem_generatorGraph_physicalL2_iff {W : UnitaryFlow (physicalStateL2 bM μ Λ matter)}
    (hW : ∀ x : (system Λ matter).physical,
      (toPhysicalL2 Λ bM μ hD matter x, -Complex.I • toPhysicalL2 Λ bM μ hD matter
        ⟨couplingHamiltonian Λ matter T a β plaq x,
          couplingHamiltonian_mem_physical matter hT a β plaq x x.property⟩) ∈ W.generatorGraph)
    (x y : physicalStateL2 bM μ Λ matter) :
    (x, -Complex.I • y) ∈ W.generatorGraph ↔
      (x, y) ∈ (physicalOperatorL2 bM μ hD matter (couplingHamiltonian Λ matter T a β plaq)
        (couplingHamiltonian_mem_physical matter hT a β plaq)).graph := by
  obtain ⟨s, R, h⟩ := exists_isCompactResolvent_physicalL2 bM μ (hD := hD) matter hU hinj hT ha β
    plaq
  exact h.mem_generatorGraph_iff hW x y

end Lattice

/-! ### Strong coupling -/

/-- **The Kogut–Susskind Hamiltonian on the physical Hilbert space**: the closure of
`(g²/2) Σ_e E_e² - (1/(2g²)) Σ_p (Tr U_p + Tr U_p†)`, defined on the gauge-invariant algebraic
states, in the space of the `ψ ∈ L²(G^E; ℂ^m)` fixed by the gauge group. Source:
arXiv:1503.02312v2, `eq:KS_Ham`. -/
abbrev kogutSusskindPhysicalL2 {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]
    [Fintype E] {Λ : Lattice V E} {P : Type*} [Fintype P] (hD : Continuous D) {ι : Type*}
    [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} (μ : Measure G) [IsFiniteMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (hT : IsColourBasis T) {MM : V → Type*}
    [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
    (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {κM : V → Type*} [∀ v, Fintype (κM v)]
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) (g2 : ℝ) (plaq : P → Σ x : V, Λ.Path x x) :=
  physicalOperatorL2 bM μ hD matter
    (couplingHamiltonian Λ matter T (fun _ ↦ g2 / 2) (fun _ ↦ -(1 / (2 * (g2 : ℂ)))) plaq)
    (couplingHamiltonian_mem_physical matter hT _ _ plaq)

section Hypercubic

variable (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hinj : Function.Injective D)
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} (μ : Measure G)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {L d : ℕ}
  (hT : IsColourBasis T) {c : ℝ} (hc : HasLinkGap T c) (hd : 2 ≤ d) {g2 : ℝ} (hg : 0 < g2)
  (hstrong : 160 * Real.exp 1 * Fintype.card n * (d - 1 : ℕ) ≤ c * g2 ^ 2) [Nonempty n] {C : ℝ}
  (hC : ∑ a, (T a).val * (T a).val = (C : ℂ) • 1) {z : G} (hz : z ∈ Subgroup.center G) {ζ : ℂ}
  (hζ : ζ ≠ 1) (hzζ : D z = ζ • 1)

include hU hinj hc hd hg hstrong hC hz hζ hzζ

/-- **Mass gap and confinement on the physical Hilbert space, hypercubic torus**:
`LGT.YangMills.strongCoupling_spectrum_hypercubicTorus` for the self-adjoint Kogut–Susskind
Hamiltonian on all gauge-invariant vectors of `L²(G^E; ℂ^m)`, for a faithful representation, with
the same constants. -/
theorem strongCoupling_physicalL2_hypercubicTorus [NeZero L] (hL : 4 ≤ L) :
    let Λ := hypercubicTorus L d
    let δ := excitedLinkEnergy (Fintype.card n) c g2 (d - 1)
    let E₀ := groundEnergy Λ (noMatter _ D) (noMatterBasis _) μ
      (hamiltonian Λ hT g2 (hypercubicSquares L d))
    4 / 5 * (g2 / 2 * c) ≤ δ ∧
      IsGappedOperator (kogutSusskindPhysicalL2 hD μ hT (noMatter _ D) (noMatterBasis _) g2
        (hypercubicSquares L d)) E₀ (4 * δ) ∧
      ∀ (x y : Fin d → ZMod L) (p : Λ.Path x y), x ≠ y →
        (∀ q : Λ.Path x y, p.length ≤ q.length) →
        ∃ E ∈ Set.Icc (E₀ + δ * p.length) (E₀ + g2 / 2 * C * p.length),
          IsGroundEnergy (kogutSusskindPhysicalL2 hD μ hT (quarkPair D x y) (pairBasis n x y) g2
            (hypercubicSquares L d)) E := by
  intro Λ δ E₀
  have h := strongCoupling_spectrum_hypercubicTorus hD hU μ hT hc hd hg hstrong hC hz hζ hzζ hL
  refine ⟨h.1, isGappedOperator_physicalOperatorL2 hU hinj h.2.1, fun x y p hxy hp ↦ ?_⟩
  obtain ⟨E, hE, h1⟩ := h.2.2 x y p hxy hp
  exact ⟨E, hE, isGroundEnergy_physicalOperatorL2 hU hinj h1⟩

/-- **Mass gap and confinement on the physical Hilbert space, open hypercubic lattice**
`{0, …, L - 1}^d` with `L ≥ 2`, `d ≥ 2`: the statements and the constants of
`LGT.YangMills.strongCoupling_physicalL2_hypercubicTorus`. -/
theorem strongCoupling_physicalL2_hypercubicOpen (hL : 2 ≤ L) :
    let Λ := hypercubicOpen L d
    let δ := excitedLinkEnergy (Fintype.card n) c g2 (d - 1)
    let E₀ := groundEnergy Λ (noMatter _ D) (noMatterBasis _) μ
      (hamiltonian Λ hT g2 (hypercubicOpenSquares L d))
    4 / 5 * (g2 / 2 * c) ≤ δ ∧
      IsGappedOperator (kogutSusskindPhysicalL2 hD μ hT (noMatter _ D) (noMatterBasis _) g2
        (hypercubicOpenSquares L d)) E₀ (4 * δ) ∧
      ∀ (x y : Fin d → Fin L) (p : Λ.Path x y), x ≠ y →
        (∀ q : Λ.Path x y, p.length ≤ q.length) →
        ∃ E ∈ Set.Icc (E₀ + δ * p.length) (E₀ + g2 / 2 * C * p.length),
          IsGroundEnergy (kogutSusskindPhysicalL2 hD μ hT (quarkPair D x y) (pairBasis n x y) g2
            (hypercubicOpenSquares L d)) E := by
  intro Λ δ E₀
  have h := strongCoupling_spectrum_hypercubicOpen hD hU μ hT hc hd hg hstrong hC hz hζ hzζ hL
  refine ⟨h.1, isGappedOperator_physicalOperatorL2 hU hinj h.2.1, fun x y p hxy hp ↦ ?_⟩
  obtain ⟨E, hE, h1⟩ := h.2.2 x y p hxy hp
  exact ⟨E, hE, isGroundEnergy_physicalOperatorL2 hU hinj h1⟩

end Hypercubic

/-! ### The special unitary groups -/

section SpecialUnitary

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace (specialUnitaryGroup n ℂ)]
  [BorelSpace (specialUnitaryGroup n ℂ)] (ν : Measure (specialUnitaryGroup n ℂ))
  [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsOpenPosMeasure] [Nontrivial n]
  {S : ι → lieAlgebra (specialUnitaryHom n)} (hS : IsColourBasis S) {L d : ℕ} (hd : 2 ≤ d)
  {g2 : ℝ} (hg : 0 < g2)
  (hstrong : 320 * Real.exp 1 * (Fintype.card n : ℝ) ^ 2 * (d - 1 : ℕ) ≤
    ((Fintype.card n : ℝ) ^ 2 - 1) * g2 ^ 2)

omit [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  [Nontrivial n] in
theorem specialUnitaryHom_injective : Function.Injective (specialUnitaryHom n) :=
  Subtype.val_injective

include hd hg hstrong

/-- **Mass gap and confinement of `SU(N)` on the physical Hilbert space, hypercubic torus**:
`LGT.YangMills.strongCoupling_spectrum_hypercubicTorus_specialUnitary` for the self-adjoint
Hamiltonian on all gauge-invariant vectors of `L²(SU(N)^E; ℂ^m)`, with the same constants. The
lattice spacing is fixed; this is not a statement about the continuum theory. -/
theorem strongCoupling_physicalL2_hypercubicTorus_specialUnitary [NeZero L] (hL : 4 ≤ L) :
    let Λ := hypercubicTorus L d
    let δ := stringGap n g2 (d - 1)
    let E₀ := groundEnergy Λ (noMatter _ (specialUnitaryHom n)) (noMatterBasis _) ν
      (hamiltonian Λ hS g2 (hypercubicSquares L d))
    4 / 5 * (g2 / 2 * fundamentalCasimir n) ≤ δ ∧
      IsGappedOperator (kogutSusskindPhysicalL2 continuous_specialUnitaryHom ν hS (noMatter _ _)
        (noMatterBasis _) g2 (hypercubicSquares L d)) E₀ (4 * δ) ∧
      ∀ (x y : Fin d → ZMod L) (p : Λ.Path x y), x ≠ y →
        (∀ q : Λ.Path x y, p.length ≤ q.length) →
        ∃ E ∈ Set.Icc (E₀ + δ * p.length) (E₀ + g2 / 2 * fundamentalCasimir n * p.length),
          IsGroundEnergy (kogutSusskindPhysicalL2 continuous_specialUnitaryHom ν hS
            (quarkPair _ x y) (pairBasis n x y) g2 (hypercubicSquares L d)) E := by
  intro Λ δ E₀
  have h := strongCoupling_spectrum_hypercubicTorus_specialUnitary ν hS hd hg hstrong hL
  refine ⟨h.1, isGappedOperator_physicalOperatorL2 specialUnitaryHom_mem_unitaryGroup
    specialUnitaryHom_injective h.2.1, fun x y p hxy hp ↦ ?_⟩
  obtain ⟨E, hE, h1⟩ := h.2.2 x y p hxy hp
  exact ⟨E, hE, isGroundEnergy_physicalOperatorL2 specialUnitaryHom_mem_unitaryGroup
    specialUnitaryHom_injective h1⟩

/-- **Mass gap and confinement of `SU(N)` on the physical Hilbert space, open hypercubic lattice**
`{0, …, L - 1}^d` with `L ≥ 2`, `d ≥ 2`: the statements and the constants of
`LGT.YangMills.strongCoupling_physicalL2_hypercubicTorus_specialUnitary`. -/
theorem strongCoupling_physicalL2_hypercubicOpen_specialUnitary (hL : 2 ≤ L) :
    let Λ := hypercubicOpen L d
    let δ := stringGap n g2 (d - 1)
    let E₀ := groundEnergy Λ (noMatter _ (specialUnitaryHom n)) (noMatterBasis _) ν
      (hamiltonian Λ hS g2 (hypercubicOpenSquares L d))
    4 / 5 * (g2 / 2 * fundamentalCasimir n) ≤ δ ∧
      IsGappedOperator (kogutSusskindPhysicalL2 continuous_specialUnitaryHom ν hS (noMatter _ _)
        (noMatterBasis _) g2 (hypercubicOpenSquares L d)) E₀ (4 * δ) ∧
      ∀ (x y : Fin d → Fin L) (p : Λ.Path x y), x ≠ y →
        (∀ q : Λ.Path x y, p.length ≤ q.length) →
        ∃ E ∈ Set.Icc (E₀ + δ * p.length) (E₀ + g2 / 2 * fundamentalCasimir n * p.length),
          IsGroundEnergy (kogutSusskindPhysicalL2 continuous_specialUnitaryHom ν hS
            (quarkPair _ x y) (pairBasis n x y) g2 (hypercubicOpenSquares L d)) E := by
  intro Λ δ E₀
  have h := strongCoupling_spectrum_hypercubicOpen_specialUnitary ν hS hd hg hstrong hL
  refine ⟨h.1, isGappedOperator_physicalOperatorL2 specialUnitaryHom_mem_unitaryGroup
    specialUnitaryHom_injective h.2.1, fun x y p hxy hp ↦ ?_⟩
  obtain ⟨E, hE, h1⟩ := h.2.2 x y p hxy hp
  exact ⟨E, hE, isGroundEnergy_physicalOperatorL2 specialUnitaryHom_mem_unitaryGroup
    specialUnitaryHom_injective h1⟩

end SpecialUnitary

/-! ### The unitary groups -/

section Unitary

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace (unitaryGroup n ℂ)]
  [BorelSpace (unitaryGroup n ℂ)] (ν : Measure (unitaryGroup n ℂ)) [IsProbabilityMeasure ν]
  [ν.IsMulLeftInvariant] [ν.IsOpenPosMeasure] [Nonempty n] {S : ι → lieAlgebra (unitaryHom n)}
  (hS : IsColourBasis S) {L d : ℕ} (hd : 2 ≤ d) {g2 : ℝ} (hg : 0 < g2)
  (hstrong : 320 * Real.exp 1 * (d - 1 : ℕ) ≤ g2 ^ 2)

omit [MeasurableSpace (unitaryGroup n ℂ)] [BorelSpace (unitaryGroup n ℂ)] [Nonempty n] in
theorem unitaryHom_injective : Function.Injective (unitaryHom n) :=
  Subtype.val_injective

include hd hg hstrong

/-- **Mass gap and confinement of `U(N)` on the physical Hilbert space, hypercubic torus**:
`LGT.YangMills.strongCoupling_spectrum_hypercubicTorus_unitary` for the self-adjoint Hamiltonian on
all gauge-invariant vectors of `L²(U(N)^E; ℂ^m)`, with the same constants. The lattice spacing is
fixed; this is not a statement about the continuum theory. -/
theorem strongCoupling_physicalL2_hypercubicTorus_unitary [NeZero L] (hL : 4 ≤ L) :
    let Λ := hypercubicTorus L d
    let δ := Fintype.card n * (g2 / 4 - 16 * Real.exp 1 * (d - 1 : ℕ) / g2)
    let E₀ := groundEnergy Λ (noMatter _ (unitaryHom n)) (noMatterBasis _) ν
      (hamiltonian Λ hS g2 (hypercubicSquares L d))
    g2 * Fintype.card n / 5 ≤ δ ∧
      IsGappedOperator (kogutSusskindPhysicalL2 continuous_unitaryHom ν hS (noMatter _ _)
        (noMatterBasis _) g2 (hypercubicSquares L d)) E₀ (4 * δ) ∧
      ∀ (x y : Fin d → ZMod L) (p : Λ.Path x y), x ≠ y →
        (∀ q : Λ.Path x y, p.length ≤ q.length) →
        ∃ E ∈ Set.Icc (E₀ + δ * p.length) (E₀ + g2 * Fintype.card n / 4 * p.length),
          IsGroundEnergy (kogutSusskindPhysicalL2 continuous_unitaryHom ν hS (quarkPair _ x y)
            (pairBasis n x y) g2 (hypercubicSquares L d)) E := by
  intro Λ δ E₀
  have h := strongCoupling_spectrum_hypercubicTorus_unitary ν hS hd hg hstrong hL
  refine ⟨h.1, isGappedOperator_physicalOperatorL2 unitaryHom_mem_unitaryGroup
    unitaryHom_injective h.2.1, fun x y p hxy hp ↦ ?_⟩
  obtain ⟨E, hE, h1⟩ := h.2.2 x y p hxy hp
  exact ⟨E, hE, isGroundEnergy_physicalOperatorL2 unitaryHom_mem_unitaryGroup
    unitaryHom_injective h1⟩

/-- **Mass gap and confinement of `U(N)` on the physical Hilbert space, open hypercubic lattice**
`{0, …, L - 1}^d` with `L ≥ 2`, `d ≥ 2`: the statements and the constants of
`LGT.YangMills.strongCoupling_physicalL2_hypercubicTorus_unitary`. -/
theorem strongCoupling_physicalL2_hypercubicOpen_unitary (hL : 2 ≤ L) :
    let Λ := hypercubicOpen L d
    let δ := Fintype.card n * (g2 / 4 - 16 * Real.exp 1 * (d - 1 : ℕ) / g2)
    let E₀ := groundEnergy Λ (noMatter _ (unitaryHom n)) (noMatterBasis _) ν
      (hamiltonian Λ hS g2 (hypercubicOpenSquares L d))
    g2 * Fintype.card n / 5 ≤ δ ∧
      IsGappedOperator (kogutSusskindPhysicalL2 continuous_unitaryHom ν hS (noMatter _ _)
        (noMatterBasis _) g2 (hypercubicOpenSquares L d)) E₀ (4 * δ) ∧
      ∀ (x y : Fin d → Fin L) (p : Λ.Path x y), x ≠ y →
        (∀ q : Λ.Path x y, p.length ≤ q.length) →
        ∃ E ∈ Set.Icc (E₀ + δ * p.length) (E₀ + g2 * Fintype.card n / 4 * p.length),
          IsGroundEnergy (kogutSusskindPhysicalL2 continuous_unitaryHom ν hS (quarkPair _ x y)
            (pairBasis n x y) g2 (hypercubicOpenSquares L d)) E := by
  intro Λ δ E₀
  have h := strongCoupling_spectrum_hypercubicOpen_unitary ν hS hd hg hstrong hL
  refine ⟨h.1, isGappedOperator_physicalOperatorL2 unitaryHom_mem_unitaryGroup
    unitaryHom_injective h.2.1, fun x y p hxy hp ↦ ?_⟩
  obtain ⟨E, hE, h1⟩ := h.2.2 x y p hxy hp
  exact ⟨E, hE, isGroundEnergy_physicalOperatorL2 unitaryHom_mem_unitaryGroup
    unitaryHom_injective h1⟩

end Unitary

end YangMills

end LGT

end
