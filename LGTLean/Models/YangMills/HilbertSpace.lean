/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GaugeRemoval
import LGTLean.Models.YangMills.HaarValue
import LGTLean.Models.YangMills.MassGap
import LGTLean.Net.BoundedPerturbation
import LGTLean.Realization.CasimirProper
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# The Yang–Mills Hamiltonian as a self-adjoint operator on a Hilbert space

The algebraic states of a lattice gauge theory with a compact gauge group `G` are functions on the
configurations `G^E` with values in the states of the matter. This file sends them to the Hilbert
space `L²(G^E; ℂ^m)` of square integrable functions (`LGT.YangMills.stateL2`), an isometry for the
inner product `LGT.YangMills.latticeInner`, and defines, for a space `L` of states preserved by an
operator `H`, for example the gauge-invariant states,

* the Hilbert space `LGT.YangMills.StateSpace bM μ hD L`, the closure of `L` in `L²(G^E; ℂ^m)`;
* the closed operator `LGT.YangMills.closedOperator`, the closure of `H` on `L`.

For the Hamiltonian `H = Σ_e a_e E_e² + Σ_p (β_p Tr U_p + h.c.)`, `a_e > 0`, with arbitrary matter,
the magnetic term is bounded, and the electric energy is diagonal. The electric energy `E²` of a
link has finitely many eigenvalues below every level, with multiplicity
(`LGT.RepFunctions.exists_finiteDimensional_casimir_le`), so the closure of `H` on `L` has a compact
resolvent (`LGT.YangMills.exists_isCompactResolvent_couplingHamiltonian`). Hence it is self-adjoint
(`LGT.YangMills.isSelfAdjoint_couplingHamiltonian`), and its eigenvalues with multiplicity are the
min–max values `LGT.YangMills.minMaxValue` on the algebraic states of `L`
(`LGT.YangMills.exists_hilbertBasis_minMaxValue`). The least point of the spectrum on the
gauge-invariant states is `LGT.YangMills.groundEnergy`
(`LGT.YangMills.isGroundEnergy_groundEnergy`). The compact gauge group is arbitrary, and no coupling
needs to be strong here.

The Hilbert space `StateSpace` is the closure of the given algebraic states. If `D` is injective
the closure of all states is `L²(G^E; ℂ^m)`; this density is not used here and is proved in
`LGTLean/Models/YangMills/PhysicalSpace.lean`.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

/-! ### The electric and the magnetic term -/

section Algebra

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {P : Type*} [Fintype P] {ι : Type*} [Fintype ι]
  {T : ι → lieAlgebra D}

/-- The electric energy preserves the gauge-invariant states. -/
theorem electric_mem_physical [DecidableEq ι] (hT : IsColourBasis T)
    (a : E → ℝ) {ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hψ : ψ ∈ (system Λ matter).physical) :
    (system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) ψ ∈ (system Λ matter).physical := by
  rw [GaugeSystem.electric, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun e _ ↦ ?_
  rw [GaugeSystem.mem_physical_iff] at hψ ⊢
  intro g
  have h := (system Λ matter).conj_gauge_linkEmb_of_mem_invariants g e
    (Subalgebra.smul_mem _ (casimir_mem_invariants hT) (a e : ℂ))
  rw [conjAlgEquiv_apply, Units.mul_inv_eq_iff_eq_mul] at h
  have h' := LinearMap.congr_fun h ψ
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hψ] at h'
  exact h'

variable (Λ) in
/-- The magnetic term `Σ_p (β_p Tr U_p + β̄_p Tr U_p†)`. -/
def magnetic (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x) :
    Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  ∑ p, (β p • (system Λ matter).wilsonLoop (plaq p).2 +
    star (β p) • (system Λ matter).wilsonLoop (plaq p).2.reverse)

theorem magnetic_mem_physical (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x)
    {ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} (hψ : ψ ∈ (system Λ matter).physical) :
    magnetic Λ matter β plaq ψ ∈ (system Λ matter).physical := by
  rw [magnetic, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun p _ ↦ Submodule.add_mem _
    (Submodule.smul_mem _ _ (wilsonLoop_mem_physical Λ matter _ hψ))
    (Submodule.smul_mem _ _ (wilsonLoop_mem_physical Λ matter _ hψ))

/-- The Hamiltonian preserves the gauge-invariant states. -/
theorem couplingHamiltonian_mem_physical [DecidableEq ι] (hT : IsColourBasis T) (a : E → ℝ)
    (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x) :
    ∀ ψ ∈ (system Λ matter).physical,
      couplingHamiltonian Λ matter T a β plaq ψ ∈ (system Λ matter).physical := fun _ hψ ↦
  Submodule.add_mem _ (electric_mem_physical matter hT a hψ)
    (magnetic_mem_physical matter β plaq hψ)

variable {matter} in
omit [Fintype V] in
/-- The Hamiltonian preserves a space of states preserved by its electric and by its magnetic
term. -/
theorem couplingHamiltonian_mem {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    {a : E → ℝ} {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x}
    (hEL : ∀ ψ ∈ L, (system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) ψ ∈ L)
    (hML : ∀ ψ ∈ L, magnetic Λ matter β plaq ψ ∈ L) :
    ∀ ψ ∈ L, couplingHamiltonian Λ matter T a β plaq ψ ∈ L := fun ψ hψ ↦
  L.add_mem (hEL ψ hψ) (hML ψ hψ)

end Algebra

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [TopologicalSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type*}
  [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) (μ : Measure G)
  [IsFiniteMeasure μ] (hD : Continuous D)

/-! ### The Hilbert space -/

variable (κM E) in
/-- **The Hilbert space of the lattice gauge theory**: the square integrable functions of the
configuration, with values in the states of the matter. -/
abbrev L2State : Type _ :=
  Lp (EuclideanSpace ℂ (∀ v, κM v)) 2 (Measure.pi fun _ : E ↦ μ)

/-- The components of an algebraic state as a function of the configuration. -/
def components (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) (u : E → G) :
    EuclideanSpace ℂ (∀ v, κM v) :=
  WithLp.toLp 2 fun m ↦ (Basis.piTensorProduct bM).coord m (value u ψ)

theorem memLp_components (hD : Continuous D)
    (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    MemLp (components bM ψ) 2 (Measure.pi fun _ : E ↦ μ) :=
  MemLp.of_eval_piLp fun m ↦ memLp_component μ hD ((Basis.piTensorProduct bM).coord m) ψ 2

/-- **The algebraic states as square integrable functions.** -/
def stateL2 : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D) →ₗ[ℂ] L2State E κM μ where
  toFun ψ := (memLp_components bM μ hD ψ).toLp _
  map_add' ψ φ := by
    rw [← MemLp.toLp_add]
    congr 1
    funext u
    ext m
    simp [components]
  map_smul' c ψ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    congr 1
    funext u
    ext m
    simp [components]

theorem stateL2_ae (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    stateL2 bM μ hD ψ =ᵐ[Measure.pi fun _ : E ↦ μ] components bM ψ :=
  MemLp.coeFn_toLp (memLp_components bM μ hD ψ)

/-- **The embedding in `L²(G^E; ℂ^m)` is an isometry.** -/
theorem inner_stateL2 (ψ φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ⟪stateL2 bM μ hD ψ, stateL2 bM μ hD φ⟫_ℂ = latticeInner bM μ ψ φ := by
  rw [latticeInner_eq_integral bM μ hD, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [stateL2_ae bM μ hD ψ, stateL2_ae bM μ hD φ] with u h1 h2
  rw [h1, h2, basisInner_eq_sum _ (Finset.subset_univ _), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [RCLike.inner_apply, mul_comm]
  rfl

/-- **The Hilbert space of a space `L` of algebraic states**: the closure of `L` in
`L²(G^E; ℂ^m)`. -/
abbrev StateSpace (L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) : Type _ :=
  (L.map (stateL2 bM μ hD)).topologicalClosure

/-- The embedding of a space of algebraic states in its Hilbert space. -/
def toStateSpace (L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) :
    L →ₗ[ℂ] StateSpace bM μ hD L :=
  ((stateL2 bM μ hD).domRestrict L).codRestrict _ fun x ↦
    Submodule.le_topologicalClosure _ ⟨x, x.property, rfl⟩

variable (L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)))

theorem coe_toStateSpace (x : L) :
    (toStateSpace bM μ hD L x : L2State E κM μ) = stateL2 bM μ hD x := rfl

theorem inner_toStateSpace (x y : L) :
    ⟪toStateSpace bM μ hD L x, toStateSpace bM μ hD L y⟫_ℂ = latticeInner bM μ x.val y.val :=
  inner_stateL2 bM μ hD _ _

theorem denseRange_toStateSpace : DenseRange (toStateSpace bM μ hD L) := by
  intro y
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := Metric.mem_closure_iff.1 y.property ε hε
  exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, h⟩

variable {L} in
/-- **The closed operator of an algebraic operator `H` on a space `L` of states that it
preserves**: the closure of `H`, defined on `L`, in the Hilbert space of `L`. -/
def closedOperator (H : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)))
    (hL : ∀ x ∈ L, H x ∈ L) : StateSpace bM μ hD L →ₗ.[ℂ] StateSpace bM μ hD L :=
  (operatorOn (toStateSpace bM μ hD L) (H.restrict hL)).closure

/-! ### The magnetic term is bounded -/

variable [DecidableEq E] {Λ : Lattice V E} (matter : ∀ v, Matter D (Module.End ℂ (MM v)))

/-- **A Wilson loop is bounded by the number of colours**, for a unitary representation. -/
theorem norm_stateL2_wilsonLoop_le (hU : ∀ g, D g ∈ unitaryGroup n ℂ) {x : V} (p : Λ.Path x x)
    (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ‖stateL2 bM μ hD ((system Λ matter).wilsonLoop p ψ)‖ ≤
      Fintype.card n * ‖stateL2 bM μ hD ψ‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [stateL2_ae bM μ hD ψ,
    stateL2_ae bM μ hD ((system Λ matter).wilsonLoop p ψ)] with u h1 h2
  have h3 : components bM ((system Λ matter).wilsonLoop p ψ) u =
      (D (p.holonomy u)).trace • components bM ψ u := by
    ext m
    simp [components, value_wilsonLoop]
  rw [h1, h2, h3, norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ ↦ entry_norm_bound_of_unitary (hU _) i i).trans ?_
  simp

/-! ### The Hamiltonian -/

variable {P : Type*} [Fintype P] {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}

/-- **The magnetic term is bounded** by `Σ_p 2 N |β_p|`. -/
theorem norm_stateL2_magnetic_le (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (β : P → ℂ)
    (plaq : P → Σ x : V, Λ.Path x x) (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ‖stateL2 bM μ hD (magnetic Λ matter β plaq ψ)‖ ≤
      (∑ p, 2 * ‖β p‖ * Fintype.card n) * ‖stateL2 bM μ hD ψ‖ := by
  rw [magnetic, LinearMap.sum_apply, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_star]
  have h1 := mul_le_mul_of_nonneg_left
    (norm_stateL2_wilsonLoop_le bM μ hD matter hU (plaq p).2 ψ) (norm_nonneg (β p))
  have h2 := mul_le_mul_of_nonneg_left
    (norm_stateL2_wilsonLoop_le bM μ hD matter hU (plaq p).2.reverse ψ) (norm_nonneg (β p))
  linarith

variable [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD} (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
  [DecidableEq ι] (hT : IsColourBasis T) {a : E → ℝ} (ha : ∀ e, 0 < a e) (β : P → ℂ)
  (plaq : P → Σ x : V, Λ.Path x x) {L}
  (hEL : ∀ ψ ∈ L, (system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) ψ ∈ L)
  (hML : ∀ ψ ∈ L, magnetic Λ matter β plaq ψ ∈ L)

include hU hT ha in
/-- **The Yang–Mills Hamiltonian has a compact resolvent** on every space `L` of states preserved by
the electric and by the magnetic term, for arbitrary matter and couplings with `a_e > 0`. -/
theorem exists_isCompactResolvent_couplingHamiltonian :
    ∃ s R, IsCompactResolvent (toStateSpace bM μ hD L)
      ((couplingHamiltonian Λ matter T a β plaq).restrict (couplingHamiltonian_mem hEL hML)) s
        R := by
  classical
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  obtain ⟨κ, b, ev, hb, hev⟩ := exists_haar_eigenbasis μ hD hU hTh
  have hev0 : ∀ k, 0 ≤ ev k := fun k ↦ by
    have h1 := haarInner_casimir_nonneg μ hD hU hTh (b k)
    rw [hb, hev, map_smul, basisInner_basis] at h1
    simpa using h1
  rw [casimir_eq_casimir hT hT'] at hev
  -- finitely many eigenvalues of a link below every level
  have hevfin : ∀ r, {k | ev k ≤ r}.Finite := fun r ↦ by
    obtain ⟨W, hW, hWr⟩ := exists_finiteDimensional_casimir_le hD hU hT r
    have hli : LinearIndependent ℂ fun k : {k | ev k ≤ r} ↦
        (⟨b k, hWr _ _ k.property (hev k)⟩ : W) :=
      LinearIndependent.of_comp W.subtype (b.linearIndependent.comp _ Subtype.val_injective)
    exact Set.finite_coe_iff.1 hli.finite
  -- and of the lattice
  have hfin : ∀ r, {p : (∀ v, κM v) × (E → κ) | ∑ e, a e * ev (p.2 e) ≤ r}.Finite := fun r ↦ by
    refine (Set.finite_univ.prod (Set.Finite.pi' fun e ↦ hevfin (r / a e))).subset fun p hp ↦ ?_
    refine ⟨Set.mem_univ _, fun e ↦ ?_⟩
    have h1 : a e * ev (p.2 e) ≤ ∑ e, a e * ev (p.2 e) :=
      Finset.single_le_sum (f := fun e ↦ a e * ev (p.2 e))
        (fun e _ ↦ mul_nonneg (ha e).le (hev0 _)) (Finset.mem_univ e)
    change ev (p.2 e) ≤ r / a e
    rw [le_div_iff₀ (ha e), mul_comm]
    exact h1.trans hp
  have hsym : IsAdjoint (productBasis bM fun _ : E ↦ b) (magnetic Λ matter β plaq)
      (magnetic Λ matter β plaq) := .sum _ fun p _ ↦
    ((isAdjoint_wilsonLoop bM μ hD hU Λ matter hb (plaq p).2).smul (β p)).add_self
  exact exists_isCompactResolvent_restrict (b := productBasis bM fun _ : E ↦ b)
    (fun x y ↦ by
      rw [inner_toStateSpace, latticeInner_eq_basisInner bM μ hD hU hb])
    (denseRange_toStateSpace bM μ hD L)
    (electric_link_productBasis bM Λ matter hev a) hfin hsym hEL hML
    fun x ↦ norm_stateL2_magnetic_le bM μ hD matter hU β plaq x

omit [DecidableEq E] in
include hU in
theorem injective_toStateSpace : Function.Injective (toStateSpace bM μ hD L) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext ?_
  refine (latticeInner_self_eq_zero bM μ hD hU).1 ?_
  rw [← inner_toStateSpace bM μ hD, hx, inner_zero_left]

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [DecidableEq E] in
/-- The Rayleigh bounds in the Hilbert space of `L` are those of the algebraic states of `L`. -/
theorem ritzBounds_toStateSpace
    {H : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))} (hL : ∀ x ∈ L, H x ∈ L)
    (k : ℕ) :
    ritzBounds (toStateSpace bM μ hD L) (H.restrict hL) k = rayleighBounds bM μ H L k := by
  have hn : ∀ x : L, ‖toStateSpace bM μ hD L x‖ ^ 2 = (latticeInner bM μ x.val x.val).re :=
    fun x ↦ by
      rw [← inner_toStateSpace bM μ hD]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) (toStateSpace bM μ hD L x)).symm
  ext e
  constructor
  · rintro ⟨W, hW, hWe⟩
    refine ⟨W.map L.subtype, Submodule.map_subtype_le _ _, ?_, ?_⟩
    · rw [← hW]
      exact (Submodule.equivMapOfInjective L.subtype L.injective_subtype W).finrank_eq.symm
    · rintro _ ⟨x, hx, rfl⟩
      have h := hWe x hx
      rwa [inner_toStateSpace, hn] at h
  · rintro ⟨W, hWL, hW, hWe⟩
    refine ⟨W.comap L.subtype, ?_, fun x hx ↦ ?_⟩
    · rw [← hW]
      exact (Submodule.comapSubtypeEquivOfLe hWL).finrank_eq
    · rw [inner_toStateSpace, hn]
      exact hWe x hx

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [DecidableEq E] in
theorem ritzValue_toStateSpace
    {H : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))} (hL : ∀ x ∈ L, H x ∈ L)
    (k : ℕ) : ritzValue (toStateSpace bM μ hD L) (H.restrict hL) k = minMaxValue bM μ H L k := by
  rw [ritzValue, ritzBounds_toStateSpace, minMaxValue]

include hU hT ha

/-- **The Yang–Mills Hamiltonian is self-adjoint**: its closure on every space `L` of states
preserved by the electric and by the magnetic term, for example all states or the gauge-invariant
states. -/
theorem isSelfAdjoint_couplingHamiltonian :
    IsSelfAdjoint (closedOperator bM μ hD (couplingHamiltonian Λ matter T a β plaq)
        (couplingHamiltonian_mem hEL hML)) := by
  obtain ⟨s, R, h⟩ := exists_isCompactResolvent_couplingHamiltonian bM μ (hD := hD) matter hU hT
    ha β plaq hEL hML
  exact h.isSelfAdjoint_closure

/-- **The min–max values are the eigenvalues of the self-adjoint Hamiltonian**: the Hilbert space of
`L` has an orthonormal basis of eigenvectors, the `k`-th with the `k`-th min–max value of `H` on
the algebraic states of `L` as its eigenvalue, and finitely many of them lie below every level. -/
theorem exists_hilbertBasis_minMaxValue :
    ∃ v : HilbertBasis {k | (rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq) L
        k).Nonempty} ℂ (StateSpace bM μ hD L),
      (∀ k, (v k, (minMaxValue bM μ (couplingHamiltonian Λ matter T a β plaq) L k : ℂ) • v k) ∈
        (closedOperator bM μ hD (couplingHamiltonian Λ matter T a β plaq)
        (couplingHamiltonian_mem hEL hML)).graph) ∧
      ∀ e, {k : {k | (rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq) L
        k).Nonempty} | minMaxValue bM μ (couplingHamiltonian Λ matter T a β plaq) L k ≤
          e}.Finite := by
  obtain ⟨s, R, h⟩ := exists_isCompactResolvent_couplingHamiltonian bM μ (hD := hD) matter hU hT
    ha β plaq hEL hML
  have key := h.exists_hilbertBasis_ritzValue (injective_toStateSpace bM μ hU)
  rw [funext (ritzBounds_toStateSpace bM μ (couplingHamiltonian_mem hEL hML))] at key
  simp only [ritzValue_toStateSpace] at key
  exact key

/-- **The spectrum of the self-adjoint Hamiltonian is the set of the min–max values.** -/
theorem spectrumSet_couplingHamiltonian :
    spectrumSet (closedOperator bM μ hD (couplingHamiltonian Λ matter T a β plaq)
        (couplingHamiltonian_mem hEL hML)) =
      (fun k ↦ (minMaxValue bM μ (couplingHamiltonian Λ matter T a β plaq) L k : ℂ)) ''
        {k | (rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq) L k).Nonempty} := by
  obtain ⟨s, R, h⟩ := exists_isCompactResolvent_couplingHamiltonian bM μ (hD := hD) matter hU hT
    ha β plaq hEL hML
  have key := h.spectrumSet_eq (injective_toStateSpace bM μ hU)
  simp only [ritzBounds_toStateSpace, ritzValue_toStateSpace] at key
  exact key

/-- **The infimum of the energies of the gauge-invariant states is the least point of the spectrum**
of the self-adjoint Hamiltonian on the gauge-invariant states, if there are any, for arbitrary
matter and at every coupling. -/
theorem isGroundEnergy_groundEnergy (hne : (system Λ matter).physical ≠ ⊥) :
    IsGroundEnergy (closedOperator bM μ hD (couplingHamiltonian Λ matter T a β plaq)
        (couplingHamiltonian_mem_physical matter hT a β plaq))
      (groundEnergy Λ matter bM μ (couplingHamiltonian Λ matter T a β plaq)) := by
  obtain ⟨s, R, h⟩ := exists_isCompactResolvent_couplingHamiltonian bM μ (hD := hD) matter hU hT
    ha β plaq (fun ψ hψ ↦ electric_mem_physical (Λ := Λ) matter hT a (ψ := ψ) hψ)
    (fun ψ hψ ↦ magnetic_mem_physical (Λ := Λ) matter β plaq (ψ := ψ) hψ)
  obtain ⟨Ψ, hΨ, hΨ0⟩ := (Submodule.ne_bot_iff _).1 hne
  have key := h.isGroundEnergy (injective_toStateSpace bM μ hU) (by
    rw [ritzBounds_toStateSpace]
    exact rayleighBounds_nonempty _ μ hD hU _ ((Submodule.span_singleton_le_iff_mem _ _).mpr hΨ)
      (finrank_span_singleton hΨ0))
  rwa [ritzValue_toStateSpace, ← groundEnergy_eq_minMaxValue bM μ hD hU] at key

end YangMills

end LGT

end
