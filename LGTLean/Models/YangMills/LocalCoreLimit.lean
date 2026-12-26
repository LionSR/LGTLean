/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.InfiniteVolumeCore
import LGTLean.Reduction.AsymptoticBand

/-!
# The local operators as a common core for finite lattices that exhaust `ℤ^d`

Let finite lattices `Λ_i`, with arbitrary boundary conditions, agree with `ℤ^d` on boxes that
exhaust `ℤ^d`, for instance the tori. Let `Ω_i` be the ground state of the Yang–Mills Hamiltonian
`H_i` on `Λ_i` without matter, with the energy `E_i`, for the couplings of the strong coupling
condition `160 e N (d - 1) |β| ≤ ρ c a`, `ρ < 1`. For the local operators `X` on the links of `ℤ^d`,
as operators on the lattices, and for a number `e`:

* the scalar products `⟨X Ω_i, Y Ω_i⟩` converge
  (`LGT.YangMills.IsLinkBasis.exists_tendsto_inner_localVector`);
* the vectors `X Ω_i` are a common core of the operators `H_i - E_i - e`, in the sense of
  `LGT.IsLocalCore` (`LGT.YangMills.IsLinkBasis.isLocalCore`);
* approximate eigenvectors of `H_i - E_i` that are approximated by local operators, uniformly in
  `i`, give approximate eigenvectors of the Hamiltonian of the infinite lattice
  (`LGT.YangMills.IsLinkBasis.exists_mem_graph_of_isAsymptoticallyLocal`).

The second statement follows from the essential self-adjointness of the Hamiltonian of the infinite
lattice on the local vectors (`LGT.YangMills.IsLinkBasis.closure_infiniteVolumeHamiltonian`): a
local operator with `(H - e + i μ) O Ω` close to `Y Ω` in infinite volume has this property for all
large `Λ_i`, since `[H_i, O]` is the same operator for all of them.
-/

open Filter ManyBody MeasureTheory Topology
open scoped ComplexOrder TensorProduct Matrix InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

/-- The square norm of the vector of `X` in the Hilbert space of a state. -/
private theorem apply_star_mul_self_eq {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ω : A →ₚ[ℂ] ℂ) (X : A) :
    ω (star X * X) = ((‖gnsVector ω X‖ ^ 2 : ℝ) : ℂ) := by
  have h4 := inner_gnsVector ω X X
  rw [inner_self_eq_norm_sq_to_K] at h4
  exact h4.symm.trans (by norm_cast)

/-- The resolvents of a generator from a core of vectors of algebra elements. -/
private theorem exists_near_of_closure {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {ω : A →ₚ[ℂ] ℂ} {δ : Submodule ℂ (A × A)} {V : UnitaryFlow ω.GNS}
    (hV : V.generator.graph = (gnsGraph ω δ).topologicalClosure) (Y : A) (e : ℝ) {m : ℝ}
    (hm : m ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ δ, ‖gnsVector ω (p.2 - (e : ℂ) • p.1 + (m * Complex.I) • p.1 - Y)‖ < ε := by
  have hA := (V.rotate e).isSelfAdjoint_generator
  set x := hA.resolventI hm (gnsVector ω Y) with hx
  have h1 := UnitaryFlow.mem_generator_graph_of_rotate e (hA.resolventI_mem_graph hm
    (gnsVector ω Y))
  rw [← hx, hV] at h1
  set y := gnsVector ω Y - (m * Complex.I) • x + (e : ℂ) • x with hy
  set r : ℝ := ε / (2 * (1 + |m| + |e|)) with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨q, hq, hqd⟩ := Metric.mem_closure_iff.1 h1 r hr0
  obtain ⟨p, hp, rfl⟩ := hq
  have hp1 : ‖x - gnsVector ω p.1‖ < r := by
    rw [← dist_eq_norm]
    exact (le_max_left _ _).trans_lt hqd
  have hp2 : ‖y - gnsVector ω p.2‖ < r := by
    rw [← dist_eq_norm]
    exact (le_max_right _ _).trans_lt hqd
  refine ⟨p, hp, ?_⟩
  have h2 : gnsVector ω (p.2 - (e : ℂ) • p.1 + (m * Complex.I) • p.1 - Y) =
      -(y - gnsVector ω p.2) + ((e : ℂ) - m * Complex.I) • (x - gnsVector ω p.1) := by
    simp only [map_sub, map_add, map_smul, hy]
    module
  have h3 : ‖(e : ℂ) - m * Complex.I‖ ≤ |m| + |e| := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, add_comm,
      Real.norm_eq_abs, Real.norm_eq_abs]
  rw [h2]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_neg, norm_smul]
  have h4 : ‖(e : ℂ) - m * Complex.I‖ * ‖x - gnsVector ω p.1‖ ≤ (|m| + |e|) * r :=
    mul_le_mul h3 hp1.le (norm_nonneg _) (by positivity)
  have h5 : r + (|m| + |e|) * r = ε / 2 := by
    rw [hr]
    field_simp
    ring
  linarith

/-- **The local operators** on the links of `ℤ^d`. -/
def localOperators (d : ℕ) (κ : Type*) :
    Submodule ℂ (ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ) :=
  Subalgebra.toSubmodule (⨆ B, (configNet (IntLink d) κ).region B)

theorem mem_localOperators {d : ℕ} {κ : Type*}
    {X : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ} :
    X ∈ localOperators d κ ↔ ∃ B, X ∈ (configNet (IntLink d) κ).region B := by
  classical
  have h : ((⨆ B, (configNet (IntLink d) κ).region B : Subalgebra ℂ _) : Set
      (ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ)) =
        ⋃ B, ((configNet (IntLink d) κ).region B : Set _) :=
    Subalgebra.coe_iSup_of_directed (configNet (IntLink d) κ).mono.directed_le
  rw [localOperators, Subalgebra.mem_toSubmodule, ← SetLike.mem_coe, h, Set.mem_iUnion]
  rfl

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {d : ℕ}
  (hb : IsLinkBasis μ hD hU T b ev o c) {a : ℝ} {β : ℂ} {ρ : ℝ}
  (hs : IsUniformStrongCoupling (Fintype.card n) d c a β ρ)

/-- **The vector `X Ω`** of a local operator `X` and a vector `Ω` of a finite lattice. -/
def localVector (o : κ) {V E : Type*} (η : E ↪ IntLink d) (Ω : ℓ²((V → Unit) × (E → κ), ℂ)) :
    localOperators d κ →ₗ[ℂ] ℓ²((V → Unit) × (E → κ), ℂ) where
  toFun X := latticeOperator o V η X.val Ω
  map_add' X Y := by
    simp only [latticeOperator, Submodule.coe_add, ContinuousLinearMap.comp_apply,
      _root_.add_apply, map_add]
  map_smul' r X := by
    simp only [latticeOperator, Submodule.coe_smul, ContinuousLinearMap.comp_apply,
      _root_.smul_apply, map_smul, RingHom.id_apply]

/-- **The scalar products of the local vectors** are expectation values, if the operators live on
links of the lattice. -/
theorem inner_localVector {V E : Type*} {η : E ↪ IntLink d} {Ω : ℓ²((V → Unit) × (E → κ), ℂ)}
    {X Y : localOperators d κ} {B : Finset (IntLink d)} (hB : ∀ t ∈ B, t ∈ Set.range η)
    (hX : X.val ∈ (configNet (IntLink d) κ).region B)
    (hY : Y.val ∈ (configNet (IntLink d) κ).region B) :
    ⟪localVector o η Ω X, localVector o η Ω Y⟫_ℂ = vacuumState o η Ω (star X.val * Y.val) := by
  rw [← (embedL2 (placeLinks o V η)).inner_map_map]
  change ⟪embedL2 (placeLinks o V η) (latticeOperator o V η X.val Ω),
    embedL2 (placeLinks o V η) (latticeOperator o V η Y.val Ω)⟫_ℂ = _
  rw [embedL2_latticeOperator hB hX, embedL2_latticeOperator hB hY, vacuumState,
    ContinuousLinearMap.star_eq_adjoint]
  exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

/-- **The local vectors are a core in infinite volume**: for a local operator `Y`, numbers `e` and
`m ≠ 0`, and `ε > 0` there is a local operator `O` such that `(H - e + i m) O Ω` is at a distance
less than `ε` from `Y Ω`. -/
private theorem IsLinkBasis.exists_localCommutator_near (Y : quasiLocalStarAlgebra (IntLink d) κ)
    (e : ℝ) {m : ℝ} (hm : m ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ hb.localCommutators d a β, ‖gnsVector (hb.infiniteVolumeFunctional hs)
      (p.2 - (e : ℂ) • p.1 + (m * Complex.I) • p.1 - Y)‖ < ε := by
  refine exists_near_of_closure (V := hb.vacuumFlow hs) ?_ Y e hm hε
  rw [← (hb.closure_infiniteVolumeHamiltonian hs).2,
    ← (hb.closure_infiniteVolumeHamiltonian hs).1.graph_closure_eq_closure_graph,
    IsLinkBasis.infiniteVolumeHamiltonian,
    (hb.isSymmetricRelation_localCommutators hs).graph_eq]

section Family

variable {I : Type*} {l : Filter I} {V E P : I → Type*} [∀ i, Fintype (P i)]
  [∀ i, DecidableEq (E i)] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (E i)]
  {Λ : ∀ i, Lattice (V i) (E i)} {plaq : ∀ i, P i → Σ x : V i, (Λ i).Path x x}
  {η : ∀ i, E i ↪ IntLink d} {E₀ : I → ℝ} {Ω : ∀ i, ℓ²((V i → Unit) × (E i → κ), ℂ)}
  {u : I → Fin d → ℤ} {L : I → ℕ} (h : ∀ i, AgreesOnBox (plaq i) (η i) (u i) (L i))
  (hlen : ∀ i p, (plaq i p).2.length ≤ 4)
  (hcard : ∀ i e, (Finset.univ.filter fun p ↦ e ∈ (plaq i p).2.links).card ≤ 2 * (d - 1))
  (hΩ : ∀ i, IsGroundVector (pureBasis b (V i) (E i))
    (pureHamiltonian T (Λ i) (fun _ ↦ a) (plaq i) fun _ ↦ β) (E₀ i) (Ω i))
  (hbox : ∀ y : Fin d → ℤ, ∀ m, ∀ᶠ i in l, InBox (u i) (L i) m y)

omit [∀ i, Fintype (P i)] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (E i)] in
include h hbox in
/-- A finite set of links lies in the interior of the boxes eventually. -/
theorem eventually_forall_mem_range (B : Finset (IntLink d)) :
    ∀ᶠ i in l, (∀ t ∈ B, InBox (u i) (L i) 1 t.1) ∧ ∀ t ∈ B, t ∈ Set.range (η i) := by
  have h1 : ∀ᶠ i in l, ∀ t ∈ B, InBox (u i) (L i) 1 t.1 :=
    B.eventually_all.2 fun t _ ↦ hbox t.1 1
  exact h1.mono fun i hi ↦ ⟨hi, fun t ht ↦ mem_range_of_inBox (h i) (hi t ht)⟩

include hb hs h hlen hcard hΩ hbox

/-- **The scalar products of the local vectors converge** to the values of the vacuum in infinite
volume. -/
theorem IsLinkBasis.tendsto_inner_localVector (X Y : localOperators d κ) :
    Tendsto (fun i ↦ ⟪localVector o (η i) (Ω i) X, localVector o (η i) (Ω i) Y⟫_ℂ) l
      (𝓝 (infiniteVolumeState T b o a β (star X.val * Y.val))) := by
  classical
  obtain ⟨B, hB⟩ := mem_localOperators.1 X.property
  obtain ⟨B', hB'⟩ := mem_localOperators.1 Y.property
  have hX := (configNet (IntLink d) κ).mono (Finset.subset_union_left (s₂ := B')) hB
  have hY := (configNet (IntLink d) κ).mono (Finset.subset_union_right (s₁ := B)) hB'
  have h1 := hb.tendsto_vacuumState hs h hlen hcard hΩ hbox
    (LocalNet.region_le_quasiLocal _ _ (mul_mem (star_mem_configNet hX) hY))
  exact h1.congr' ((eventually_forall_mem_range h hbox (B ∪ B')).mono fun i hi ↦
    (inner_localVector hi.2 hX hY).symm)

theorem IsLinkBasis.exists_tendsto_inner_localVector (X Y : localOperators d κ) :
    ∃ z : ℂ, Tendsto (fun i ↦ ⟪localVector o (η i) (Ω i) X, localVector o (η i) (Ω i) Y⟫_ℂ) l
      (𝓝 z) :=
  ⟨_, hb.tendsto_inner_localVector hs h hlen hcard hΩ hbox X Y⟩

/-- A local operator whose vector in infinite volume is shorter than `ε` has a short vector in all
large lattices. -/
private theorem IsLinkBasis.eventually_norm_localVector_le {Z : localOperators d κ}
    (X : quasiLocalStarAlgebra (IntLink d) κ) (hZX : Z.val = X.val) {ε : ℝ}
    (hX : ‖gnsVector (hb.infiniteVolumeFunctional hs) X‖ < ε) :
    ∀ᶠ i in l, ‖localVector o (η i) (Ω i) Z‖ ≤ ε := by
  have hε : 0 < ε := (norm_nonneg _).trans_lt hX
  have h2 := hb.tendsto_inner_localVector hs h hlen hcard hΩ hbox Z Z
  have h3 : infiniteVolumeState T b o a β (star Z.val * Z.val) =
      ((‖gnsVector (hb.infiniteVolumeFunctional hs) X‖ ^ 2 : ℝ) : ℂ) := by
    rw [hZX]
    exact apply_star_mul_self_eq (hb.infiniteVolumeFunctional hs) X
  rw [h3] at h2
  have h6 := h2.norm
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h6
  have h7 : ‖gnsVector (hb.infiniteVolumeFunctional hs) X‖ ^ 2 < ε ^ 2 :=
    pow_lt_pow_left₀ hX (norm_nonneg _) two_ne_zero
  filter_upwards [h6.eventually_le_const h7] with i hi
  rw [inner_self_eq_norm_sq_to_K, norm_pow] at hi
  have h8 : ‖(RCLike.ofReal ‖localVector o (η i) (Ω i) Z‖ : ℂ)‖ =
      ‖localVector o (η i) (Ω i) Z‖ := by simp
  rw [h8] at hi
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 hi

/-- The norms of the vectors of a local operator converge to the norm in infinite volume. -/
theorem IsLinkBasis.tendsto_norm_localVector {Z : localOperators d κ}
    (X : quasiLocalStarAlgebra (IntLink d) κ) (hZX : Z.val = X.val) :
    Tendsto (fun i ↦ ‖localVector o (η i) (Ω i) Z‖) l
      (𝓝 ‖gnsVector (hb.infiniteVolumeFunctional hs) X‖) := by
  have h2 := hb.tendsto_inner_localVector hs h hlen hcard hΩ hbox Z Z
  have h3 : infiniteVolumeState T b o a β (star Z.val * Z.val) =
      ((‖gnsVector (hb.infiniteVolumeFunctional hs) X‖ ^ 2 : ℝ) : ℂ) := by
    rw [hZX]
    exact apply_star_mul_self_eq (hb.infiniteVolumeFunctional hs) X
  rw [h3] at h2
  have h4 := ((Complex.continuous_re.tendsto _).comp h2).sqrt
  rw [Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)] at h4
  refine h4.congr fun i ↦ ?_
  rw [Function.comp_apply]
  exact (norm_eq_sqrt_re_inner (𝕜 := ℂ) (localVector o (η i) (Ω i) Z)).symm

/-- **The core in infinite volume and on the finite lattices.** For a local operator `Y` there are
local operators `O` and `C` such that `(H - e) O Ω = C Ω` in infinite volume and on all large
lattices, with `C Ω + i m O Ω` close to `Y Ω`. -/
theorem IsLinkBasis.exists_common_core {U : ∀ i, UnitaryFlow ℓ²((V i → Unit) × (E i → κ), ℂ)}
    (hUH : ∀ i, IsGeneratedBy (pureBasis b (V i) (E i)) (U i)
      (pureHamiltonian T (Λ i) (fun _ ↦ a) (plaq i) fun _ ↦ β)) (e : ℝ) {m : ℝ} (hm : m ≠ 0)
    (Y : localOperators d κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (O C : localOperators d κ) (x z : (hb.infiniteVolumeFunctional hs).GNS),
      (x, z) ∈ ((hb.vacuumFlow hs).rotate e).generator.graph ∧
      Tendsto (fun i ↦ ‖localVector o (η i) (Ω i) O‖) l (𝓝 ‖x‖) ∧
      Tendsto (fun i ↦ ‖localVector o (η i) (Ω i) C‖) l (𝓝 ‖z‖) ∧
      ∀ᶠ i in l, (localVector o (η i) (Ω i) O, localVector o (η i) (Ω i) C) ∈
          (((U i).rotate (E₀ i)).rotate e).generator.graph ∧
        ‖localVector o (η i) (Ω i) C + (m * Complex.I) • localVector o (η i) (Ω i) O -
          localVector o (η i) (Ω i) Y‖ ≤ ε := by
  classical
  obtain ⟨B₀, hB₀⟩ := mem_localOperators.1 Y.property
  let Y' : quasiLocalStarAlgebra (IntLink d) κ :=
    ⟨Y.val, LocalNet.region_le_quasiLocal _ _ hB₀⟩
  obtain ⟨p, hp, hZ⟩ := hb.exists_localCommutator_near hs Y' e hm hε
  have hp0 : hb.IsLocalCommutator a β p.1.val p.2.val := hp
  obtain ⟨B, hOB, K, hK, hC⟩ := hp0
  have hCB : p.2.val ∈ (configNet (IntLink d) κ).region (linksNear B) := by
    rw [hC]
    exact IsLocalCommutator.mem_region_linksNear hOB hK
  let O : localOperators d κ := ⟨p.1.val, mem_localOperators.2 ⟨B, hOB⟩⟩
  let C : localOperators d κ := ⟨p.2.val, mem_localOperators.2 ⟨_, hCB⟩⟩
  let Z' : localOperators d κ := C - (e : ℂ) • O + (m * Complex.I) • O - Y
  have h5 := hb.eventually_norm_localVector_le hs h hlen hcard hΩ hbox (Z := Z') _ rfl hZ
  refine ⟨O, C - (e : ℂ) • O, gnsVector (hb.infiniteVolumeFunctional hs) p.1,
    gnsVector (hb.infiniteVolumeFunctional hs) (p.2 - (e : ℂ) • p.1), ?_,
    hb.tendsto_norm_localVector hs h hlen hcard hΩ hbox p.1 rfl,
    hb.tendsto_norm_localVector hs h hlen hcard hΩ hbox (p.2 - (e : ℂ) • p.1) rfl, ?_⟩
  · rw [map_sub, map_smul]
    refine UnitaryFlow.mem_generator_graph_rotate e ?_
    refine (LinearPMap.le_graph_iff.2 (hb.infiniteVolumeHamiltonian_le_generator hs)) ?_
    rw [IsLinkBasis.infiniteVolumeHamiltonian,
      (hb.isSymmetricRelation_localCommutators hs).graph_eq]
    exact ⟨p, hp, rfl⟩
  · filter_upwards [h5, eventually_forall_mem_range h hbox B] with i k1 k2
    refine ⟨?_, ?_⟩
    · have hH := isDiagonalAddTerms_couplingHamiltonian (Λ := Λ i) (noMatterBasis (V i)) μ hD hU
        (noMatter (V i) D) (fun _ ↦ β) (plaq i) hb.haarInner_eq hb.casimir_eq fun _ ↦ a
      have h6 := (hb.isBoundedCommutator_latticeOperator (h i) k2.1 hOB hK).mem_generator_graph
        hH (hΩ i) (hUH i)
      rw [← hC] at h6
      have h7 := UnitaryFlow.mem_generator_graph_rotate e h6
      rw [map_sub, map_smul]
      exact h7
    · have h6 : localVector o (η i) (Ω i) (C - (e : ℂ) • O) +
          (m * Complex.I) • localVector o (η i) (Ω i) O - localVector o (η i) (Ω i) Y =
            localVector o (η i) (Ω i) Z' := by
        simp only [Z', map_sub, map_add, map_smul]
      rw [h6]
      exact k1

/-- **The local vectors are a common core** of the operators `H_i - E_i - e`. -/
theorem IsLinkBasis.isLocalCore {U : ∀ i, UnitaryFlow ℓ²((V i → Unit) × (E i → κ), ℂ)}
    (hUH : ∀ i, IsGeneratedBy (pureBasis b (V i) (E i)) (U i)
      (pureHamiltonian T (Λ i) (fun _ ↦ a) (plaq i) fun _ ↦ β)) (e : ℝ) {m : ℝ} (hm : m ≠ 0) :
    IsLocalCore l (fun i ↦ localVector o (η i) (Ω i))
      (fun i ↦ (((U i).rotate (E₀ i)).rotate e).generator) m := fun Y ε hε ↦ by
  obtain ⟨O, C, -, -, -, -, -, h1⟩ :=
    hb.exists_common_core hs h hlen hcard hΩ hbox hUH e hm Y hε
  exact ⟨O, C, h1⟩

/-- **Asymptotically local vectors in infinite volume.** If `y_i` and `y'_i = (H_i - E_i - e) y_i`
are asymptotically local, with `r ≤ ‖y_i‖` and `‖y'_i‖ ≤ s` for all large lattices, then the
Hamiltonian `H` of the infinite lattice has a vector `x` with `‖x‖ ≥ r - ε` and
`‖(H - e) x‖ ≤ s + ε`. -/
theorem IsLinkBasis.exists_mem_graph_of_isAsymptoticallyLocal [l.NeBot]
    {U : ∀ i, UnitaryFlow ℓ²((V i → Unit) × (E i → κ), ℂ)}
    (hUH : ∀ i, IsGeneratedBy (pureBasis b (V i) (E i)) (U i)
      (pureHamiltonian T (Λ i) (fun _ ↦ a) (plaq i) fun _ ↦ β)) (e : ℝ)
    {y y' : ∀ i, ℓ²((V i → Unit) × (E i → κ), ℂ)}
    (hy : IsAsymptoticallyLocal l (fun i ↦ localVector o (η i) (Ω i)) y)
    (hy' : IsAsymptoticallyLocal l (fun i ↦ localVector o (η i) (Ω i)) y')
    (hyy' : ∀ᶠ i in l, (y i, y' i) ∈ (((U i).rotate (E₀ i)).rotate e).generator.graph) {r s : ℝ}
    (hr : ∀ᶠ i in l, r ≤ ‖y i‖) (hs' : ∀ᶠ i in l, ‖y' i‖ ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ x z, (x, z) ∈ ((hb.vacuumFlow hs).rotate e).generator.graph ∧ r - ε ≤ ‖x‖ ∧
      ‖z‖ ≤ s + ε := by
  obtain ⟨Y, hY⟩ := (hy'.add (hy.smul (((1 : ℝ) : ℂ) * Complex.I))) (ε / 4) (by positivity)
  obtain ⟨O, C, x, z, h1, h2, h3, h4⟩ := hb.exists_common_core hs h hlen hcard hΩ hbox hUH e
    one_ne_zero Y (ε := ε / 4) (by positivity)
  have key : ∀ᶠ i in l, ‖localVector o (η i) (Ω i) O - y i‖ ≤ ε / 2 ∧
      ‖localVector o (η i) (Ω i) C - y' i‖ ≤ ε := by
    filter_upwards [hY, hyy', h4] with i k1 k2 k3
    have hA := (((U i).rotate (E₀ i)).rotate e).isSelfAdjoint_generator
    have k4 := Submodule.sub_mem _ k3.1 k2
    set u := localVector o (η i) (Ω i) O - y i with hu
    set w := localVector o (η i) (Ω i) C - y' i with hw
    have k5 : ‖w + (((1 : ℝ) : ℂ) * Complex.I) • u‖ ≤ ε / 2 := by
      have k6 : w + (((1 : ℝ) : ℂ) * Complex.I) • u =
          (localVector o (η i) (Ω i) C + (((1 : ℝ) : ℂ) * Complex.I) •
            localVector o (η i) (Ω i) O - localVector o (η i) (Ω i) Y) -
          (y' i + (((1 : ℝ) : ℂ) * Complex.I) • y i - localVector o (η i) (Ω i) Y) := by
        rw [hu, hw]
        module
      rw [k6]
      exact (norm_sub_le _ _).trans (by linarith [k3.2, k1])
    have k7 : ‖u‖ ≤ ε / 2 := by
      have k8 := hA.mul_norm_resolventI_le one_ne_zero (w + (((1 : ℝ) : ℂ) * Complex.I) • u)
      rw [hA.resolventI_apply_add one_ne_zero k4, abs_one, one_mul] at k8
      exact k8.trans k5
    refine ⟨k7, ?_⟩
    have k9 : w = (w + (((1 : ℝ) : ℂ) * Complex.I) • u) - (((1 : ℝ) : ℂ) * Complex.I) • u := by
      rw [add_sub_cancel_right]
    rw [k9]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul (((1 : ℝ) : ℂ) * Complex.I) u, norm_mul, Complex.norm_I, Complex.norm_real,
      norm_one, one_mul, one_mul]
    linarith
  refine ⟨x, z, h1, ge_of_tendsto h2 ?_, le_of_tendsto h3 ?_⟩
  · filter_upwards [key, hr] with i k1 k2
    have k3 := norm_sub_norm_le (y i) (localVector o (η i) (Ω i) O)
    rw [norm_sub_rev] at k3
    linarith [k1.1]
  · filter_upwards [key, hs'] with i k1 k2
    have k3 := norm_sub_norm_le (localVector o (η i) (Ω i) C) (y' i)
    linarith [k1.2]

end Family

end YangMills

end LGT

end
