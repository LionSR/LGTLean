/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GaugeInvariantVectors
import LGTLean.Models.YangMills.InfiniteVolumeDynamics
import LGTLean.Net.LocalCore

/-!
# The gauge-invariant sector of the infinite lattice

Let `ω` be the vacuum of the Yang–Mills Hamiltonian on `ℤ^d` at strong coupling, `Ω` its vector and
`V t = e^{-itH}` the unitary group in its Hilbert space. An operator is **gauge invariant** if it
commutes with the gauge transformations `U_g` for all `g : ℤ^d → G` that differ from the identity at
finitely many vertices (`LGT.YangMills.IsLinkBasis.gaugeInvariantOperators`). The
**gauge-invariant sector** is the closed span of the vectors `X Ω` for the gauge-invariant
quasi-local operators `X` (`LGT.YangMills.IsLinkBasis.gaugeInvariantSector`).

* The dynamics fixes the gauge transformations, `τ_t(U_g) = U_g`, for every coupling
  (`LGT.YangMills.IsLinkBasis.infiniteVolumeDynamics_latticeGauge`), so that `τ_t(X)` is gauge
  invariant if `X` is, and the sector is invariant under `V t`
  (`LGT.YangMills.IsLinkBasis.preserves_gaugeInvariantSector`).
* **The gap in the gauge-invariant sector** (for `d ≥ 2`): the restriction of `H` to the sector is
  self-adjoint, `0` is a simple eigenvalue with the eigenvector `Ω`, and the rest of the spectrum is
  in `[4 δ, ∞)`, where `δ` is the energy of an excited link in the bounds for finite lattices
  (`LGT.YangMills.IsLinkBasis.isGappedOperator_gaugeInvariantSector`). On the whole Hilbert space of
  `ω` the bound for the gap is `(4/5) c a`, less than the energy of one link: the vectors `X Ω` with
  `X` not gauge invariant belong to states with static charges. A gauge-invariant excitation has flux
  on a closed path, of at least four links.

*Method.* On a large box a gauge transformation of the open lattice is the restriction of one of
`ℤ^d` (`LGT.YangMills.IsLinkBasis.exists_latticeGauge_embedL2`): the links that leave the box are
without flux, and the gauge transformation fixes this state. Hence for a gauge-invariant quasi-local
`X` the part of `X Ω_L` in the lattice is a gauge-invariant vector of the lattice, exactly, and it
differs from `X Ω_L` by a vector that tends to zero. The gap `4 δ` of the finite lattices passes to
the limit through the correlation functions (`ManyBody.IsVacuumLimit.isGappedOperator_restrict`). No
average over the gauge group is needed.
-/

open Filter ManyBody MeasureTheory Topology
open scoped ComplexOrder TensorProduct Matrix InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

/-! ### Operators on the links of a finite lattice -/

/-- An operator on the links of a finite lattice is determined by its action on the vectors of the
lattice. -/
theorem eq_of_embedL2 {κ : Type*} {o : κ} {V E 𝔼 : Type*} {η : E ↪ 𝔼} {B : Finset 𝔼}
    (hB : ∀ t ∈ B, t ∈ Set.range η) {X Y : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hX : X ∈ (configNet 𝔼 κ).region B) (hY : Y ∈ (configNet 𝔼 κ).region B)
    (h : ∀ f, X (embedL2 (placeLinks o V η) f) = Y (embedL2 (placeLinks o V η) f)) : X = Y := by
  classical
  rw [mem_configNet_region_iff] at hX hY
  refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
  by_cases hxy : ∃ e ∉ B, x e ≠ y e
  · rw [hX.1 x y hxy, hY.1 x y hxy]
  push Not at hxy
  set y' := placeLinks o V η (fun _ ↦ (), fun e ↦ y (η e)) with hy'
  have h1 : ∀ e ∈ B, y e = y' e := fun t ht ↦ by
    obtain ⟨e, rfl⟩ := hB t ht
    exact (extend_apply (X := fun _ ↦ κ) (fun _ ↦ o) η (fun e ↦ y (η e)) e).symm
  have h2 : ∀ e ∈ B, x e = B.piecewise x y' e := fun e he ↦ by
    rw [Finset.piecewise_eq_of_mem _ _ _ he]
  have h3 : ∀ e ∉ B, B.piecewise x y' e = y' e := fun e he ↦
    Finset.piecewise_eq_of_notMem _ _ _ he
  rw [hX.2 x y _ y' h2 h1 hxy h3, hY.2 x y _ y' h2 h1 hxy h3, hy', ← embedL2_ketL2, h]

theorem norm_latticeOperator_apply_le {κ : Type*} {o : κ} {V E 𝔼 : Type*} {η : E ↪ 𝔼}
    (X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (f : ℓ²((V → Unit) × (E → κ), ℂ)) :
    ‖latticeOperator o V η X f‖ ≤ ‖X (embedL2 (placeLinks o V η) f)‖ := by
  rw [latticeOperator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [LinearIsometryEquiv.norm_map]
  exact LinearIsometry.norm_toContinuousLinearMap_le _

/-- Let the isometry `W` act on the range of the isometry `J` as `A`, `W J = J A`. For an operator
`X` that commutes with `W` and a vector `Ω` fixed by `A`, the vector `J* X J Ω` has the same inner
product with `A f` as with `f`. -/
private theorem inner_compression_of_commute {F L : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] (J : F →ₗᵢ[ℂ] L) (W : L →ₗᵢ[ℂ] L) {X : L →L[ℂ] L}
    (hX : ∀ x, W (X x) = X (W x)) {A : F → F} (hW : ∀ f, W (J f) = J (A f)) {Ω : F}
    (hΩ : A Ω = Ω) (f : F) :
    ⟪A f, (ContinuousLinearMap.adjoint J.toContinuousLinearMap ∘L X ∘L
        J.toContinuousLinearMap) Ω⟫_ℂ =
      ⟪f, (ContinuousLinearMap.adjoint J.toContinuousLinearMap ∘L X ∘L
        J.toContinuousLinearMap) Ω⟫_ℂ := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right]
  change ⟪J (A f), X (J Ω)⟫_ℂ = ⟪J f, X (J Ω)⟫_ℂ
  have h1 : W (X (J Ω)) = X (J Ω) := by rw [hX, hW, hΩ]
  rw [← hW]
  nth_rewrite 1 [← h1]
  exact W.inner_map_map _ _

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {d : ℕ}
  (hb : IsLinkBasis μ hD hU T b ev o c)

/-! ### Gauge transformations on a box -/

omit [IsProbabilityMeasure μ] in
/-- **Every gauge transformation of the open lattice on a box is one of `ℤ^d`** that differs from
the identity at finitely many vertices. -/
theorem IsLinkBasis.exists_latticeGauge_embedL2 [IsProbabilityMeasure μ]
    (hb : IsLinkBasis μ hD hU T b ev o c) (u : Fin d → ℤ) {L : ℕ} (h : (Fin d → Fin L) → G) :
    ∃ (F : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → G), (∀ y ∉ F, g y = 1) ∧
      ∀ f, hb.latticeGauge F g (embedL2 (placeLinks o (Fin d → Fin L) (openLinkEmb u L)) f) =
        embedL2 (placeLinks o (Fin d → Fin L) (openLinkEmb u L))
          (gaugeL2 b (hypercubicOpen L d) h f) := by
  classical
  let φ : (Fin d → Fin L) → Fin d → ℤ := fun x i ↦ u i + ((x i : ℕ) : ℤ)
  have hφ : Function.Injective φ := fun x x' hx ↦ funext fun i ↦ Fin.ext (by
    have h1 := congrFun hx i
    simp only [φ] at h1
    omega)
  refine ⟨Finset.univ.image φ, Function.extend φ h 1, fun y hy ↦ ?_, fun f ↦ ?_⟩
  · exact Function.extend_apply' _ _ _ fun ⟨x, hx⟩ ↦
      hy (Finset.mem_image.2 ⟨x, Finset.mem_univ _, hx⟩)
  refine hb.productIsometry_embedL2 (hb.basisInner_linkGauge _) (fun e ↦ ?_) (fun t _ ↦ .inr ?_)
    (fun e he ↦ absurd ?_ (notMem_of_notMem_adjacentLinks he).1) f
  · have h1 := coe_hypercubicOpenStep u e.val.1 e.property
    change ((gaugeLink D).leftRight (Function.extend φ h 1 (φ e.val.1),
      Function.extend φ h 1 (φ e.val.1 + Pi.single e.val.2 1)) : Module.End ℂ (Space D)) =
      ((gaugeLink D).leftRight (h e.val.1, h (hypercubicOpenStep e.val.1 e.val.2 e.property)) :
        Module.End ℂ (Space D))
    rw [← h1, hφ.extend_apply]
    change ((gaugeLink D).leftRight (_, Function.extend φ h 1 (φ _)) : Module.End ℂ (Space D)) = _
    rw [hφ.extend_apply]
  · obtain ⟨r, hr⟩ := hb.vacuum
    rw [hr]
    exact RepFunctions.ext fun _ ↦ rfl
  · exact Finset.mem_image.2 ⟨e.val.1, Finset.mem_univ _, rfl⟩

/-! ### The gauge-invariant operators and the dynamics, for every coupling -/

variable (d) in
/-- **The gauge-invariant quasi-local operators**: those that commute with every gauge
transformation of `ℤ^d` that differs from the identity at finitely many vertices. -/
def IsLinkBasis.gaugeInvariantOperators : Subalgebra ℂ (quasiLocalStarAlgebra (IntLink d) κ) :=
  (Subalgebra.centralizer ℂ {W | ∃ (F : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → G),
    (∀ y ∉ F, g y = 1) ∧ W = hb.latticeGauge F g}).comap
      (quasiLocalStarAlgebra (IntLink d) κ).subtype.toAlgHom

theorem IsLinkBasis.mem_gaugeInvariantOperators {X : quasiLocalStarAlgebra (IntLink d) κ} :
    X ∈ hb.gaugeInvariantOperators d ↔ ∀ (F : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → G),
      (∀ y ∉ F, g y = 1) → Commute (hb.latticeGauge F g) X.val := by
  rw [gaugeInvariantOperators, Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff]
  constructor
  · intro h F g hg
    exact h _ ⟨F, g, hg, rfl⟩
  · rintro h _ ⟨F, g, hg, rfl⟩
    exact h F g hg

/-- A gauge transformation as an element of the C*-algebra of the quasi-local operators. -/
def IsLinkBasis.quasiLocalGauge (F : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → G) :
    quasiLocalStarAlgebra (IntLink d) κ :=
  ⟨hb.latticeGauge F g, LocalNet.region_le_quasiLocal _ _ (hb.latticeGauge_mem F g)⟩

variable [DecidableEq ι] (hT : IsColourBasis T)
include hT

/-- The evolution of a large box fixes the gauge transformations. -/
private theorem IsLinkBasis.conj_regionFlow_latticeGauge (a : ℝ) (β : ℂ) (t : ℝ)
    {F : Finset (Fin d → ℤ)} {g : (Fin d → ℤ) → G} {u : Fin d → ℤ} {L : ℕ} {h : (Fin d → Fin L) → G}
    (hF : ∀ t ∈ adjacentLinks F, t ∈ Set.range (openLinkEmb u L))
    (key : ∀ f, hb.latticeGauge F g (embedL2 (placeLinks o (Fin d → Fin L) (openLinkEmb u L)) f) =
      embedL2 (placeLinks o (Fin d → Fin L) (openLinkEmb u L))
        (gaugeL2 b (hypercubicOpen L d) h f)) :
    (hb.regionFlow d a β (boxLinks u L)).conj t (hb.latticeGauge F g) = hb.latticeGauge F g := by
  classical
  have hp := hb.isDecayingPotential (d := d) β
  obtain ⟨U, hUH, -⟩ := (isDiagonalAddTerms_couplingHamiltonian
    (Λ := hypercubicOpen L d) (noMatterBasis (Fin d → Fin L)) μ hD hU
    (noMatter (Fin d → Fin L) D) (fun _ ↦ β) (hypercubicOpenSquares L d)
    hb.haarInner_eq hb.casimir_eq fun _ ↦ a).existsUnique_isGeneratedBy
  have hFΛ : adjacentLinks F ⊆ boxLinks u L := fun t ht ↦ mem_boxLinks.2 (hF t ht)
  refine eq_of_embedL2 (o := o) (V := Fin d → Fin L) (η := openLinkEmb u L)
    (fun t ht ↦ mem_boxLinks.1 ht)
    (conj_onSiteFlow_mem_region _ hp.star_eq hp.isLocal hFΛ (hb.latticeGauge_mem F g) t)
    ((configNet (IntLink d) κ).mono hFΛ (hb.latticeGauge_mem F g)) fun f ↦ ?_
  rw [UnitaryFlow.conj_apply, ← hb.embedL2_flow hUH, key, ← hb.embedL2_flow hUH,
    hb.gaugeL2_flow hT hUH, UnitaryFlow.neg_apply_apply, key]

/-- **The dynamics of the infinite lattice fixes the gauge transformations**, `τ_t(U_g) = U_g`, for
every coupling. -/
theorem IsLinkBasis.infiniteVolumeDynamics_latticeGauge (a : ℝ) (β : ℂ) (t : ℝ)
    {F : Finset (Fin d → ℤ)} {g : (Fin d → ℤ) → G} (hg : ∀ y ∉ F, g y = 1) :
    hb.infiniteVolumeDynamics d a β t (hb.quasiLocalGauge F g) = hb.quasiLocalGauge F g := by
  refine Subtype.ext (tendsto_nhds_unique
    ((hb.tendsto_infiniteVolumeDynamics a β t _).comp tendsto_boxLinks)
    (tendsto_const_nhds.congr' ?_))
  filter_upwards [eventually_linkGauge_openLinkEmb (D := D) hg] with L ⟨h1, h2, h3⟩
  exact (hb.conj_regionFlow_latticeGauge hT a β t h2 fun f ↦
    hb.productIsometry_embedL2 (Λ := hypercubicOpen (2 * L + 1) d)
      (g := fun x ↦ g fun i ↦ -(L : ℤ) + ((x i : ℕ) : ℤ)) (hb.basisInner_linkGauge g) h1
      (fun t ht ↦ .inl (h2 t ht)) h3 f).symm

/-- **The evolution of a gauge-invariant operator is gauge invariant**, for every coupling. -/
theorem IsLinkBasis.infiniteVolumeDynamics_mem_gaugeInvariantOperators (a : ℝ) (β : ℂ) (t : ℝ)
    {X : quasiLocalStarAlgebra (IntLink d) κ} (hX : X ∈ hb.gaugeInvariantOperators d) :
    hb.infiniteVolumeDynamics d a β t X ∈ hb.gaugeInvariantOperators d := by
  rw [mem_gaugeInvariantOperators] at hX ⊢
  intro F g hg
  have h1 : hb.quasiLocalGauge F g * X = X * hb.quasiLocalGauge F g :=
    Subtype.ext (hX F g hg).eq
  have h2 := congrArg (hb.infiniteVolumeDynamics d a β t) h1
  rw [map_mul, map_mul, hb.infiniteVolumeDynamics_latticeGauge hT a β t hg] at h2
  exact congrArg Subtype.val h2

/-! ### The sector at strong coupling -/

section StrongCoupling

variable {a : ℝ} {β : ℂ} {ρ : ℝ} (hs : IsUniformStrongCoupling (Fintype.card n) d c a β ρ)

-- the instances of the Hilbert space of the vacuum do not depend on the functional
attribute [local irreducible] IsLinkBasis.infiniteVolumeFunctional

omit hT [DecidableEq ι] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
/-- A shortcut for the Hilbert space of the vacuum. -/
instance : NormedAddCommGroup (hb.infiniteVolumeFunctional hs).GNS := inferInstance

omit hT [DecidableEq ι] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
/-- A shortcut for the Hilbert space of the vacuum. -/
instance : InnerProductSpace ℂ (hb.infiniteVolumeFunctional hs).GNS := inferInstance

omit hT [DecidableEq ι] in
/-- **The gauge-invariant sector**: the closed span of the vectors `X Ω` for the gauge-invariant
quasi-local operators `X`. -/
abbrev IsLinkBasis.gaugeInvariantSector : Submodule ℂ (hb.infiniteVolumeFunctional hs).GNS :=
  gnsSector (hb.infiniteVolumeFunctional hs) (hb.gaugeInvariantOperators d).toSubmodule

/-- **The gauge-invariant sector is invariant under the dynamics.** -/
theorem IsLinkBasis.preserves_gaugeInvariantSector :
    (hb.vacuumFlow hs).Preserves (hb.gaugeInvariantSector hs) := by
  have h1 : ∀ t, ∀ X ∈ (hb.gaugeInvariantOperators d).toSubmodule,
      (hb.infiniteVolumeDynamics d a β t).toAlgHom.toLinearMap X ∈
        (hb.gaugeInvariantOperators d).toSubmodule := fun t X hX ↦
    hb.infiniteVolumeDynamics_mem_gaugeInvariantOperators hT a β t hX
  have h2 := (hb.isStateFlow_infiniteVolumeDynamics hs).preserves_gnsSector h1
  exact h2

/-- **The unitary group of the infinite lattice in the gauge-invariant sector.** -/
def IsLinkBasis.gaugeInvariantFlow : UnitaryFlow (hb.gaugeInvariantSector hs) :=
  UnitaryFlow.restrict (hb.preserves_gaugeInvariantSector hT hs)

omit hT [DecidableEq ι] in
/-- For a gauge-invariant operator `X` and a gauge-invariant vector `Ω` of a box, the part of `X Ω`
in the lattice is a gauge-invariant vector. -/
theorem IsLinkBasis.latticeOperator_mem_gaugeFixedL2 (u : Fin d → ℤ) {L : ℕ}
    {X : quasiLocalStarAlgebra (IntLink d) κ} (hX : X ∈ hb.gaugeInvariantOperators d)
    {Ω : ℓ²(((Fin d → Fin L) → Unit) × (HypercubicOpenLink L d → κ), ℂ)}
    (hΩ : Ω ∈ gaugeFixedL2 b (hypercubicOpen L d)) :
    latticeOperator o (Fin d → Fin L) (openLinkEmb u L) X.val Ω ∈
      gaugeFixedL2 b (hypercubicOpen L d) := by
  refine hb.mem_gaugeFixedL2_of_inner fun h f ↦ ?_
  obtain ⟨F, g, hg, hW⟩ := hb.exists_latticeGauge_embedL2 u h
  exact inner_compression_of_commute (embedL2 (placeLinks o (Fin d → Fin L) (openLinkEmb u L)))
    (productIsometry (adjacentLinks F) (hb.basisInner_linkGauge g))
    (fun x ↦ DFunLike.congr_fun (hb.mem_gaugeInvariantOperators.1 hX F g hg).eq x) hW
    (mem_gaugeFixedL2.1 hΩ h) f

omit hT [DecidableEq ι] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
/-- The part of `X Ω_L` outside the box `[-L, L]^d` tends to zero for a quasi-local operator. -/
theorem tendsto_embedL2_latticeOperator_sub (X : quasiLocalStarAlgebra (IntLink d) κ)
    {Ω : ∀ L : ℕ, ℓ²(((Fin d → Fin (2 * L + 1)) → Unit) ×
      (HypercubicOpenLink (2 * L + 1) d → κ), ℂ)} (hΩ : ∀ L, ‖Ω L‖ = 1) :
    Tendsto (fun L : ℕ ↦ embedL2 (placeLinks o (Fin d → Fin (2 * L + 1))
        (openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1)))
          (latticeOperator o (Fin d → Fin (2 * L + 1))
            (openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1)) X.val (Ω L)) -
      X.val (embedL2 (placeLinks o (Fin d → Fin (2 * L + 1))
        (openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1))) (Ω L))) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop'.2 fun ε hε ↦ ?_
  have hX := X.property
  change X.val ∈ (configNet (IntLink d) κ).quasiLocal at hX
  rw [← SetLike.mem_coe, LocalNet.coe_quasiLocal] at hX
  obtain ⟨Y, hY, hXY⟩ := Metric.mem_closure_iff.1 hX (ε / 2) (by positivity)
  obtain ⟨B, hB⟩ := Set.mem_iUnion.1 hY
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_inBox B 1)
  refine ⟨N, fun L hL ↦ ?_⟩
  have hbox := agreesOnBox_hypercubicOpen (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1)
  have hYJ := embedL2_latticeOperator (o := o) (V := Fin d → Fin (2 * L + 1))
    (fun t ht ↦ mem_range_of_inBox hbox (hN L hL.le t ht)) hB (Ω L)
  set J := embedL2 (placeLinks o (Fin d → Fin (2 * L + 1))
    (openLinkEmb (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1))) with hJ
  have h1 : ‖(X.val - Y) (J (Ω L))‖ ≤ ‖X.val - Y‖ := by
    have h2 := (X.val - Y).le_opNorm (J (Ω L))
    rwa [J.norm_map, hΩ, mul_one] at h2
  have h2 : latticeOperator o (Fin d → Fin (2 * L + 1))
      (openLinkEmb (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1)) X.val (Ω L) =
      latticeOperator o (Fin d → Fin (2 * L + 1))
        (openLinkEmb (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1)) (X.val - Y) (Ω L) +
      latticeOperator o (Fin d → Fin (2 * L + 1))
        (openLinkEmb (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1)) Y (Ω L) := by
    simp only [latticeOperator, ContinuousLinearMap.comp_apply, _root_.sub_apply, map_sub,
      sub_add_cancel]
  have h3 : X.val (J (Ω L)) = (X.val - Y) (J (Ω L)) + Y (J (Ω L)) := by
    rw [_root_.sub_apply, sub_add_cancel]
  rw [dist_zero_right, h2, h3, map_add, hYJ, add_sub_add_right_eq_sub]
  rw [dist_eq_norm] at hXY
  refine (norm_sub_le _ _).trans_lt ?_
  rw [J.norm_map]
  have h4 := norm_latticeOperator_apply_le (o := o) (V := Fin d → Fin (2 * L + 1))
    (η := openLinkEmb (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1)) (X.val - Y) (Ω L)
  rw [← hJ] at h4
  linarith

/-- **The gap in the gauge-invariant sector of the infinite lattice at strong coupling**, for
`d ≥ 2`. The Hamiltonian `H` of the infinite lattice, restricted to the gauge-invariant sector, is
self-adjoint; `0` is a simple eigenvalue, with the eigenvector `Ω`; and the rest of its spectrum is
in `[4 δ, ∞)`, where `δ` is the energy of an excited link, as for the gauge-invariant states of the
finite lattices of girth four. -/
theorem IsLinkBasis.isGappedOperator_gaugeInvariantSector [μ.IsOpenPosMeasure] (hd : 2 ≤ d)
    (hc : HasLinkGap T c) :
    IsGappedOperator (hb.gaugeInvariantFlow hT hs).generator 0
      (4 * linkGap (a * c) (2 * ‖β‖ * Fintype.card n) 4 (2 * (d - 1))) := by
  classical
  obtain ⟨E₀, Ω, U, hΩ, hUH, h, h1⟩ := hb.exists_isVacuumLimit_boxes hs
  have hstrong : 160 * Real.exp 1 * Fintype.card n * (d - 1 : ℕ) * ‖β‖ ≤ c * a :=
    hs.le.trans (mul_le_of_le_one_left (mul_pos hc.pos hs.electric_pos).le hs.lt_one.le)
  have hsc := fun L : ℕ ↦ isStrongCoupling_const (hypercubicOpen (2 * L + 1) d) (Fintype.card n)
    hc.pos length_hypercubicOpenSquares_le card_filter_mem_links_hypercubicOpenSquares_le
    hs.electric_pos hstrong
  have hfix : ∀ L, Ω L ∈ gaugeFixedL2 b (hypercubicOpen (2 * L + 1) d) := fun L ↦
    hb.gaugeL2_groundVector hT hc.pos hs.pos hs.lt_one (hs.isStrongCoupling
      length_hypercubicOpenSquares_le card_filter_mem_links_hypercubicOpenSquares_le) (hΩ L)
  have hJN : ∀ (L : ℕ) t f, embedL2 (placeLinks o (Fin d → Fin (2 * L + 1))
      (openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1))) ((U L).rotate (E₀ L) t f) =
      ((hb.regionFlow d a β (boxLinks (fun _ ↦ -(L : ℤ)) (2 * L + 1))).rotate (E₀ L)) t
        (embedL2 (placeLinks o (Fin d → Fin (2 * L + 1))
          (openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1))) f) := fun L t f ↦ by
    rw [UnitaryFlow.rotate_apply, UnitaryFlow.rotate_apply, map_smul, ← hb.embedL2_flow (hUH L)]
  have hδ := hb.isSymmetricRelation_localCommutators hs
  refine h.isGappedOperator_gnsSector hδ (fun p hp ↦ (h1 p hp).mono fun _ hL ↦ hL.1)
    hb.one_zero_mem_localCommutators (mul_pos four_pos (hsc 0).linkGap_pos)
    (hb.gaugeInvariantOperators d).one_mem
    (hb.preserves_gaugeInvariantSector hT hs) fun X hX ↦ ?_
  refine ⟨_, tendsto_embedL2_latticeOperator_sub X fun L ↦ (hΩ L).norm_eq_one, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hg : (hypercubicOpen (2 * L + 1) d).girth = 4 := girth_hypercubicOpen (by omega) hd
  have h2 := hb.im_gapIntegral_nonpos hT hc (hsc L) (by rw [hg]; norm_num) (hΩ L) (hfix L) (hUH L)
    (hb.latticeOperator_mem_gaugeFixedL2 (fun _ ↦ -(L : ℤ)) hX (hfix L))
  rwa [← UnitaryFlow.gapIntegral_map (hJN L), map_sub, map_smul, hg, Nat.cast_ofNat, mul_comm _ 4,
    ← LinearIsometry.inner_map_map (embedL2 (placeLinks o (Fin d → Fin (2 * L + 1))
      (openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1))))] at h2

end StrongCoupling

end YangMills

end LGT

end
