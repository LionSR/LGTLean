/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.InfiniteVolumeTheory
import LGTLean.Models.YangMills.QuasiLocalBasisChange

/-!
# The theory on `ℤ^d` does not depend on the basis of a link

The operators of the Kogut–Susskind theory on `ℤ^d` are written on the square-summable functions of
the configurations by an orthonormal eigenbasis of the electric energy of a link
(`LGT.YangMills.IsLinkBasis`). Such a basis is not unique: the eigenvalues are degenerate. For two
bases, indexed by `κ` and `κ'`, there is an isomorphism `Θ` of the C*-algebras of the quasi-local
operators (`LGT.YangMills.IsLinkBasis.basisChange`), such that

* `Θ` maps the operators on a finite set of links onto the operators on the same set, and `Θ(X)` is
  the same operator as `X` on the states of every box, the elements of `⨂_e 𝒪(G)`
  (`LGT.YangMills.IsLinkBasis.basisChange_apply_toL2`);
* `Θ` maps the gauge transformations to the gauge transformations
  (`LGT.YangMills.IsLinkBasis.basisChange_quasiLocalGauge`), so that it maps the gauge-invariant
  operators onto the gauge-invariant operators;
* `Θ ∘ τ_t = τ'_t ∘ Θ` for the dynamics, for every coupling
  (`LGT.YangMills.IsLinkBasis.basisChange_dynamics`);
* `ω' ∘ Θ = ω` for the vacua in infinite volume
  (`LGT.YangMills.IsLinkBasis.basisChange_vacuum`).

`LGT.YangMills.IsLinkBasis.exists_quasiLocalEquiv` states together that `Θ` preserves the operators
on every finite set of links, the gauge transformations, the dynamics and the vacuum. The Hilbert
space, the unitary group and the Hamiltonian are determined by the algebra, the vacuum and the
dynamics: `X Ω ↦ Θ(X) Ω'` extends to a unitary that intertwines the unitary groups, hence the
self-adjoint Hamiltonians, and maps the gauge-invariant sector onto the gauge-invariant sector. This
last consequence is not stated in Lean.

*Method.* On a box the change of the basis is a unitary `W`, and `W J f = J' C f`, where `J` embeds
the states of the open lattice, and `C` is the identity on the algebraic states written in the two
bases. Every operator on the links of a box is determined by its action on the vectors `J f`.
-/

open Filter ManyBody MeasureTheory Topology
open scoped ComplexOrder TensorProduct Matrix InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ κ' : Type*} {b : Module.Basis κ ℂ (Space D)} {b' : Module.Basis κ' ℂ (Space D)}

/-- The coefficients of a basis vector of the lattice in another basis. -/
theorem repr_pureBasis_pureBasis {V E : Type*} [Fintype V] [Fintype E]
    (q : (V → Unit) × (E → κ)) (p : (V → Unit) × (E → κ')) :
    (pureBasis b' V E).repr (pureBasis b V E q) p = ∏ e, b'.repr (b (q.2 e)) (p.2 e) := by
  obtain ⟨q1, q2⟩ := q
  obtain ⟨p1, p2⟩ := p
  obtain rfl : q1 = fun _ ↦ () := rfl
  obtain rfl : p1 = fun _ ↦ () := rfl
  have h1 : pureBasis b V E (fun _ ↦ (), q2) = Basis.piTensorProduct (noMatterBasis V) (fun _ ↦ ())
      ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ fun e ↦ b (q2 e) := by
    rw [pureBasis, productBasis_apply, ← Basis.piTensorProduct_apply (noMatterBasis V)]
  rw [h1, pureBasis, productBasis, Module.Basis.tensorProduct_repr_tmul_apply,
    Module.Basis.repr_self, Basis.piTensorProduct_repr_tprod_apply, smul_eq_mul,
    Finsupp.single_eq_same, mul_one]

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  {ev : κ → ℝ} {o : κ} {ev' : κ' → ℝ} {o' : κ'} {c c' : ℝ} {d : ℕ}
  (hb : IsLinkBasis μ hD hU T b ev o c) (hb' : IsLinkBasis μ hD hU T b' ev' o' c')

include hb hb' in
theorem IsLinkBasis.basisInner_eq (f f' : Space D) : basisInner b f f' = basisInner b' f f' := by
  rw [← hb.haarInner_eq, hb'.haarInner_eq]

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- Two bases have a bijection of the indices that preserves the vacuum. -/
theorem exists_equiv_vacuum (b : Module.Basis κ ℂ (Space D)) (b' : Module.Basis κ' ℂ (Space D))
    (o : κ) (o' : κ') : ∃ σ : κ ≃ κ', σ o = o' := by
  classical
  exact ⟨(b.indexEquiv b').trans (Equiv.swap (b.indexEquiv b' o) o'), Equiv.swap_apply_left _ _⟩

/-! ### Finite lattices -/

section Finite

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {a : E → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}

include hb hb' in
omit [DecidableEq V] [DecidableEq E] in
/-- The states of a lattice, written in two bases. -/
theorem IsLinkBasis.exists_changeL2 (V E : Type*) [Fintype V] [Fintype E] :
    ∃ C : ℓ²((V → Unit) × (E → κ), ℂ) →ₗᵢ[ℂ] ℓ²((V → Unit) × (E → κ'), ℂ),
      ∀ x, C (toL2 (pureBasis b V E) x) = toL2 (pureBasis b' V E) x := by
  classical
  have h1 : ∀ x, ‖toL2 (pureBasis b' V E) x‖ = ‖toL2 (pureBasis b V E) x‖ := fun x ↦ by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_toL2, inner_toL2,
      pureBasis, pureBasis, ← latticeInner_eq_basisInner (noMatterBasis V) μ hD hU hb.haarInner_eq,
      ← latticeInner_eq_basisInner (noMatterBasis V) μ hD hU hb'.haarInner_eq]
  have h2 := fun x ↦ LinearMap.extendOfNorm_eq (f := toL2 (pureBasis b' V E))
    (denseRange_toL2 (pureBasis b V E)) ⟨1, fun x ↦ ((h1 x).trans (one_mul _).symm).le⟩ x
  refine ⟨⟨((toL2 (pureBasis b' V E)).extendOfNorm
    (toL2 (pureBasis b V E))).toLinearMap, fun f ↦ ?_⟩, h2⟩
  exact (denseRange_toL2 (pureBasis b V E)).induction_on
    (p := fun f ↦ ‖(toL2 (pureBasis b' V E)).extendOfNorm (toL2 (pureBasis b V E)) f‖ = ‖f‖) f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ by rw [h2, h1]

variable {C : ℓ²((V → Unit) × (E → κ), ℂ) →ₗᵢ[ℂ] ℓ²((V → Unit) × (E → κ'), ℂ)}
  (hC : ∀ x, C (toL2 (pureBasis b V E) x) = toL2 (pureBasis b' V E) x)
include hC

omit [DecidableEq V] [DecidableEq E] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
/-- The states in the first basis exhaust the states in the second one. -/
theorem denseRange_changeL2 : DenseRange C := fun f ↦
  closure_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, hC x⟩) (denseRange_toL2 (pureBasis b' V E) f)

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [DecidableEq V] [DecidableEq E] in
/-- **The change of the basis on the links of a lattice**: `W J = J' C`. -/
theorem siteBasisChange_embedL2 {𝔼 : Type*} {η : E ↪ 𝔼}
    (h : ∀ f f', basisInner b f f' = basisInner b' f f') {σ : κ ≃ κ'} (hσ : σ o = o')
    (f : ℓ²((V → Unit) × (E → κ), ℂ)) :
    siteBasisChange h σ (Finset.univ.map η) (embedL2 (placeLinks o V η) f) =
      embedL2 (placeLinks o' V η) (C f) := by
  classical
  set W := siteBasisChange h σ (Finset.univ.map η) with hW
  have hB : ∀ t, t ∉ Finset.univ.map η ↔ t ∉ Set.range η := fun t ↦ by simp
  have hp : ∀ (p : (V → Unit) × (E → κ)) e, placeLinks o V η p (η e) = p.2 e := fun p e ↦
    extend_apply (X := fun _ ↦ κ) (fun _ ↦ o) η p.2 e
  have hp' : ∀ (p : (V → Unit) × (E → κ)) t, t ∉ Set.range η → placeLinks o V η p t = o :=
    fun p t ht ↦ extend_of_notMem (X := fun _ ↦ κ) (fun _ ↦ o) η p.2 fun f hf ↦ ht ⟨f, hf⟩
  have hq : ∀ (p : (V → Unit) × (E → κ')) e, placeLinks o' V η p (η e) = p.2 e := fun p e ↦
    extend_apply (X := fun _ ↦ κ') (fun _ ↦ o') η p.2 e
  have hq' : ∀ (p : (V → Unit) × (E → κ')) t, t ∉ Set.range η → placeLinks o' V η p t = o' :=
    fun p t ht ↦ extend_of_notMem (X := fun _ ↦ κ') (fun _ ↦ o') η p.2 fun f hf ↦ ht ⟨f, hf⟩
  have key : ∀ q, W (embedL2 (placeLinks o V η) (ketL2 q)) =
      embedL2 (placeLinks o' V η) (C (ketL2 q)) := fun q ↦ by
    have h1 : ketL2 q = toL2 (pureBasis b V E) (pureBasis b V E q) := by
      ext p
      rw [toL2_apply, Module.Basis.repr_self, ketL2_apply]
      by_cases hpq : p = q
      · rw [hpq, Finsupp.single_eq_same, ite_eq_left rfl]
      · rw [Finsupp.single_eq_of_ne hpq, ite_eq_right hpq]
    rw [h1, hC, ← h1, embedL2_ketL2]
    ext z
    rw [hW, siteBasisChange_ketL2_apply]
    by_cases hz : ∃ p, placeLinks o' V η p = z
    · obtain ⟨p, rfl⟩ := hz
      rw [embedL2_apply_map, toL2_apply, repr_pureBasis_pureBasis, ite_eq_left fun t ht ↦ ?_,
        Finset.prod_map]
      · exact Finset.prod_congr rfl fun e _ ↦ by rw [hp, hq]
      · rw [hp' q t ((hB t).1 ht), hq' p t ((hB t).1 ht), hσ]
    · rw [embedL2_apply_of_notMem _ _ fun p hp ↦ hz ⟨p, hp⟩]
      refine ite_eq_right_iff.2 fun h2 ↦ absurd
        ⟨(fun _ ↦ (), fun e ↦ z (η e)), funext fun t ↦ ?_⟩ hz
      by_cases ht : t ∈ Set.range η
      · obtain ⟨e, rfl⟩ := ht
        exact hq _ e
      · rw [hq' _ t ht, h2 t ((hB t).2 ht), hp' q t ht, hσ]
  exact DFunLike.congr_fun (ext_ketL2
    (S := (W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ') ∘L
      (embedL2 (placeLinks o V η)).toContinuousLinearMap)
    (T := (embedL2 (placeLinks o' V η)).toContinuousLinearMap ∘L C.toContinuousLinearMap) key) f

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- The Hamiltonians in the two bases have the same ground vectors. -/
theorem isGroundVector_changeL2 {E₀ : ℝ}
    {Ω : ℓ²((V → Unit) × (E → κ), ℂ)}
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ a plaq β) E₀ Ω) :
    IsGroundVector (pureBasis b' V E) (pureHamiltonian T Λ a plaq β) E₀ (C Ω) where
  norm_eq_one := by rw [C.norm_map, hΩ.norm_eq_one]
  mem_closure := by
    rw [← map_smul]
    refine map_mem_closure (f := Prod.map C C) (C.continuous.prodMap C.continuous) hΩ.mem_closure ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨x, Prod.ext (hC _).symm (hC _).symm⟩
  le := fun x ↦ by
    have h1 := hΩ.le x
    rwa [← hC, C.norm_map, ← inner_toL2, ← hC, ← hC, C.inner_map_map, inner_toL2]

/-- The Hamiltonians in the two bases have the same evolution. -/
theorem IsLinkBasis.change_flow
    (hb : IsLinkBasis μ hD hU T b ev o c) {U : UnitaryFlow ℓ²((V → Unit) × (E → κ), ℂ)}
    {U' : UnitaryFlow ℓ²((V → Unit) × (E → κ'), ℂ)}
    (hUH : IsGeneratedBy (pureBasis b V E) U (pureHamiltonian T Λ a plaq β))
    (hUH' : IsGeneratedBy (pureBasis b' V E) U' (pureHamiltonian T Λ a plaq β)) (t : ℝ)
    (f : ℓ²((V → Unit) × (E → κ), ℂ)) : C (U t f) = U' t (C f) := by
  have hH := isDiagonalAddTerms_couplingHamiltonian (Λ := Λ) (noMatterBasis V) μ hD hU
    (noMatter V D) β plaq hb.haarInner_eq hb.casimir_eq a
  refine UnitaryFlow.map_flow_of_mem_graph (A := C.toContinuousLinearMap)
    (fun x y hxy ↦ hUH'.mem_generator_graph ?_) t f
  refine map_mem_closure (f := Prod.map C C) (C.continuous.prodMap C.continuous)
    (hH.mem_closure_of_mem_generator hUH hxy) ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨x, Prod.ext (hC _).symm (hC _).symm⟩

/-- The gauge transformations in the two bases are the same. -/
theorem IsLinkBasis.change_gaugeL2 [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hb' : IsLinkBasis μ hD hU T b' ev' o' c') (g : V → G)
    (f : ℓ²((V → Unit) × (E → κ), ℂ)) : C (gaugeL2 b Λ g f) = gaugeL2 b' Λ g (C f) :=
  (denseRange_toL2 (pureBasis b V E)).induction_on
    (p := fun f ↦ C (gaugeL2 b Λ g f) = gaugeL2 b' Λ g (C f)) f
    (isClosed_eq (C.continuous.comp (gaugeL2 b Λ g).continuous)
      ((gaugeL2 b' Λ g).continuous.comp C.continuous)) fun x ↦ by
      rw [hb.gaugeL2_toL2, hC, hC, hb'.gaugeL2_toL2]

end Finite

/-! ### The infinite lattice -/

variable {σ : κ ≃ κ'} (hσ : σ o = o')

/-- **The isomorphism of the algebras of the quasi-local operators** written in two bases. -/
def IsLinkBasis.basisChange (σ : κ ≃ κ') :
    quasiLocalStarAlgebra (IntLink d) κ ≃⋆ₐ[ℂ] quasiLocalStarAlgebra (IntLink d) κ' :=
  quasiLocalBasisChange (hb.basisInner_eq hb') σ

include hσ

/-- **`Θ(X)` is the same operator as `X` on the vectors of a box.** -/
theorem IsLinkBasis.basisChange_eq_iff {u : Fin d → ℤ} {L : ℕ}
    {C : ℓ²(((Fin d → Fin L) → Unit) × (HypercubicOpenLink L d → κ), ℂ) →ₗᵢ[ℂ]
      ℓ²(((Fin d → Fin L) → Unit) × (HypercubicOpenLink L d → κ'), ℂ)}
    (hC : ∀ x, C (toL2 (pureBasis b (Fin d → Fin L) (HypercubicOpenLink L d)) x) =
      toL2 (pureBasis b' (Fin d → Fin L) (HypercubicOpenLink L d)) x)
    {X : quasiLocalStarAlgebra (IntLink d) κ} {Y : quasiLocalStarAlgebra (IntLink d) κ'}
    (hX : X.val ∈ (configNet (IntLink d) κ).region (boxLinks u L))
    (hY : Y.val ∈ (configNet (IntLink d) κ').region (boxLinks u L)) :
    hb.basisChange hb' σ X = Y ↔
      ∀ f, siteBasisChange (hb.basisInner_eq hb') σ (boxLinks u L)
          (X.val (embedL2 (placeLinks o (Fin d → Fin L) (openLinkEmb u L)) f)) =
        Y.val (embedL2 (placeLinks o' (Fin d → Fin L) (openLinkEmb u L)) (C f)) := by
  classical
  have hW := siteBasisChange_embedL2 (o := o) (o' := o') hC (η := openLinkEmb (d := d) u L)
    (hb.basisInner_eq hb') hσ
  have h1 : ∀ f, (hb.basisChange hb' σ X).val
      (embedL2 (placeLinks o' (Fin d → Fin L) (openLinkEmb u L)) (C f)) =
      siteBasisChange (hb.basisInner_eq hb') σ (boxLinks u L)
          (X.val (embedL2 (placeLinks o (Fin d → Fin L) (openLinkEmb u L)) f)) := fun f ↦ by
    rw [← hW, basisChange, quasiLocalBasisChange_apply_of_mem _ σ Finset.Subset.rfl hX,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    exact congrArg (fun z ↦ siteBasisChange (hb.basisInner_eq hb') σ (boxLinks u L) (X.val z))
      (LinearIsometryEquiv.symm_apply_apply _ _)
  refine ⟨fun h f ↦ by rw [← h1, h], fun h ↦ Subtype.ext ?_⟩
  refine eq_of_embedL2 (o := o') (V := Fin d → Fin L) (η := openLinkEmb u L)
    (fun t ht ↦ mem_boxLinks.1 ht) ((quasiLocalBasisChange_mem_region_iff _ σ).2 hX) hY fun f ↦ ?_
  exact (denseRange_changeL2 hC).induction_on
    (p := fun f ↦ (hb.basisChange hb' σ X).val
      (embedL2 (placeLinks o' (Fin d → Fin L) (openLinkEmb u L)) f) =
        Y.val (embedL2 (placeLinks o' (Fin d → Fin L) (openLinkEmb u L)) f)) f
    (isClosed_eq ((ContinuousLinearMap.continuous _).comp (LinearIsometry.continuous _))
      ((ContinuousLinearMap.continuous _).comp (LinearIsometry.continuous _)))
    fun f ↦ (h1 f).trans (h f)

/-- **`Θ(X)` is the same operator as `X`**: on a box, if `X` maps the algebraic state `x` to `y`,
then so does `Θ(X)`. -/
theorem IsLinkBasis.basisChange_apply_toL2 {u : Fin d → ℤ} {L : ℕ}
    {X : quasiLocalStarAlgebra (IntLink d) κ}
    (hX : X.val ∈ (configNet (IntLink d) κ).region (boxLinks u L))
    {x y : (⨂[ℂ] _ : Fin d → Fin L, ℂ) ⊗[ℂ] (⨂[ℂ] _ : HypercubicOpenLink L d, Space D)}
    (hxy : X.val (embedL2 (placeLinks o (Fin d → Fin L) (openLinkEmb u L))
        (toL2 (pureBasis b (Fin d → Fin L) (HypercubicOpenLink L d)) x)) =
      embedL2 (placeLinks o (Fin d → Fin L) (openLinkEmb u L))
        (toL2 (pureBasis b (Fin d → Fin L) (HypercubicOpenLink L d)) y)) :
    (hb.basisChange hb' σ X).val (embedL2 (placeLinks o' (Fin d → Fin L) (openLinkEmb u L))
        (toL2 (pureBasis b' (Fin d → Fin L) (HypercubicOpenLink L d)) x)) =
      embedL2 (placeLinks o' (Fin d → Fin L) (openLinkEmb u L))
        (toL2 (pureBasis b' (Fin d → Fin L) (HypercubicOpenLink L d)) y) := by
  obtain ⟨C, hC⟩ := hb.exists_changeL2 hb' (Fin d → Fin L) (HypercubicOpenLink L d)
  have h1 := (hb.basisChange_eq_iff hb' hσ hC hX
    ((quasiLocalBasisChange_mem_region_iff _ σ).2 hX)).1 rfl
      (toL2 (pureBasis b (Fin d → Fin L) (HypercubicOpenLink L d)) x)
  rw [hC, hxy] at h1
  rw [← hC y, ← siteBasisChange_embedL2 hC (hb.basisInner_eq hb') hσ]
  exact h1.symm

/-- **`Θ` maps the gauge transformations to the gauge transformations.** -/
theorem IsLinkBasis.basisChange_quasiLocalGauge [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    {F : Finset (Fin d → ℤ)} {g : (Fin d → ℤ) → G} (hg : ∀ y ∉ F, g y = 1) :
    hb.basisChange hb' σ (hb.quasiLocalGauge F g) = hb'.quasiLocalGauge F g := by
  obtain ⟨L, h1, h2, h3⟩ := (eventually_linkGauge_openLinkEmb (D := D) hg).exists
  obtain ⟨C, hC⟩ := hb.exists_changeL2 hb' (Fin d → Fin (2 * L + 1))
    (HypercubicOpenLink (2 * L + 1) d)
  have hF : adjacentLinks F ⊆ boxLinks (fun _ ↦ -(L : ℤ)) (2 * L + 1) := fun t ht ↦
    mem_boxLinks.2 (h2 t ht)
  refine (hb.basisChange_eq_iff hb' hσ hC ((configNet _ _).mono hF (hb.latticeGauge_mem F g))
    ((configNet _ _).mono hF (hb'.latticeGauge_mem F g))).2 fun f ↦ ?_
  have h4 := hb.productIsometry_embedL2 (Λ := hypercubicOpen (2 * L + 1) d)
    (g := fun x ↦ g fun i ↦ -(L : ℤ) + ((x i : ℕ) : ℤ)) (hb.basisInner_linkGauge g) h1
    (fun t ht ↦ .inl (h2 t ht)) h3 f
  have h5 := hb'.productIsometry_embedL2 (Λ := hypercubicOpen (2 * L + 1) d)
    (g := fun x ↦ g fun i ↦ -(L : ℤ) + ((x i : ℕ) : ℤ)) (hb'.basisInner_linkGauge g) h1
    (fun t ht ↦ .inl (h2 t ht)) h3 (C f)
  refine (congrArg _ h4).trans ((siteBasisChange_embedL2 hC (hb.basisInner_eq hb') hσ _).trans ?_)
  rw [hb.change_gaugeL2 hC hb']
  exact h5.symm

/-- On a box the change of the basis intertwines the evolutions. -/
private theorem IsLinkBasis.basisChange_conj_regionFlow (a : ℝ) (β : ℂ) (t : ℝ) {u : Fin d → ℤ}
    {L : ℕ} {X : quasiLocalStarAlgebra (IntLink d) κ}
    (hX : X.val ∈ (configNet (IntLink d) κ).region (boxLinks u L)) :
    (siteBasisChange (hb.basisInner_eq hb') σ (boxLinks u L)).conjStarAlgEquiv
        ((hb.regionFlow d a β (boxLinks u L)).conj t X.val) =
      (hb'.regionFlow d a β (boxLinks u L)).conj t (hb.basisChange hb' σ X).val := by
  classical
  have hp := hb.isDecayingPotential (d := d) β
  have hp' := hb'.isDecayingPotential (d := d) β
  obtain ⟨C, hC⟩ := hb.exists_changeL2 hb' (Fin d → Fin L) (HypercubicOpenLink L d)
  obtain ⟨U, hUH, -⟩ := (isDiagonalAddTerms_couplingHamiltonian
    (Λ := hypercubicOpen L d) (noMatterBasis (Fin d → Fin L)) μ hD hU
    (noMatter (Fin d → Fin L) D) (fun _ ↦ β) (hypercubicOpenSquares L d)
    hb.haarInner_eq hb.casimir_eq fun _ ↦ a).existsUnique_isGeneratedBy
  obtain ⟨U', hUH', -⟩ := (isDiagonalAddTerms_couplingHamiltonian
    (Λ := hypercubicOpen L d) (noMatterBasis (Fin d → Fin L)) μ hD hU
    (noMatter (Fin d → Fin L) D) (fun _ ↦ β) (hypercubicOpenSquares L d)
    hb'.haarInner_eq hb'.casimir_eq fun _ ↦ a).existsUnique_isGeneratedBy
  have hmem : (hb.regionFlow d a β (boxLinks u L)).conj t X.val ∈
      (configNet (IntLink d) κ).region (boxLinks u L) :=
    conj_onSiteFlow_mem_region _ hp.star_eq hp.isLocal Finset.Subset.rfl hX t
  have hX' : (hb.basisChange hb' σ X).val ∈ (configNet (IntLink d) κ').region (boxLinks u L) :=
    (quasiLocalBasisChange_mem_region_iff _ σ).2 hX
  have hmem' : (hb'.regionFlow d a β (boxLinks u L)).conj t (hb.basisChange hb' σ X).val ∈
      (configNet (IntLink d) κ').region (boxLinks u L) :=
    conj_onSiteFlow_mem_region _ hp'.star_eq hp'.isLocal Finset.Subset.rfl hX' t
  have h1 := hb.basisChange_eq_iff hb' hσ hC
    (X := ⟨_, LocalNet.region_le_quasiLocal _ _ hmem⟩)
    (Y := ⟨_, LocalNet.region_le_quasiLocal _ _ hmem'⟩) hmem hmem'
  have h2 := quasiLocalBasisChange_apply_of_mem (hb.basisInner_eq hb') σ Finset.Subset.rfl
    (X := ⟨_, LocalNet.region_le_quasiLocal _ _ hmem⟩) hmem
  refine h2.symm.trans (congrArg Subtype.val (h1.2 fun f ↦ ?_))
  have hW := siteBasisChange_embedL2 (o := o) (o' := o') hC (η := openLinkEmb (d := d) u L)
    (hb.basisInner_eq hb') hσ
  have hXJ : ∀ f, X.val (embedL2 (placeLinks o (Fin d → Fin L) (openLinkEmb u L)) f) =
      embedL2 (placeLinks o (Fin d → Fin L) (openLinkEmb u L))
        (latticeOperator o (Fin d → Fin L) (openLinkEmb u L) X.val f) := fun f ↦
    (embedL2_latticeOperator (fun t ht ↦ mem_boxLinks.1 ht) hX f).symm
  have h3 := (hb.basisChange_eq_iff hb' hσ hC hX hX').1 rfl
  change siteBasisChange _ σ (boxLinks u L) (hb.regionFlow d a β (boxLinks u L) (-t) (X.val
    (hb.regionFlow d a β (boxLinks u L) t _))) = hb'.regionFlow d a β (boxLinks u L) (-t)
      ((hb.basisChange hb' σ X).val (hb'.regionFlow d a β (boxLinks u L) t _))
  rw [← hb.embedL2_flow hUH, ← hb'.embedL2_flow hUH', ← hb.change_flow hC hUH hUH', ← h3, hXJ,
    ← hb.embedL2_flow hUH]
  refine (hW _).trans ?_
  rw [hb.change_flow hC hUH hUH', hb'.embedL2_flow hUH']
  exact congrArg _ (hW _).symm

/-- **`Θ` intertwines the dynamics**, `Θ(τ_t(X)) = τ'_t(Θ(X))`, for every coupling. -/
theorem IsLinkBasis.basisChange_dynamics (a : ℝ) (β : ℂ) (t : ℝ)
    (X : quasiLocalStarAlgebra (IntLink d) κ) :
    hb.basisChange hb' σ (hb.infiniteVolumeDynamics d a β t X) =
      hb'.infiniteVolumeDynamics d a β t (hb.basisChange hb' σ X) := by
  classical
  have hΘ : Continuous (hb.basisChange (d := d) hb' σ) := (StarAlgEquiv.isometry _).continuous
  refine closure_minimal (t := {X | hb.basisChange hb' σ (hb.infiniteVolumeDynamics d a β t X) =
      hb'.infiniteVolumeDynamics d a β t (hb.basisChange hb' σ X)}) (fun X hX ↦ ?_)
    (isClosed_eq (hΘ.comp (map_continuous (hb.infiniteVolumeDynamics d a β t)))
      ((map_continuous (hb'.infiniteVolumeDynamics d a β t)).comp hΘ))
    (dense_local_quasiLocalStarAlgebra X)
  obtain ⟨A, hA⟩ := hX
  refine Subtype.ext (tendsto_nhds_unique ?_
    ((hb'.tendsto_infiniteVolumeDynamics a β t (hb.basisChange hb' σ X)).comp tendsto_boxLinks))
  have h1 := (tendsto_quasiLocalBasisChange (hb.basisInner_eq hb') σ
    (hb.infiniteVolumeDynamics d a β t X)).comp tendsto_boxLinks
  have h2 := (hb.tendsto_infiniteVolumeDynamics a β t X).comp tendsto_boxLinks
  have h3 : Tendsto (fun L : ℕ ↦ (siteBasisChange (hb.basisInner_eq hb') σ
      (boxLinks (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1))).conjStarAlgEquiv
        ((hb.regionFlow d a β (boxLinks (fun _ ↦ -(L : ℤ)) (2 * L + 1))).conj t X.val)) atTop
      (𝓝 (hb.basisChange hb' σ (hb.infiniteVolumeDynamics d a β t X)).val) := by
    refine h1.congr_dist (squeeze_zero (fun _ ↦ dist_nonneg) (fun L ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 h2))
    rw [dist_comm, dist_eq_norm]
    change ‖_ - (siteBasisChange (hb.basisInner_eq hb') σ
      (boxLinks (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1))).conjStarAlgEquiv _‖ ≤ _
    rw [← map_sub, norm_conj_siteBasisChange]
    rfl
  refine h3.congr' ?_
  filter_upwards [tendsto_boxLinks.eventually_ge_atTop A] with L hL
  exact hb.basisChange_conj_regionFlow hb' hσ a β t ((configNet _ _).mono hL hA)

/-- **`Θ` maps the vacuum to the vacuum**, `ω'(Θ(X)) = ω(X)`. -/
theorem IsLinkBasis.basisChange_vacuum [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    {g2 ρ Δ Δ₀ ρ' Δ' Δ₀' : ℝ} {ω : quasiLocalStarAlgebra (IntLink d) κ →ₚ[ℂ] ℂ}
    {ω' : quasiLocalStarAlgebra (IntLink d) κ' →ₚ[ℂ] ℂ}
    (h : IsInfiniteVolumeVacuum hb g2 ρ Δ Δ₀ ω) (h' : IsInfiniteVolumeVacuum hb' g2 ρ' Δ' Δ₀' ω')
    (X : quasiLocalStarAlgebra (IntLink d) κ) : ω' (hb.basisChange hb' σ X) = ω X := by
  classical
  choose E₀ Ω hΩ using h.exists_groundVector
  choose C hC using fun L ↦ hb.exists_changeL2 hb' (Fin d → Fin L) (HypercubicOpenLink L d)
  have h1 : ∀ y : Fin d → ℤ, ∀ m, ∀ᶠ L : ℕ in atTop, InBox (fun _ ↦ -(L : ℤ)) (2 * L + 1) m y :=
    eventually_inBox_symmetric
  have h2 := h.tendsto_vacuumState (fun L : ℕ ↦ agreesOnBox_hypercubicOpen _ (2 * L + 1))
    (fun _ ↦ length_hypercubicOpenSquares_le)
    (fun _ ↦ card_filter_mem_links_hypercubicOpenSquares_le) (fun L ↦ hΩ _) h1 X
  have h3 := h'.tendsto_vacuumState (fun L : ℕ ↦ agreesOnBox_hypercubicOpen _ (2 * L + 1))
    (fun _ ↦ length_hypercubicOpenSquares_le)
    (fun _ ↦ card_filter_mem_links_hypercubicOpenSquares_le)
    (fun L ↦ isGroundVector_changeL2 (hC (2 * L + 1)) (hΩ _)) h1 (hb.basisChange hb' σ X)
  refine tendsto_nhds_unique h3 (h2.congr_dist ?_)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun L ↦ ?_) (tendsto_iff_norm_sub_tendsto_zero.1
    ((tendsto_quasiLocalBasisChange (hb.basisInner_eq hb') σ X).comp tendsto_boxLinks))
  set W := siteBasisChange (hb.basisInner_eq hb') σ
    (boxLinks (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1)) with hWdef
  set v := embedL2 (placeLinks o (Fin d → Fin (2 * L + 1))
    (openLinkEmb (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1))) (Ω (2 * L + 1)) with hv
  have hv1 : ‖W v‖ = 1 := by rw [W.norm_map, hv, LinearIsometry.norm_map, (hΩ _).norm_eq_one]
  have hW : W v = _ := siteBasisChange_embedL2 (o := o) (o' := o') (hC (2 * L + 1))
    (η := openLinkEmb (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1)) (hb.basisInner_eq hb') hσ _
  have h4 : ⟪v, X.val v⟫_ℂ = ⟪W v, W.conjStarAlgEquiv X.val (W v)⟫_ℂ := by
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, W.symm_apply_apply, W.inner_map_map]
  rw [dist_eq_norm]
  change ‖⟪v, X.val v⟫_ℂ - ⟪embedL2 _ _, (quasiLocalBasisChange _ σ X).val (embedL2 _ _)⟫_ℂ‖ ≤
    ‖W.conjStarAlgEquiv X.val - _‖
  rw [← hW, h4, ← inner_sub_right, ← _root_.sub_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hv1, one_mul]
  refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
  rw [hv1, mul_one]

omit hσ in
/-- **The theory in infinite volume does not depend on the basis of a link.** For two orthonormal
eigenbases of the electric energy of a link there is an isomorphism `Θ` of the C*-algebras of the
quasi-local operators that preserves the operators on every finite set of links, the gauge
transformations, the dynamics for every coupling, and the vacuum in infinite volume. -/
theorem IsLinkBasis.exists_quasiLocalEquiv [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] :
    ∃ Θ : quasiLocalStarAlgebra (IntLink d) κ ≃⋆ₐ[ℂ] quasiLocalStarAlgebra (IntLink d) κ',
      (∀ A X, (Θ X).val ∈ (configNet (IntLink d) κ').region A ↔
        X.val ∈ (configNet (IntLink d) κ).region A) ∧
      (∀ F g, (∀ y ∉ F, g y = 1) → Θ (hb.quasiLocalGauge F g) = hb'.quasiLocalGauge F g) ∧
      (∀ a β t X, Θ (hb.infiniteVolumeDynamics d a β t X) =
        hb'.infiniteVolumeDynamics d a β t (Θ X)) ∧
      ∀ {g2 ρ Δ Δ₀ ρ' Δ' Δ₀' : ℝ} {ω ω'}, IsInfiniteVolumeVacuum hb g2 ρ Δ Δ₀ ω →
        IsInfiniteVolumeVacuum hb' g2 ρ' Δ' Δ₀' ω' → ∀ X, ω' (Θ X) = ω X := by
  obtain ⟨σ, hσ⟩ := exists_equiv_vacuum b b' o o'
  exact ⟨hb.basisChange hb' σ, fun _ _ ↦ quasiLocalBasisChange_mem_region_iff _ σ,
    fun _ _ hg ↦ hb.basisChange_quasiLocalGauge hb' hσ hg,
    hb.basisChange_dynamics hb' hσ, fun h h' ↦ hb.basisChange_vacuum hb' hσ h h'⟩

end YangMills

end LGT

end
