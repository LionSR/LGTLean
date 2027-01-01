/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.HilbertSpace
import LGTLean.Models.YangMills.InfiniteVolume
import LGTLean.Reduction.ProductVacuum.ProductIsometry

/-!
# The infinite-volume vacuum at strong coupling is gauge invariant

A gauge transformation `g : ℤ^d → G` that differs from the identity at finitely many vertices acts
on the links by the unitary operator `U_g = ∏_{(y, μ)} L(g_y) R(g_{y + μ̂})`, a product over
finitely many links (`LGT.YangMills.IsLinkBasis.latticeGauge`). At strong coupling the vacuum `ω` in
infinite volume is gauge invariant
(`LGT.YangMills.IsLinkBasis.infiniteVolumeState_gauge`):

  `ω(U_g* X U_g) = ω(X)`   for every quasi-local operator `X`,

and it satisfies the Gauss law, `ω(U_g) = 1`
(`LGT.YangMills.IsLinkBasis.infiniteVolumeState_gauge_eq_one`).

*Proof.* On a finite lattice `U_g` commutes with the Hamiltonian, so `U_g Ω` is a ground vector.
At strong coupling two ground vectors define the same state
(`LGT.YangMills.IsLinkBasis.vacuumState_eq_vacuumState`), because both are the limit of the
expectation values at a cutoff. The cutoffs `E_e² ≤ r` are gauge invariant, and there `U_g` commutes
with the Hamiltonian and fixes the product vacuum, which has a nonzero component on the simple
ground vector; hence `U_g` fixes the ground vector.
-/

open Filter ManyBody MeasureTheory Topology
open scoped TensorProduct Matrix InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}

/-! ### Gauge transformations of the Hamiltonian -/

section Commute

variable {V E P ι : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  [Fintype ι] {Λ : Lattice V E} {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]

/-- **The Hamiltonian is gauge invariant**, for arbitrary couplings. -/
theorem commute_gauge_couplingHamiltonian [DecidableEq ι]
    (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {T : ι → lieAlgebra D} (hT : IsColourBasis T)
    (a : E → ℝ) (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x) (g : V → G) :
    Commute ((system Λ matter).gauge g : Module.End ℂ _)
      (couplingHamiltonian Λ matter T a β plaq) := by
  refine Commute.add_right (Commute.sum_right _ _ _ fun e _ ↦ ?_)
    (Commute.sum_right _ _ _ fun p _ ↦ ?_)
  · exact commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ)
      ((system Λ matter).conj_gauge_linkEmb_of_mem_invariants g e
        (Subalgebra.smul_mem _ (casimir_mem_invariants hT) (a e : ℂ)))
  · exact ((commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ)
      ((system Λ matter).conj_gauge_wilsonLoop g (plaq p).2)).smul_right _).add_right
      ((commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ)
        ((system Λ matter).conj_gauge_wilsonLoop g (plaq p).2.reverse)).smul_right _)

/-- The matrix elements of a gauge transformation between states without matter. -/
theorem repr_gauge_pureBasis {κ : Type*} (b : Module.Basis κ ℂ (Space D)) (g : V → G)
    (q p : (V → Unit) × (E → κ)) :
    (pureBasis b V E).repr (((system Λ (noMatter V D)).gauge g : Module.End ℂ _)
      (pureBasis b V E q)) p =
      ∏ e, b.repr (((gaugeLink D).leftRight (g (Λ.src e), g (Λ.dst e)) : Module.End ℂ (Space D))
        (b (q.2 e))) (p.2 e) := by
  obtain ⟨q1, q2⟩ := q
  obtain ⟨p1, p2⟩ := p
  obtain rfl : q1 = fun _ ↦ () := rfl
  obtain rfl : p1 = fun _ ↦ () := rfl
  have h2 := map_noMatter_charge (V := V) (D := D) g
  rw [system, GaugeSystem.tensor_gauge_eq_map, pureBasis, productBasis_apply,
    TensorProduct.map_tmul, ← Basis.piTensorProduct_apply (noMatterBasis V), h2,
    PiTensorProduct.map_tprod, productBasis, Module.Basis.tensorProduct_repr_tmul_apply,
    Module.Basis.repr_self, Basis.piTensorProduct_repr_tprod_apply, smul_eq_mul,
    Finsupp.single_eq_same, mul_one]

end Commute

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}

section Finite

variable {V E P 𝔼 : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {a : E → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {η : E ↪ 𝔼}
  {E₀ : ℝ} {Ω : ℓ²((V → Unit) × (E → κ), ℂ)}

omit [DecidableEq ι] in
/-- **At strong coupling the ground vectors of a lattice define the same state.** -/
theorem IsLinkBasis.vacuumState_eq_vacuumState {μ : Measure G} [IsFiniteMeasure μ]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hc : 0 < c) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : ρ < 1) {Δ v : ℝ} {k d : ℕ}
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq (fun p ↦ (ρ : ℂ)⁻¹ * β p) c Δ v k d)
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ a plaq β) E₀ Ω)
    {E₀' : ℝ} {Ω' : ℓ²((V → Unit) × (E → κ), ℂ)}
    (hΩ' : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ a plaq β) E₀' Ω')
    (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : vacuumState o η Ω O = vacuumState o η Ω' O := by
  classical
  exact tendsto_nhds_unique (hb.tendsto_vacuumExpectation hc hρ0 hρ hs hΩ O)
    (hb.tendsto_vacuumExpectation hc hρ0 hρ hs hΩ' O)

variable {w : 𝔼 → Module.End ℂ (Space D)}
  (hw : ∀ t f f', basisInner b (w t f) (w t f') = basisInner b f f') {B : Finset 𝔼} {g : V → G}
  (hwg : ∀ e, w (η e) =
    ((gaugeLink D).leftRight (g (Λ.src e), g (Λ.dst e)) : Module.End ℂ (Space D)))
  (hB : ∀ t ∈ B, t ∈ Set.range η ∨ w t (b o) = b o) (hB1 : ∀ e, η e ∉ B → w (η e) = 1)

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
include hwg hB hB1 in
/-- The product over the links of `B` acts on the states of the lattice as the gauge
transformation. -/
theorem productIsometry_embedL2_toL2 (x : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    productIsometry B hw (embedL2 (placeLinks o V η) (toL2 (pureBasis b V E) x)) =
      embedL2 (placeLinks o V η) (toL2 (pureBasis b V E)
        (((system Λ (noMatter V D)).gauge g : Module.End ℂ _) x)) := by
  classical
  have key : (productIsometry B hw).toLinearMap ∘ₗ (embedL2 (placeLinks o V η)).toLinearMap ∘ₗ
      toL2 (pureBasis b V E) = (embedL2 (placeLinks o V η)).toLinearMap ∘ₗ
      toL2 (pureBasis b V E) ∘ₗ ((system Λ (noMatter V D)).gauge g : Module.End ℂ _) := by
    refine (pureBasis b V E).ext fun q ↦ ?_
    have h1 : toL2 (pureBasis b V E) (pureBasis b V E q) = ketL2 q := by
      ext p
      rw [toL2_apply, Module.Basis.repr_self, ketL2_apply]
      by_cases hpq : p = q
      · rw [hpq, Finsupp.single_eq_same, ite_eq_left rfl]
      · rw [Finsupp.single_eq_of_ne hpq, ite_eq_right hpq]
    change productIsometry B hw (embedL2 (placeLinks o V η) (toL2 (pureBasis b V E) _)) =
      embedL2 (placeLinks o V η) (toL2 (pureBasis b V E) _)
    rw [h1, embedL2_ketL2]
    ext z
    rw [productIsometry_ketL2_apply]
    have hp : ∀ (p : (V → Unit) × (E → κ)) e, placeLinks o V η p (η e) = p.2 e := fun p e ↦
      extend_apply (X := fun _ ↦ κ) (fun _ ↦ o) η p.2 e
    have hp' : ∀ (p : (V → Unit) × (E → κ)) t, t ∉ Set.range η → placeLinks o V η p t = o :=
      fun p t ht ↦ extend_of_notMem (X := fun _ ↦ κ) (fun _ ↦ o) η p.2 fun f hf ↦ ht ⟨f, hf⟩
    by_cases hz : ∃ p, placeLinks o V η p = z
    · obtain ⟨p, rfl⟩ := hz
      rw [embedL2_apply_map, toL2_apply, repr_gauge_pureBasis]
      have h2 : ∀ e, b.repr (((gaugeLink D).leftRight (g (Λ.src e), g (Λ.dst e)) :
          Module.End ℂ (Space D)) (b (q.2 e))) (p.2 e) =
          b.repr (w (η e) (b (placeLinks o V η q (η e)))) (placeLinks o V η p (η e)) := fun e ↦ by
        rw [hwg, hp, hp]
      simp only [h2]
      split_ifs with h
      · have h3 : (Finset.univ.filter fun e ↦ η e ∈ B).map η ⊆ B := fun t ht ↦ by
          obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 ht
          exact (Finset.mem_filter.1 he).2
        rw [← Finset.prod_subset h3 fun t ht ht' ↦ ?_, Finset.prod_map]
        · refine Finset.prod_subset (Finset.filter_subset _ _) fun e _ he ↦ ?_
          have he' : η e ∉ B := by simpa using he
          rw [hB1 e he', h _ he', one_apply_eq_self, Module.Basis.repr_self,
            Finsupp.single_eq_same]
        · have htη : t ∉ Set.range η := by
            rintro ⟨e, rfl⟩
            exact ht' (Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩))
          rw [hp' q t htη, hp' p t htη, (hB t ht).resolve_left htη, Module.Basis.repr_self,
            Finsupp.single_eq_same]
      · push Not at h
        obtain ⟨t, ht, hne⟩ := h
        by_cases htη : t ∈ Set.range η
        · obtain ⟨e, rfl⟩ := htη
          refine (Finset.prod_eq_zero (Finset.mem_univ e) ?_).symm
          rw [hB1 e ht, one_apply_eq_self, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne]
        · exact absurd ((hp' p t htη).trans (hp' q t htη).symm) hne
    · rw [embedL2_apply_of_notMem _ _ fun p hp ↦ hz ⟨p, hp⟩]
      obtain ⟨t, htη, hne⟩ : ∃ t ∉ Set.range η, z t ≠ o := by
        by_contra! h
        refine hz ⟨(fun _ ↦ (), fun e ↦ z (η e)), funext fun t ↦ ?_⟩
        by_cases ht : t ∈ Set.range η
        · obtain ⟨e, rfl⟩ := ht
          exact hp _ e
        · rw [hp' _ t ht, h t ht]
      refine ite_eq_right_iff.2 fun h ↦ ?_
      have htB : t ∈ B := by_contra fun ht ↦ hne ((h t ht).trans (hp' q t htη))
      refine Finset.prod_eq_zero htB ?_
      rw [hp' q t htη, (hB t htB).resolve_left htη, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hne]
  exact LinearMap.congr_fun key x

include hwg hB hB1 in
/-- **The vacuum of a finite lattice at strong coupling is gauge invariant.** -/
theorem IsLinkBasis.vacuumState_gauge (hT : IsColourBasis T) {μ : Measure G} [IsFiniteMeasure μ]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hc : 0 < c) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1)
    {Δ v : ℝ} {k d : ℕ}
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq (fun p ↦ (ρ : ℂ)⁻¹ * β p) c Δ v k d)
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ a plaq β) E₀ Ω)
    (X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    vacuumState o η Ω (star (productIsometry B hw).toContinuousLinearMap * X *
      (productIsometry B hw).toContinuousLinearMap) = vacuumState o η Ω X := by
  classical
  set U := productIsometry B hw with hUdef
  set J := embedL2 (placeLinks o V η) with hJ
  have key := productIsometry_embedL2_toL2 (o := o) hw hwg hB hB1
  -- the image of the ground vector belongs to the lattice
  obtain ⟨Ω', hΩ'⟩ : ∃ Ω', J Ω' = U (J Ω) := by
    have hcl : IsClosed {f | U (J f) ∈ Set.range J} :=
      J.isometry.isClosedEmbedding.isClosed_range.preimage (U.continuous.comp J.continuous)
    have h1 : closure (Set.range (toL2 (pureBasis b V E))) ⊆ {f | U (J f) ∈ Set.range J} :=
      closure_minimal (by rintro _ ⟨x, rfl⟩; exact ⟨_, (key x).symm⟩) hcl
    exact h1 ((denseRange_toL2 (pureBasis b V E)) Ω)
  have hgv : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ a plaq β) E₀ Ω' := by
    refine ⟨?_, ?_, hΩ.le⟩
    · rw [← J.norm_map, hΩ', U.norm_map, J.norm_map, hΩ.norm_eq_one]
    · have hind := (J.isometry.prodMap J.isometry).isUniformInducing.isInducing
      rw [hind.closure_eq_preimage_closure_image, Set.mem_preimage]
      have h2 : Prod.map J J (Ω', (E₀ : ℂ) • Ω') =
          Prod.map (U ∘ J) (U ∘ J) (Ω, (E₀ : ℂ) • Ω) := by
        simp only [Prod.map_apply, Function.comp_apply, map_smul, hΩ']
      rw [h2]
      refine map_mem_closure ((U.continuous.comp J.continuous).prodMap
        (U.continuous.comp J.continuous)) hΩ.mem_closure ?_
      rintro _ ⟨x, rfl⟩
      refine ⟨_, ⟨((system Λ (noMatter V D)).gauge g : Module.End ℂ _) x, rfl⟩, ?_⟩
      have h3 := LinearMap.congr_fun (commute_gauge_couplingHamiltonian (noMatter V D) hT a β plaq
        g).eq x
      rw [mul_apply_eq_comp, mul_apply_eq_comp] at h3
      refine Prod.ext (key x).symm ?_
      change J (toL2 _ (couplingHamiltonian Λ (noMatter V D) T a β plaq _)) = _
      rw [← h3]
      exact (key _).symm
  rw [hb.vacuumState_eq_vacuumState hc hρ0 hρ hs hΩ hgv X, vacuumState, vacuumState, ← hJ, hΩ',
    mul_assoc, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

omit [DecidableEq ι] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [DecidableEq V] [DecidableEq E] [Fintype V] in
include hwg hB hB1 in
/-- At a cutoff the product over the links of `B` is the matrix of the gauge transformation. -/
theorem compressMatrix_productIsometry [Finite V] (s : Finset κ) (ho : o ∈ s) :
    compressMatrix (cutConfig η s ⟨o, ho⟩) (productIsometry B hw).toContinuousLinearMap =
      Matrix.piKronecker (cutoffGauge Λ b s g) := by
  classical
  cases nonempty_fintype V
  ext x y
  have h1 : toL2 (pureBasis b V E) (pureBasis b V E (cutoffIndex V s y)) =
      ketL2 (cutoffIndex V s y) := by
    ext p
    rw [toL2_apply, Module.Basis.repr_self, ketL2_apply]
    by_cases hpq : p = cutoffIndex V s y
    · rw [hpq, Finsupp.single_eq_same, ite_eq_left rfl]
    · rw [Finsupp.single_eq_of_ne hpq, ite_eq_right hpq]
  have h2 := productIsometry_embedL2_toL2 (o := o) hw hwg hB hB1
    (pureBasis b V E (cutoffIndex V s y))
  rw [h1, embedL2_ketL2] at h2
  rw [compressMatrix_apply]
  change productIsometry B hw (ketL2 (placeLinks o V η (cutoffIndex V s y)))
    (placeLinks o V η (cutoffIndex V s x)) = _
  rw [h2, embedL2_apply_map, toL2_apply, repr_gauge_pureBasis, Matrix.piKronecker_apply]
  rfl

include hwg hB hB1 in
/-- **The Gauss law of the vacuum**: a gauge transformation of the lattice has expectation value
one, so that it fixes the ground vector. -/
theorem IsLinkBasis.vacuumState_gauge_eq_one (hT : IsColourBasis T) {μ : Measure G}
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hc : 0 < c) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1)
    {Δ v : ℝ} {k d : ℕ}
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq (fun p ↦ (ρ : ℂ)⁻¹ * β p) c Δ v k d)
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ a plaq β) E₀ Ω) :
    vacuumState o η Ω (productIsometry B hw).toContinuousLinearMap = 1 := by
  classical
  have hev0 : ∀ j, ev j = 0 ↔ j = o := fun j ↦
    ⟨fun h ↦ by_contra fun hj ↦ hc.not_ge (h ▸ hb.le_ev j hj), fun h ↦ h ▸ hb.ev_vacuum⟩
  -- the cutoffs of the electric energy are gauge invariant
  let s : ℕ → LinkCutoff o := fun r ↦ ⟨(hb.finite r).toFinset, by simp [hb.ev_vacuum]⟩
  have hsat : Tendsto s atTop atTop := by
    refine tendsto_atTop.2 fun t ↦ ?_
    obtain ⟨R, hR⟩ := (t.val.finite_toSet.image ev).bddAbove
    filter_upwards [eventually_ge_atTop ⌈R⌉₊] with r hr j hj
    refine (Set.Finite.mem_toFinset _).2 ?_
    exact (hR ⟨j, hj, rfl⟩).trans ((Nat.le_ceil R).trans (Nat.cast_le.2 hr))
  refine tendsto_nhds_unique ((hb.tendsto_vacuumExpectation hc hρ0 hρ hs hΩ (η := η) _).comp hsat)
    (tendsto_const_nhds.congr fun r ↦ ?_)
  have hcut : IsAdaptedBasis μ hD hU T (Submodule.span ℂ (b '' (s r).val)) b ev (s r).val :=
    ⟨hb.haarInner_eq, hb.casimir_eq, rfl⟩
  have hF : IsCutoff (Submodule.span ℂ (b '' (s r).val)) := by
    have h1 : casimirCutoff T r = Submodule.span ℂ (b '' (s r).val) := by
      rw [casimirCutoff_eq_cutoffSpan hb.casimir_eq]
      refine Submodule.ext fun f ↦ mem_cutoffSpan.trans ?_
      rw [b.mem_span_image]
      exact ⟨fun h j hj ↦ (Set.Finite.mem_toFinset _).2 (h j (Finsupp.mem_support_iff.1 hj)),
        fun h j hj ↦ (Set.Finite.mem_toFinset _).1 (h (Finsupp.mem_support_iff.2 hj))⟩
    exact h1 ▸ isCutoff_casimirCutoff hD hU hT r
  have hcρ : ‖fun _ : P ↦ (ρ : ℂ)‖ < 1 := by
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hρ0.le).2 fun _ ↦ ?_) hρ
    rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  have hfix := fixesVacuum_cutoffGauge Λ hcut hT (o := ⟨o, (s r).property⟩)
    (fun j hj ↦ (hev0 j).1 hj ▸ hb.vacuum) hev0 g
  refine Eq.symm ?_
  change vacuumExpectation _ _ _ _
    (compressMatrix (cutConfig η (s r).val ⟨o, (s r).property⟩) _) = 1
  rw [compressMatrix_productIsometry hw hwg hB hB1]
  refine (hb.isWeakPerturbationL2 hs hc _ (s r).property).isWeakPerturbationIn
    |>.vacuumExpectation_eq_one hcρ ?_ ?_ fun y ↦ ?_
  · rw [coupled_cutoffInteraction _ hρ0.ne']
    exact isHermitian_cutoffHamiltonian Λ _ μ hD hU hb.haarInner_eq ev a plaq β
  · rw [coupled_cutoffInteraction _ hρ0.ne']
    exact commute_cutoffGauge_cutoffHamiltonian Λ hcut hF hT a plaq β g
  · rw [Matrix.piKronecker_apply, Finset.prod_congr rfl fun e _ ↦ hfix.apply_left e (y e)]
    by_cases hy : y = fun _ ↦ ⟨o, (s r).property⟩
    · rw [ite_eq_left hy, hy]
      simp
    · obtain ⟨e, he⟩ := Function.ne_iff.1 hy
      rw [ite_eq_right hy]
      exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)

end Finite

/-! ### Infinite volume -/

variable {d : ℕ}

/-- The links that start or end in `F`. -/
def adjacentLinks (F : Finset (Fin d → ℤ)) : Finset (IntLink d) :=
  F ×ˢ Finset.univ ∪ (F ×ˢ Finset.univ).image fun t ↦ (t.1 - Pi.single t.2 1, t.2)

theorem notMem_of_notMem_adjacentLinks {F : Finset (Fin d → ℤ)} {t : IntLink d}
    (ht : t ∉ adjacentLinks F) : t.1 ∉ F ∧ t.1 + Pi.single t.2 1 ∉ F := by
  rw [adjacentLinks, Finset.mem_union, not_or] at ht
  refine ⟨fun h ↦ ht.1 (Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩), fun h ↦ ht.2 ?_⟩
  exact Finset.mem_image.2 ⟨(t.1 + Pi.single t.2 1, t.2),
    Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩, Prod.ext (add_sub_cancel_right _ _) rfl⟩

/-- The action `L(g_y) R(g_{y + μ̂})` of a gauge transformation of `ℤ^d` on the link `(y, μ)`. -/
def linkGauge (D : G →* Matrix n n ℂ) (g : (Fin d → ℤ) → G) (t : IntLink d) :
    Module.End ℂ (Space D) :=
  ((gaugeLink D).leftRight (g t.1, g (t.1 + Pi.single t.2 1)) : Module.End ℂ (Space D))

variable {μ : Measure G} [IsProbabilityMeasure μ]

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem IsLinkBasis.basisInner_linkGauge [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] (hb : IsLinkBasis μ hD hU T b ev o c) (g : (Fin d → ℤ) → G)
    (t : IntLink d) (f f' : Space D) :
    basisInner b (linkGauge D g t f) (linkGauge D g t f') = basisInner b f f' := by
  rw [← hb.haarInner_eq, ← hb.haarInner_eq, linkGauge, haarInner_leftRight μ hD hU,
    ← mul_apply_eq_comp, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
    one_apply_eq_self]

/-- **The gauge transformation `g` of `ℤ^d`**, equal to the identity outside the finite set `F` of
vertices, on the square-summable functions of the configuration. -/
def IsLinkBasis.latticeGauge [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (hb : IsLinkBasis μ hD hU T b ev o c) (F : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → G) :
    ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ :=
  (productIsometry (adjacentLinks F) (hb.basisInner_linkGauge g)).toContinuousLinearMap

omit [DecidableEq ι] [CompactSpace G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
/-- On the open lattices on large boxes the gauge transformation of `ℤ^d` is one of the lattice. -/
theorem eventually_linkGauge_openLinkEmb {F : Finset (Fin d → ℤ)} {g : (Fin d → ℤ) → G}
    (hg : ∀ y ∉ F, g y = 1) : ∀ᶠ L : ℕ in atTop,
      (∀ e, linkGauge D g (openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1) e) =
        ((gaugeLink D).leftRight
          (g fun i ↦ -(L : ℤ) + (((hypercubicOpen (2 * L + 1) d).src e i : ℕ) : ℤ),
          g fun i ↦ -(L : ℤ) + (((hypercubicOpen (2 * L + 1) d).dst e i : ℕ) : ℤ)) :
            Module.End ℂ (Space D))) ∧
      (∀ t ∈ adjacentLinks F, t ∈ Set.range (openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1))) ∧
      ∀ e, openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1) e ∉ adjacentLinks F →
        linkGauge D g (openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1) e) = 1 := by
  obtain ⟨R, hR⟩ := exists_abs_le (adjacentLinks F)
  filter_upwards [eventually_ge_atTop (R + 1)] with L hL
  refine ⟨fun e ↦ ?_, fun t ht ↦ ?_, fun e he ↦ ?_⟩
  · have h := coe_hypercubicOpenStep (fun _ ↦ -(L : ℤ)) e.val.1 e.property
    change _ = ((gaugeLink D).leftRight (_, g fun i ↦ -(L : ℤ) +
        ((hypercubicOpenStep e.val.1 e.val.2 e.property i : ℕ) : ℤ)) : Module.End ℂ (Space D))
    rw [h]
    rfl
  · refine (agreesOnBox_hypercubicOpen (fun _ ↦ -(L : ℤ)) (2 * L + 1)).link t.1 t.2 (fun i ↦ ?_) ?_
    · have := abs_le.1 (hR t ht i)
      push_cast
      omega
    · have := abs_le.1 (hR t ht t.2)
      push_cast
      omega
  · obtain ⟨h1, h2⟩ := notMem_of_notMem_adjacentLinks he
    rw [linkGauge, hg _ h1, hg _ h2]
    exact congrArg Units.val (map_one _)

section Infinite

variable [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (hT : IsColourBasis T)
  (hb : IsLinkBasis μ hD hU T b ev o c) {a : ℝ} {β : ℂ} {ρ : ℝ}
  (hs : IsUniformStrongCoupling (Fintype.card n) d c a β ρ) {F : Finset (Fin d → ℤ)}
  {g : (Fin d → ℤ) → G} (hg : ∀ y ∉ F, g y = 1)

omit [DecidableEq ι] in
/-- A gauge transformation is an operator on the links that start or end in `F`. -/
theorem IsLinkBasis.latticeGauge_mem (F : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → G) :
    hb.latticeGauge F g ∈ (configNet (IntLink d) κ).region (adjacentLinks F) :=
  productIsometry_mem (hb.basisInner_linkGauge g)

include hT hs hg

/-- **The Gauss law of the infinite-volume vacuum** at strong coupling: `ω(U_g) = 1` for every
gauge transformation `g` equal to the identity outside a finite set of vertices. -/
theorem IsLinkBasis.infiniteVolumeState_gauge_eq_one :
    infiniteVolumeState T b o a β (hb.latticeGauge F g) = 1 := by
  classical
  refine tendsto_nhds_unique (hb.tendsto_openVacuumExpectation hs
    (LocalNet.region_le_quasiLocal _ _ (hb.latticeGauge_mem F g)))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_linkGauge_openLinkEmb (D := D) hg] with L ⟨h1, h2, h3⟩
  obtain ⟨E₀, Ω, hΩ, hexp⟩ := hb.exists_openVacuumExpectation_eq hs L
  rw [hexp]
  exact (hb.vacuumState_gauge_eq_one (Λ := hypercubicOpen (2 * L + 1) d)
    (g := fun x ↦ g fun i ↦ -(L : ℤ) + ((x i : ℕ) : ℤ)) (hb.basisInner_linkGauge g) h1
      (fun t ht ↦ .inl (h2 t ht)) h3 hT
    hs.gap_pos hs.pos hs.lt_one (hs.isStrongCoupling length_hypercubicOpenSquares_le
      card_filter_mem_links_hypercubicOpenSquares_le) hΩ).symm

/-- **The infinite-volume vacuum at strong coupling is gauge invariant**: `ω(U_g* X U_g) = ω(X)` for
every quasi-local operator `X` and every gauge transformation `g` equal to the identity outside a
finite set of vertices. -/
theorem IsLinkBasis.infiniteVolumeState_gauge
    {X : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ}
    (hX : X ∈ (configNet (IntLink d) κ).quasiLocal) :
    infiniteVolumeState T b o a β (star (hb.latticeGauge F g) * X * hb.latticeGauge F g) =
      infiniteVolumeState T b o a β X := by
  classical
  have hmem := hb.latticeGauge_mem F g
  have hq : star (hb.latticeGauge F g) * X * hb.latticeGauge F g ∈
      (configNet (IntLink d) κ).quasiLocal :=
    mul_mem (mul_mem (LocalNet.region_le_quasiLocal _ _ (star_mem_configNet_region hmem)) hX)
      (LocalNet.region_le_quasiLocal _ _ hmem)
  refine tendsto_nhds_unique (hb.tendsto_openVacuumExpectation hs hq)
    ((hb.tendsto_openVacuumExpectation hs hX).congr' ?_)
  filter_upwards [eventually_linkGauge_openLinkEmb (D := D) hg] with L ⟨h1, h2, h3⟩
  obtain ⟨E₀, Ω, hΩ, hexp⟩ := hb.exists_openVacuumExpectation_eq hs L
  rw [hexp, hexp]
  exact (hb.vacuumState_gauge (Λ := hypercubicOpen (2 * L + 1) d)
    (g := fun x ↦ g fun i ↦ -(L : ℤ) + ((x i : ℕ) : ℤ)) (hb.basisInner_linkGauge g) h1
      (fun t ht ↦ .inl (h2 t ht)) h3 hT
    hs.gap_pos hs.pos hs.lt_one (hs.isStrongCoupling length_hypercubicOpenSquares_le
      card_filter_mem_links_hypercubicOpenSquares_le) hΩ X).symm

end Infinite

end YangMills

end LGT

end
