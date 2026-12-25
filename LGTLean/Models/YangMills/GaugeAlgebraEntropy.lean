/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.MatterSites
import LGTLean.Models.YangMills.VertexGaugeProducts
import LGTLean.Reduction.InvariantEntropy

/-!
# The entropy of the gauge-invariant operators of a set of links

Let `𝒜_B` be the algebra of the bounded operators on the links of a set `B` that commute with all
gauge transformations, for a compact group of matrices on any finite lattice, without a cutoff
(`LGT.YangMills.gaugeAlgebra`). For every normalized gauge-invariant `Ω` and every set `B` of links

`S(𝒜_B, Ω) ≤ S_B(Ω)`

(`LGT.YangMills.IsLinkBasis.algebraEntropy_gaugeAlgebra_le`). On the left is the infimum
`ManyBody.algebraEntropy` over the families of minimal projections of `𝒜_B`, on the right the
entropy of the links `B` in the tensor product of the spaces `L²(G)` of all links. With matter at
the vertices the same holds for every set of links and vertices, with the operators of the matter in
the algebra (`LGT.YangMills.MatterSites.algebraEntropy_gaugeAlgebra_le`).

So an area law for `S_B(Ω)` is one for `S(𝒜_B, Ω)` with the same constant. The infimum on the left
is the entropy of the state on the algebra, with its electric centre; this and the difference of the
two sides are proved in `LGTLean/Models/YangMills/GaugeAlgebraSectors.lean`.

*Proof.* A gauge transformation is a product of one unitary operator for each link and vertex, so it
is a product of a unitary operator on `B` and one on the other sites, and
`ManyBody.algebraEntropy_invariantAlgebra_le` applies.
-/

open ManyBody MeasureTheory LGT LGT.BoxEntropy
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace ManyBody

/-- An isometry with a right inverse is unitary. The statement belongs in QICLean. -/
theorem mem_unitary_of_isometry_of_mul_eq_one {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] {U W : 𝓗 →L[ℂ] 𝓗} (hU : ∀ x, ‖U x‖ = ‖x‖)
    (h : U * W = 1) : U ∈ unitary (𝓗 →L[ℂ] 𝓗) := by
  have h1 : star U * U = 1 := (U.norm_map_iff_adjoint_comp_self).1 hU
  have h2 : star U = W := by rw [← mul_one (star U), ← h, ← mul_assoc, h1, one_mul]
  exact Unitary.mem_iff.2 ⟨h1, h2 ▸ h⟩

section Extension

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

theorem extendL2_mem_unitary {A A' : Module.End ℂ M} (hA : A ∈ isometrySubmonoid b)
    (hA' : A' ∈ isometrySubmonoid b) (h : A * A' = 1) :
    extendL2 b A ∈ unitary (ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) := by
  have h1 := isL2Bounded_of_mem_isometrySubmonoid hA
  have h2 := isL2Bounded_of_mem_isometrySubmonoid hA'
  have h3 : ∀ {B : Module.End ℂ M}, B ∈ isometrySubmonoid b → ∀ x, ‖extendL2 b B x‖ = ‖x‖ := by
    intro B hB x
    have hB' := isL2Bounded_of_mem_isometrySubmonoid hB
    refine (denseRange_toL2 b).induction_on (p := fun x ↦ ‖extendL2 b B x‖ = ‖x‖) x
      (isClosed_eq (by fun_prop) (by fun_prop)) fun y ↦ ?_
    rw [extendL2_toL2 hB', ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have h4 := hB y y
    rw [← ofReal_norm_toL2_sq, ← ofReal_norm_toL2_sq] at h4
    exact_mod_cast h4
  refine mem_unitary_of_isometry_of_mul_eq_one (h3 hA) (W := extendL2 b A') ?_
  rw [← extendL2_mul zero_le_one h1 h2, h, extendL2_eq_of_toL2 (T := 1) .one fun _ ↦ rfl]

end Extension

end ManyBody

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

/-! ### The gauge field -/

variable (b) in
/-- **The algebra of the gauge-invariant operators on the links of `B`**: the bounded operators on
these links that commute with all gauge transformations. -/
def gaugeAlgebra (Λ : Lattice V E) (B : Finset E) :
    Subalgebra ℂ (ConfigL2 E κ →L[ℂ] ConfigL2 E κ) :=
  invariantAlgebra B (Set.range fun p : V × G ↦ vertexGaugeL2 b Λ p.1 p.2)

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c) (Λ : Lattice V E)

include hb

/-- **A gauge transformation is a product of a unitary operator on the links of `B` and one on the
other links.** -/
theorem IsLinkBasis.vertexGaugeL2_mem_productUnitaries (v : V) (g : G) (B : Finset E) :
    vertexGaugeL2 b Λ v g ∈ productUnitaries B := by
  classical
  set P : Finset E → ConfigL2 E κ →L[ℂ] ConfigL2 E κ := fun S ↦
    (productIsometry S (w := fun e ↦ vertexLink Λ v e g)
      (hb.basisInner_vertexLink Λ v g)).toContinuousLinearMap
  have hP : ∀ S, P S ∈ (configNet E κ).region S := fun S ↦ productIsometry_mem _
  have h1 : vertexGaugeL2 b Λ v g = P B * P Bᶜ := by
    refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
    rw [configNet_mul_apply disjoint_compl_right (hP B) (hP Bᶜ), hb.vertexGaugeL2_ketL2_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_toContinuousLinearMap,
      productIsometry_ketL2_apply, productIsometry_ketL2_apply,
      ite_eq_left fun t ht ↦ (Finset.piecewise_eq_of_notMem B y x ht).symm,
      ite_eq_left fun t ht ↦ Finset.piecewise_eq_of_mem B y x (by simpa using ht),
      ← Finset.prod_mul_prod_compl B]
    congr 1
    · exact Finset.prod_congr rfl fun e he ↦ by rw [Finset.piecewise_eq_of_mem B y x he]
    · exact Finset.prod_congr rfl fun e he ↦ by
        rw [Finset.piecewise_eq_of_notMem B y x (Finset.mem_compl.1 he)]
  have h2 : vertexGaugeL2 b Λ v g * vertexGaugeL2 b Λ v g⁻¹ = 1 := by
    rw [vertexGaugeL2, vertexGaugeL2, ← extendL2_mul zero_le_one (hb.isL2Bounded_vertexGauge Λ v g)
      (hb.isL2Bounded_vertexGauge Λ v g⁻¹), ← map_mul, mul_inv_cancel, map_one,
      extendL2_eq_of_toL2 (T := 1) .one fun _ ↦ rfl]
  have hc : Commute (P B) (P Bᶜ) :=
    (configNet E κ).commute_of_disjoint disjoint_compl_right (hP _) (hP _)
  rw [h1] at h2 ⊢
  have h3 := h2
  rw [hc.eq] at h3
  rw [mul_assoc] at h2 h3
  exact mul_mem (mem_productUnitaries_of_subset subset_rfl (hP B)
    (mem_unitary_of_isometry_of_mul_eq_one (fun x ↦ LinearIsometry.norm_map _ x) h2))
    (mem_productUnitaries_of_disjoint disjoint_compl_left (hP Bᶜ)
      (mem_unitary_of_isometry_of_mul_eq_one (fun x ↦ LinearIsometry.norm_map _ x) h3))

/-- **The entropy of the gauge-invariant operators of a set of links is at most the entropy of the
links.** Let `Ω` be a normalized gauge-invariant vector, for a compact group of matrices on a finite
lattice, and let `B` be a set of links. Then `S(𝒜_B, Ω) ≤ S_B(Ω)`, with the algebra `𝒜_B` of the
bounded operators on the links of `B` that commute with all gauge transformations. -/
theorem IsLinkBasis.algebraEntropy_gaugeAlgebra_le {Ω : ConfigL2 E κ} (hΩ : ‖Ω‖ = 1)
    (hg : ∀ v g, vertexGaugeL2 b Λ v g Ω = Ω) (B : Finset E) :
    algebraEntropy (gaugeAlgebra b Λ B) Ω ≤ configEntropy Ω B := by
  refine algebraEntropy_invariantAlgebra_le ?_ hΩ ?_
  · rintro _ ⟨⟨v, g⟩, rfl⟩
    exact hb.vertexGaugeL2_mem_productUnitaries Λ v g B
  · rintro _ ⟨⟨v, g⟩, rfl⟩
    exact ⟨1, (hg v g).trans (one_smul ℂ Ω).symm⟩

end YangMills

/-! ### The gauge field with matter -/

namespace YangMills.MatterSites

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E]

variable (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm) (Λ : Lattice V E)
  (matter : V → Matter D (Module.End ℂ Mm)) in
/-- **The algebra of the gauge-invariant operators on a set `B` of links and vertices**, the
operators of the matter at the vertices in `B` included. -/
def gaugeAlgebra (B : Finset (E ⊕ V)) :
    Subalgebra ℂ (ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)) :=
  invariantAlgebra B (Set.range (gaugeL2 b bm Λ matter))

variable {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)}

omit [Fintype V] [Fintype E] in
/-- An operator of the gauge field on the link `e` is an operator on this site. -/
theorem extendL2_linkAlg_mem (e : E) {A : Module.End ℂ (Space D)} {C : ℝ}
    (h : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) (linkAlg V b bm e A) C) :
    extendL2 (configBasisL2 (E ⊕ V) (κ × m)) (linkAlg V b bm e A) ∈
      (configNet (E ⊕ V) (κ × m)).region {.inl e} := by
  rw [linkAlg, AlgHom.comp_apply] at h ⊢
  exact extendL2_siteAction_mem _ h

omit [Fintype V] [Fintype E] in
/-- An operator of the matter at the vertex `v` is an operator on this site. -/
theorem extendL2_matterAlg_mem (v : V) {A : Module.End ℂ Mm} {C : ℝ}
    (h : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) (matterAlg E b bm v A) C) :
    extendL2 (configBasisL2 (E ⊕ V) (κ × m)) (matterAlg E b bm v A) ∈
      (configNet (E ⊕ V) (κ × m)).region {.inr v} := by
  rw [matterAlg, AlgHom.comp_apply] at h ⊢
  exact extendL2_siteAction_mem _ h

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))

include hl hr hM

/-- **A gauge transformation is a product of a unitary operator on the links and vertices of `B` and
one on the others.** -/
theorem gaugeL2_mem_productUnitaries (g : V → G) (B : Finset (E ⊕ V)) :
    gaugeL2 b bm Λ matter g ∈ productUnitaries B := by
  let N : Submonoid (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)) :=
    { carrier := {A | A ∈ isometrySubmonoid (configBasisL2 (E ⊕ V) (κ × m)) ∧
        extendL2 (configBasisL2 (E ⊕ V) (κ × m)) A ∈ productUnitaries B}
      one_mem' := ⟨one_mem _, by
        rw [extendL2_eq_of_toL2 (T := 1) .one fun _ ↦ rfl]
        exact one_mem _⟩
      mul_mem' := fun {A A'} hA hA' ↦ ⟨mul_mem hA.1 hA'.1, by
        rw [extendL2_mul zero_le_one (isL2Bounded_of_mem_isometrySubmonoid hA.1)
          (isL2Bounded_of_mem_isometrySubmonoid hA'.1)]
        exact mul_mem hA.2 hA'.2⟩ }
  -- a unitary operator on one site
  have key : ∀ {s : E ⊕ V} {A A' : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)},
      A ∈ isometrySubmonoid (configBasisL2 (E ⊕ V) (κ × m)) →
      A' ∈ isometrySubmonoid (configBasisL2 (E ⊕ V) (κ × m)) → A * A' = 1 →
      extendL2 (configBasisL2 (E ⊕ V) (κ × m)) A ∈ (configNet (E ⊕ V) (κ × m)).region {s} →
      A ∈ N := fun hA hA' h h' ↦
    ⟨hA, mem_productUnitaries_of_singleton B h' (extendL2_mem_unitary hA hA' h)⟩
  have hlink : ∀ e g h, linkAlg V b bm e (leftHom D g * rightHom D h) ∈
      isometrySubmonoid (configBasisL2 (E ⊕ V) (κ × m)) := fun e g h ↦ by
    rw [map_mul]
    exact mul_mem ((isAdjoint_linkAlg e (hl g)).mem_isometrySubmonoid
        (by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]))
      ((isAdjoint_linkAlg e (hr h)).mem_isometrySubmonoid
        (by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]))
  have hvert : ∀ v g, matterAlg E b bm v ((matter v).charge g).val ∈
      isometrySubmonoid (configBasisL2 (E ⊕ V) (κ × m)) := fun v g ↦
    (isAdjoint_matterAlg v ((hM v).charge g)).mem_isometrySubmonoid
      (by rw [← map_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
        map_one])
  refine (gauge_mem_submonoid (Λ := Λ) (matter := matter) N (fun e g h ↦ ?_) (fun v g ↦ ?_) g).2
  · refine key (hlink e g h) (hlink e g⁻¹ h⁻¹) ?_ (extendL2_linkAlg_mem e
      (isL2Bounded_of_mem_isometrySubmonoid (hlink e g h)))
    rw [← map_mul, mul_assoc, ← mul_assoc (rightHom D h), ← (commute_leftHom_rightHom _ _).eq,
      mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one, ← map_mul, mul_inv_cancel, map_one,
      map_one]
  · refine key (hvert v g) (hvert v g⁻¹) ?_ (extendL2_matterAlg_mem v
      (isL2Bounded_of_mem_isometrySubmonoid (hvert v g)))
    rw [← map_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, map_one]

/-- **The entropy of the gauge-invariant operators of a set of links and vertices, with matter**, is
at most the entropy of this set. -/
theorem algebraEntropy_gaugeAlgebra_le {Ω : ConfigL2 (E ⊕ V) (κ × m)} (hΩ : ‖Ω‖ = 1)
    (hg : ∀ g, gaugeL2 b bm Λ matter g Ω = Ω) (B : Finset (E ⊕ V)) :
    algebraEntropy (gaugeAlgebra b bm Λ matter B) Ω ≤ configEntropy Ω B := by
  refine algebraEntropy_invariantAlgebra_le ?_ hΩ ?_
  · rintro _ ⟨g, rfl⟩
    exact gaugeL2_mem_productUnitaries hl hr hM g B
  · rintro _ ⟨g, rfl⟩
    exact ⟨1, (hg g).trans (one_smul ℂ Ω).symm⟩

end YangMills.MatterSites

end LGT

end
