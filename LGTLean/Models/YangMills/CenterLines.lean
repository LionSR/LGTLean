/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.CenterSymmetry
import LGTLean.Models.YangMills.VertexGaugeProducts

/-!
# Open lines of centre translations and static charges

Let `z` be in the centre of the gauge group and `S` a set of vertices of a finite lattice. The gauge
transformation by `z` at the vertices of `S` does not change a link with both ends in `S`; it is the
product of the translations by `z` or `z⁻¹` of the links with one end in `S`
(`LGT.YangMills.centerField`), an 't Hooft loop around `S`. As a product over links it is a product
`T_A F` for every division of these links into a set `A` and the rest.

Let `Ω` be gauge invariant, and let `ψ` have a static charge at a vertex `x ∈ S` on which `z` acts
by the number `ω`, and no other charge in `S`. Then `T_A Ω = F⁻¹ Ω` and `T_A ψ = ω F⁻¹ ψ`. Divide
the links around `S` into `A`, `B` and `C`. If the expectation values in `ψ` and `Ω` differ by at
most `δ₁` for the operators on `A ∪ B` and by at most `δ₂` for those on `B ∪ C`, of norm at most
one, then for every such operator `O` on `B`

`|1 - ω| |⟨Ω, O T_A Ω⟩| ≤ δ₁ + δ₂`

(`LGT.YangMills.IsLinkBasis.norm_inner_centerLine_le`): **if a charge cannot be seen on the two
halves of an annulus around it, then an open 't Hooft line has expectation value zero in `Ω`,
however its ends are dressed.** Conversely, a dressed open line with a nonzero expectation value
makes every such charge visible in the annulus. The gauge group is a compact matrix group, there
is no cutoff, and neither a gap nor the energy of `ψ` enters.

The consequences for the entropy of the annulus, on paper, are in
`docs/conjectures/gap_and_confinement.md`.
-/

open ManyBody MeasureTheory
open scoped TensorProduct Matrix lp InnerProductSpace

noncomputable section

namespace LGT

/-- **Two vectors that an operator maps in the same way up to a factor `ω`.** Let `a Ω = f Ω` and
`a ψ = ω f ψ` with `|ω| ≤ 1`. If the expectation values of `X a` in `Ω` and `ψ` differ by at most
`δ₁`, and those of `X f` by at most `δ₂`, then `|1 - ω| |⟨Ω, X a Ω⟩| ≤ δ₁ + δ₂`. -/
theorem norm_one_sub_mul_inner_le {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    {Ω ψ : 𝓗} {X a f : 𝓗 →L[ℂ] 𝓗} {ω : ℂ} (hω : ‖ω‖ ≤ 1) (hΩ : a Ω = f Ω) (hψ : a ψ = ω • f ψ)
    {δ₁ δ₂ : ℝ} (h1 : ‖⟪Ω, X (a Ω)⟫_ℂ - ⟪ψ, X (a ψ)⟫_ℂ‖ ≤ δ₁)
    (h2 : ‖⟪Ω, X (f Ω)⟫_ℂ - ⟪ψ, X (f ψ)⟫_ℂ‖ ≤ δ₂) :
    ‖1 - ω‖ * ‖⟪Ω, X (a Ω)⟫_ℂ‖ ≤ δ₁ + δ₂ := by
  have h3 : (1 - ω) * ⟪Ω, X (a Ω)⟫_ℂ = (⟪Ω, X (a Ω)⟫_ℂ - ⟪ψ, X (a ψ)⟫_ℂ) -
      ω * (⟪Ω, X (f Ω)⟫_ℂ - ⟪ψ, X (f ψ)⟫_ℂ) := by
    rw [hψ, map_smul, inner_smul_right, hΩ]
    ring
  rw [← norm_mul, h3]
  refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hω).trans h2

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

/-! ### The translations of the links on the square-summable functions -/

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- The right translation by a central element is a left translation. -/
theorem rightHom_eq_leftHom_inv {z : G} (hz : z ∈ Subgroup.center G) :
    rightHom D z = leftHom D z⁻¹ := by
  refine LinearMap.ext fun f ↦ RepFunctions.ext fun h ↦ ?_
  rw [rightHom_apply, leftHom_apply, rightTranslate_apply, leftTranslate_apply, inv_inv,
    Subgroup.mem_center_iff.1 hz h]

variable (b V) in
/-- **The product of the left translations** of the links by `γ_e` on the square-summable functions
of the configurations. -/
def translationL2 (γ : E → G) : ConfigL2 E κ →L[ℂ] ConfigL2 E κ :=
  extendL2 (configBasis b V E) (fullTranslation D V γ)

/-- **The translations of the links by which the central element `z` acts at the vertices of `S`**:
`z` on the links that leave `S`, `z⁻¹` on those that enter it, and `1` on the others. -/
def centerField (Λ : Lattice V E) (S : Finset V) (z : G) (e : E) : G :=
  (if Λ.src e ∈ S then z else 1) * (if Λ.dst e ∈ S then z else 1)⁻¹

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem centerField_eq_one {Λ : Lattice V E} {S : Finset V} {e : E}
    (h : Λ.src e ∈ S ↔ Λ.dst e ∈ S) (z : G) : centerField Λ S z e = 1 := by
  simp only [centerField, h, mul_inv_cancel]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem centerField_insert {Λ : Lattice V E} {S : Finset V} {v : V} (hv : v ∉ S) (z : G) :
    centerField Λ (insert v S) z = centerField Λ {v} z * centerField Λ S z := by
  funext e
  simp only [centerField, Pi.mul_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases h2 : Λ.src e = v <;> by_cases h3 : Λ.dst e = v <;> by_cases h4 : Λ.src e ∈ S <;>
    by_cases h5 : Λ.dst e ∈ S <;> simp_all

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c)

include hb

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [μ.IsOpenPosMeasure] in
theorem IsLinkBasis.basisInner_leftHom (g : G) (f f' : Space D) :
    basisInner b (leftHom D g f) (leftHom D g f') = basisInner b f f' := by
  rw [← hb.haarInner_eq, ← hb.haarInner_eq, haarInner_leftHom]

omit [DecidableEq V] [DecidableEq E] [μ.IsOpenPosMeasure] in
/-- The translations are the product of the isometries of the links in a set outside of which they
are trivial. -/
theorem IsLinkBasis.fullTranslation_toL2 {γ : E → G} {S : Finset E} (hS : ∀ e ∉ S, γ e = 1)
    (x : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    productIsometry S (w := fun e ↦ leftHom D (γ e)) (fun e ↦ hb.basisInner_leftHom (γ e))
      (toL2 (configBasis b V E) x) = toL2 (configBasis b V E) (fullTranslation D V γ x) := by
  classical
  set P := productIsometry S (w := fun e ↦ leftHom D (γ e)) fun e ↦ hb.basisInner_leftHom (γ e)
  have h1 : (P.toLinearMap ∘ₗ toL2 (configBasis b V E)) =
      toL2 (configBasis b V E) ∘ₗ fullTranslation D V γ := by
    refine (configBasis b V E).ext fun y ↦ lp.ext (funext fun x ↦ ?_)
    change P (toL2 (configBasis b V E) (configBasis b V E y)) x =
      toL2 (configBasis b V E) (fullTranslation D V γ (configBasis b V E y)) x
    have h3 : (configBasis b V E).repr (fullTranslation D V γ (configBasis b V E y)) x =
        ∏ e, b.repr (leftHom D (γ e) (b (y e))) (x e) := by
      rw [configBasis_apply, configBasis, Module.Basis.repr_reindex_apply]
      exact repr_fullTranslation b (default, y) (default, x)
    rw [toL2_basis_eq_ketL2, toL2_apply, h3, productIsometry_ketL2_apply]
    have h2 : ∀ e ∉ S, b.repr (leftHom D (γ e) (b (y e))) (x e) =
        if x e = y e then 1 else 0 := fun e he ↦ by
      rw [hS e he, map_one, one_apply_eq_self, Module.Basis.repr_self, Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
    split_ifs with h
    · exact Finset.prod_subset (Finset.subset_univ S) fun e _ he ↦ by
        rw [h2 e he, ite_eq_left (h e he)]
    · push Not at h
      obtain ⟨e, he, hne⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ e) (by rw [h2 e he, ite_eq_right hne])).symm
  exact LinearMap.congr_fun h1 x

omit [DecidableEq V] [DecidableEq E] [μ.IsOpenPosMeasure] in
theorem IsLinkBasis.isL2Bounded_fullTranslation (γ : E → G) :
    IsL2Bounded (configBasis b V E) (fullTranslation D V γ) 1 := fun x ↦ by
  rw [← hb.fullTranslation_toL2 (S := Finset.univ) (fun e he ↦ absurd (Finset.mem_univ e) he),
    LinearIsometry.norm_map, one_mul]

omit [DecidableEq V] [DecidableEq E] [μ.IsOpenPosMeasure] in
theorem IsLinkBasis.translationL2_eq {γ : E → G} {S : Finset E} (hS : ∀ e ∉ S, γ e = 1) :
    translationL2 b V γ = (productIsometry S (w := fun e ↦ leftHom D (γ e))
      fun e ↦ hb.basisInner_leftHom (γ e)).toContinuousLinearMap :=
  extendL2_eq_of_toL2 (hb.isL2Bounded_fullTranslation γ) (hb.fullTranslation_toL2 hS)

omit [DecidableEq V] [DecidableEq E] [μ.IsOpenPosMeasure] in
variable (V) in
/-- **The translations are an operator on the links that are changed.** -/
theorem IsLinkBasis.translationL2_mem {γ : E → G} {S : Finset E} (hS : ∀ e ∉ S, γ e = 1) :
    translationL2 b V γ ∈ (configNet E κ).region S := by
  rw [hb.translationL2_eq hS]
  exact productIsometry_mem _

omit [DecidableEq V] [DecidableEq E] [μ.IsOpenPosMeasure] in
variable (V) in
theorem IsLinkBasis.norm_translationL2_apply (γ : E → G) (f : ConfigL2 E κ) :
    ‖translationL2 b V γ f‖ = ‖f‖ := by
  rw [hb.translationL2_eq (S := Finset.univ) fun e he ↦ absurd (Finset.mem_univ e) he]
  exact LinearIsometry.norm_map _ f

omit [DecidableEq V] [DecidableEq E] [μ.IsOpenPosMeasure] in
variable (V) in
theorem IsLinkBasis.norm_translationL2_le (γ : E → G) : ‖translationL2 b V γ‖ ≤ 1 :=
  norm_extendL2_le zero_le_one (hb.isL2Bounded_fullTranslation γ)

omit [DecidableEq V] [DecidableEq E] [μ.IsOpenPosMeasure] in
variable (V) in
theorem IsLinkBasis.translationL2_mul (γ γ' : E → G) :
    translationL2 b V (γ * γ') = translationL2 b V γ * translationL2 b V γ' := by
  rw [translationL2, translationL2, translationL2,
    ← extendL2_mul zero_le_one (hb.isL2Bounded_fullTranslation γ)
      (hb.isL2Bounded_fullTranslation γ')]
  congr 1
  rw [fullTranslation, fullTranslation, fullTranslation, ← LinearMap.lTensor_mul, linkTranslation,
    linkTranslation, linkTranslation, ← PiTensorProduct.map_mul]
  congr 2
  exact funext fun e ↦ map_mul _ _ _

omit [DecidableEq V] [DecidableEq E] [μ.IsOpenPosMeasure] in
variable (V) in
theorem IsLinkBasis.translationL2_one : translationL2 b V (1 : E → G) = 1 := by
  refine extendL2_eq_of_toL2 (hb.isL2Bounded_fullTranslation 1) fun x ↦ ?_
  have h1 : fullTranslation D V (1 : E → G) = 1 := by
    rw [fullTranslation, linkTranslation]
    simp only [Pi.one_apply, map_one]
    rw [PiTensorProduct.map_one]
    exact LinearMap.lTensor_id _ _
  rw [h1]
  rfl

/-! ### The gauge transformations by a central element -/

/-- **A gauge transformation by a central element at one vertex** translates the links that leave
the vertex by `z` and those that enter it by `z⁻¹`. -/
theorem IsLinkBasis.vertexGaugeL2_eq_translationL2 (Λ : Lattice V E) (v : V) {z : G}
    (hz : z ∈ Subgroup.center G) :
    vertexGaugeL2 b Λ v z = translationL2 b V (centerField Λ {v} z) := by
  classical
  have hS : ∀ e ∉ (Finset.univ : Finset E), centerField Λ {v} z e = 1 := fun e he ↦
    absurd (Finset.mem_univ e) he
  refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
  rw [hb.vertexGaugeL2_ketL2_apply, hb.translationL2_eq hS,
    LinearIsometry.coe_toContinuousLinearMap, productIsometry_ketL2_apply,
    ite_eq_left fun e he ↦ absurd (Finset.mem_univ e) he]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have h1 : (Pi.mulSingle v z : V → G) (Λ.dst e) ∈ Subgroup.center G := by
    rcases eq_or_ne (Λ.dst e) v with h | h
    · rwa [h, Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne h]
      exact one_mem _
  rw [vertexLink, rightHom_eq_leftHom_inv h1, ← map_mul]
  simp only [centerField, Finset.mem_singleton, Pi.mulSingle_apply]

/-- **The Gauss law for the centre.** If `z` acts by the number `ω` at the vertex `x ∈ S` and
trivially at the other vertices of `S`, then the translations around `S` multiply `ψ` by `ω`. -/
theorem IsLinkBasis.translationL2_centerField_apply (Λ : Lattice V E) {z : G}
    (hz : z ∈ Subgroup.center G) {S : Finset V} {x : V} (hx : x ∈ S) {ψ : ConfigL2 E κ} {ω : ℂ}
    (hψx : vertexGaugeL2 b Λ x z ψ = ω • ψ) (hψ : ∀ v ∈ S, v ≠ x → vertexGaugeL2 b Λ v z ψ = ψ) :
    translationL2 b V (centerField Λ S z) ψ = ω • ψ := by
  have h1 : ∀ S' : Finset V, (∀ v ∈ S', v ∈ S ∧ v ≠ x) →
      translationL2 b V (centerField Λ S' z) ψ = ψ := fun S' ↦ by
    induction S' using Finset.induction_on with
    | empty =>
      intro _
      have h2 : centerField Λ ∅ z = 1 := funext fun e ↦ centerField_eq_one (by simp) z
      rw [h2, hb.translationL2_one V, one_apply_eq_self]
    | insert v S' hv ih =>
      intro h
      have h3 := h v (Finset.mem_insert_self v S')
      rw [centerField_insert hv, hb.translationL2_mul V, mul_apply_eq_comp,
        ih fun w hw ↦ h w (Finset.mem_insert_of_mem hw), ← hb.vertexGaugeL2_eq_translationL2 Λ v hz,
        hψ v h3.1 h3.2]
  rw [← Finset.insert_erase hx, centerField_insert (Finset.notMem_erase x S),
    hb.translationL2_mul V, mul_apply_eq_comp,
    h1 _ fun v hv ↦ ⟨Finset.mem_of_mem_erase hv, Finset.ne_of_mem_erase hv⟩,
    ← hb.vertexGaugeL2_eq_translationL2 Λ x hz, hψx]

/-- **An open 't Hooft line vanishes if a charge is invisible on the halves of an annulus.** Let `Ω`
be gauge invariant, and let `ψ ≠ 0` have a static charge at `x ∈ S` on which the central element
`z` acts by `ω`, and no other charge in `S`. Let every link with exactly one end in `S` belong to
one of the sets `A`, `B`, `C`. If the expectation values of the operators of norm at most one in `Ω`
and `ψ` differ by at most `δ₁` on `A ∪ B` and at most `δ₂` on `B ∪ C`, then for the product `T_A` of
the translations of the links in `A` by which `z` acts on `S`, and for every operator `O` on `B`
with `‖O‖ ≤ 1`,

`|1 - ω| |⟨Ω, O T_A Ω⟩| ≤ δ₁ + δ₂`. -/
theorem IsLinkBasis.norm_inner_centerLine_le (Λ : Lattice V E) {z : G}
    (hz : z ∈ Subgroup.center G) {S : Finset V} {x : V} (hx : x ∈ S) {A B C : Finset E}
    (hS : ∀ e, ¬ (Λ.src e ∈ S ↔ Λ.dst e ∈ S) → e ∈ A ∪ B ∪ C) {Ω ψ : ConfigL2 E κ}
    (hΩ : ∀ v ∈ S, vertexGaugeL2 b Λ v z Ω = Ω) (hψ0 : ψ ≠ 0) {ω : ℂ}
    (hψx : vertexGaugeL2 b Λ x z ψ = ω • ψ) (hψ : ∀ v ∈ S, v ≠ x → vertexGaugeL2 b Λ v z ψ = ψ)
    {δ₁ δ₂ : ℝ}
    (h1 : ∀ X ∈ (configNet E κ).region (A ∪ B), ‖X‖ ≤ 1 → ‖⟪Ω, X Ω⟫_ℂ - ⟪ψ, X ψ⟫_ℂ‖ ≤ δ₁)
    (h2 : ∀ X ∈ (configNet E κ).region (B ∪ C), ‖X‖ ≤ 1 → ‖⟪Ω, X Ω⟫_ℂ - ⟪ψ, X ψ⟫_ℂ‖ ≤ δ₂)
    {O : ConfigL2 E κ →L[ℂ] ConfigL2 E κ} (hO : O ∈ (configNet E κ).region B) (hO1 : ‖O‖ ≤ 1) :
    ‖1 - ω‖ * ‖⟪Ω, O (translationL2 b V
      (fun e ↦ if e ∈ A then centerField Λ S z e else 1) Ω)⟫_ℂ‖ ≤ δ₁ + δ₂ := by
  set γ : E → G := fun e ↦ if e ∈ A then centerField Λ S z e else 1 with hγ
  set γ' : E → G := fun e ↦ if e ∈ A then 1 else (centerField Λ S z e)⁻¹ with hγ'
  have h3 : γ = γ' * centerField Λ S z := funext fun e ↦ by
    simp only [hγ, hγ', Pi.mul_apply]
    split_ifs <;> simp
  have h4 : translationL2 b V γ ∈ (configNet E κ).region A :=
    hb.translationL2_mem V fun e he ↦ ite_eq_right he
  have h5 : translationL2 b V γ' ∈ (configNet E κ).region (B ∪ C) := by
    refine hb.translationL2_mem V fun e he ↦ ?_
    simp only [hγ']
    split_ifs with hA
    · rfl
    · rw [centerField_eq_one (by_contra fun h ↦ ?_), inv_one]
      have := hS e h
      simp only [Finset.mem_union, not_or] at this he
      tauto
  have h6 {φ : ConfigL2 E κ} {ζ : ℂ} (h : translationL2 b V (centerField Λ S z) φ = ζ • φ) :
      translationL2 b V γ φ = ζ • translationL2 b V γ' φ := by
    rw [h3, hb.translationL2_mul V, mul_apply_eq_comp, h, map_smul]
  have h7 := hb.translationL2_centerField_apply Λ hz hx hψx hψ
  have h8 : ‖ω‖ ≤ 1 := by
    have h9 := hb.norm_translationL2_apply V (centerField Λ S z) ψ
    rw [h7, norm_smul] at h9
    exact ((mul_eq_right₀ (norm_ne_zero_iff.2 hψ0)).1 h9).le
  have h10 (η : E → G) : ‖O * translationL2 b V η‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_mul hO1 (hb.norm_translationL2_le V η)
      (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  refine norm_one_sub_mul_inner_le h8 (f := translationL2 b V γ') ?_ (h6 h7)
    (h1 (O * translationL2 b V γ) ?_ (h10 γ)) (h2 (O * translationL2 b V γ') ?_ (h10 γ'))
  · rw [h6 (ζ := 1), one_smul]
    exact hb.translationL2_centerField_apply Λ hz hx (by rw [hΩ x hx, one_smul])
      fun v hv _ ↦ hΩ v hv
  · exact mul_mem ((configNet E κ).mono Finset.subset_union_right hO)
      ((configNet E κ).mono Finset.subset_union_left h4)
  · exact mul_mem ((configNet E κ).mono Finset.subset_union_left hO) h5

end YangMills

end LGT
