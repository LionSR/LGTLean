/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Entropy.MutualInformationPerturbation
import QICLean.ManyBody.Entropy.SumSitesProduct
import QICLean.ManyBody.Sites.Relabel

/-!
# States of two regions close to a product state

For a unit vector `ψ` of a finite system with arbitrary sites and disjoint regions `X`, `J` with the
union `D`, we say that the state of `ψ` on `D` is **within `δ` of a product state**
(`ManyBody.IsNearProduct`) if there are states `α` on `X` and `β` on `J` with trace distance at most
`δ` between `ρ_D` and `α ⊗ β`. No dimension enters. We show:

* `ManyBody.IsNearProduct.regionMutualInformation_le`: then `I(X : J) ≤ 8 √δ log(e dim X)`;
* `ManyBody.isNearProduct_of_supported_unitary`: this holds for `φ` if a unitary supported away from
  `D` moves `φ` to within `δ` of a vector whose state on `D` is a product;
* `ManyBody.isNearProduct_sumSitesProduct`: the state of `f ⊗ g` on a region of the sites of `f` and
  a region of the sites of `g` is a product;
* `ManyBody.IsNearProduct.of_relabel`, `ManyBody.IsNearProduct.of_sumSitesProduct`: the property
  under bijections of the sites, and after removing sites in a product state.

This file mentions no gauge theory and belongs in QICLean.
-/

open Matrix
open scoped InnerProductSpace ComplexOrder MatrixOrder Kronecker

noncomputable section

namespace ManyBody

section Def

variable {V : Type*} [Fintype V] [DecidableEq V] {β : V → Type*} [∀ v, Fintype (β v)]
  [∀ v, DecidableEq (β v)]

/-- The part of a configuration of `D` on a smaller region. -/
def restrictRegion {X D : Finset V} (h : X ⊆ D) (a : RegionConfig β D) : RegionConfig β X :=
  fun v ↦ a ⟨v.val, h v.property⟩

/-- The matrix `α ⊗ γ` on the configurations of a region that contains the two regions. -/
def productMatrix {D X J : Finset V} (hX : X ⊆ D) (hJ : J ⊆ D)
    (α : Matrix (RegionConfig β X) (RegionConfig β X) ℂ)
    (γ : Matrix (RegionConfig β J) (RegionConfig β J) ℂ) :
    Matrix (RegionConfig β D) (RegionConfig β D) ℂ :=
  Matrix.of fun a b ↦ α (restrictRegion hX a) (restrictRegion hX b) *
    γ (restrictRegion hJ a) (restrictRegion hJ b)

/-- **The state of `ψ` on `D = X ∪ J` is within trace distance `δ` of a product state** `α ⊗ γ`. -/
def IsNearProduct (ψ : EuclideanSpace ℂ (∀ v, β v)) (D X J : Finset V) (δ : ℝ) : Prop :=
  ∃ (hX : X ⊆ D) (hJ : J ⊆ D) (α : Matrix (RegionConfig β X) (RegionConfig β X) ℂ)
    (γ : Matrix (RegionConfig β J) (RegionConfig β J) ℂ), α.PosSemidef ∧ γ.PosSemidef ∧
      α.trace = 1 ∧ γ.trace = 1 ∧ traceDistance (regionState ψ D) (productMatrix hX hJ α γ) ≤ δ

theorem IsNearProduct.mono {ψ : EuclideanSpace ℂ (∀ v, β v)} {D X J : Finset V} {δ δ' : ℝ}
    (h : IsNearProduct ψ D X J δ) (hδ : δ ≤ δ') : IsNearProduct ψ D X J δ' := by
  obtain ⟨hX, hJ, α, γ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨hX, hJ, α, γ, h1, h2, h3, h4, h5.trans hδ⟩

omit [Fintype V] [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)] in
theorem productMatrix_eq_submatrix {X J : Finset V} (h : Disjoint X J)
    (α : Matrix (RegionConfig β X) (RegionConfig β X) ℂ)
    (γ : Matrix (RegionConfig β J) (RegionConfig β J) ℂ) :
    productMatrix (Finset.subset_union_left (s₂ := J)) Finset.subset_union_right α γ =
      (α ⊗ₖ γ).submatrix (regionUnionEquiv (β := β) h) (regionUnionEquiv (β := β) h) := rfl

/-- **The mutual information of a state close to a product**: `I(X : J) ≤ 8 √δ log(e dim X)`. -/
theorem IsNearProduct.regionMutualInformation_le {ψ : EuclideanSpace ℂ (∀ v, β v)} (hψ : ‖ψ‖ = 1)
    {X J : Finset V} (hXJ : Disjoint X J) {δ : ℝ} (h : IsNearProduct ψ (X ∪ J) X J δ) :
    regionMutualInformation ψ X J ≤
      8 * √δ * Real.log (Real.exp 1 * Fintype.card (RegionConfig β X)) := by
  obtain ⟨hX₀, hJ₀, α, γ, hα, hγ, hα1, hγ1, hd⟩ := h
  set e := (regionUnionEquiv (β := β) hXJ).symm with he
  set ρ := (regionState ψ (X ∪ J)).submatrix e e with hρdef
  have hρ : ρ.PosSemidef := (regionState_posSemidef (X ∪ J) ψ).submatrix _
  have hσ : (α ⊗ₖ γ).PosSemidef := hα.kronecker hγ
  have hρ1 : ρ.trace = 1 := by
    rw [hρdef, trace_submatrix_equiv]; exact trace_regionState_eq_one hψ
  have hσ1 : (α ⊗ₖ γ).trace = 1 := by rw [trace_kronecker, hα1, hγ1, one_mul]
  have hdist : traceDistance ρ (α ⊗ₖ γ) ≤ δ := by
    refine le_trans (le_of_eq ?_) hd
    have h1 : α ⊗ₖ γ = (productMatrix (Finset.subset_union_left (s₂ := J))
        Finset.subset_union_right α γ).submatrix e e := by
      rw [productMatrix_eq_submatrix hXJ, submatrix_submatrix, he, Equiv.self_comp_symm,
        submatrix_id_id]
    rw [h1, hρdef]
    exact traceDistance_submatrix_equiv e (regionState_isHermitian _ ψ)
      (by rw [productMatrix_eq_submatrix hXJ]; exact (hσ.submatrix _).isHermitian)
  have hcont := Entropy.abs_mutualInformation_sub_le_sqrt hρ hσ hρ1 hσ1
  have hX : partialTraceRight ρ = regionState ψ X :=
    partialTraceRight_regionMatrix_union β _ X J hXJ
  have hJ : partialTraceLeft ρ = regionState ψ J := partialTraceLeft_regionMatrix_union β _ X J hXJ
  have hα' : partialTraceRight (α ⊗ₖ γ) = α := by
    ext i j
    simp only [partialTraceRight_apply, kroneckerMap_apply]
    rw [← Finset.mul_sum]
    exact (congrArg (α i j * ·) hγ1).trans (mul_one _)
  have hγ' : partialTraceLeft (α ⊗ₖ γ) = γ := by
    ext i j
    simp only [partialTraceLeft_apply, kroneckerMap_apply]
    rw [← Finset.sum_mul]
    exact (congrArg (· * γ i j) hα1).trans (one_mul _)
  rw [vonNeumannEntropy_congr hα' _ hα.isHermitian, vonNeumannEntropy_congr hγ' _ hγ.isHermitian,
    vonNeumannEntropy_kronecker hα hγ hα1 hγ1, sub_self, sub_zero,
    vonNeumannEntropy_congr hX _ (regionState_isHermitian X ψ),
    vonNeumannEntropy_congr hJ _ (regionState_isHermitian J ψ)] at hcont
  have hS : vonNeumannEntropy ρ hρ.isHermitian = regionEntropy ψ (X ∪ J) :=
    vonNeumannEntropy_submatrix_equiv e _ (regionState_isHermitian _ ψ)
  rw [hS] at hcont
  have hne : Nonempty (RegionConfig β X) :=
    Entropy.Matrix.PosSemidef.nonempty_of_trace_eq_one hα1
  have hlog : 0 ≤ Real.log (Real.exp 1 * Fintype.card (RegionConfig β X)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one)
      (Nat.one_le_cast.mpr Fintype.card_pos))
  refine (le_abs_self _).trans (hcont.trans ?_)
  gcongr

/-- **A unitary supported away from `D`** that moves `φ` to within `δ` of a unit vector `η`, whose
state on `D` is a product. -/
theorem isNearProduct_of_supported_unitary {φ η : EuclideanSpace ℂ (∀ v, β v)} (hφ : ‖φ‖ = 1)
    (hη : ‖η‖ = 1) {D X J S : Finset V} (hS : Disjoint S D)
    {U : Matrix (∀ v, β v) (∀ v, β v) ℂ} (hU : U ∈ supportedOperators β S) (hUu : Uᴴ * U = 1)
    (hprod : ∃ (hX : X ⊆ D) (hJ : J ⊆ D),
      regionState η D = productMatrix hX hJ (regionState η X) (regionState η J)) :
    IsNearProduct φ D X J ‖toEuclideanLin U φ - η‖ := by
  obtain ⟨hX, hJ, h1⟩ := hprod
  refine ⟨hX, hJ, _, _, regionState_posSemidef _ _, regionState_posSemidef _ _,
    trace_regionState_eq_one hη, trace_regionState_eq_one hη, ?_⟩
  have hstate := regionState_toEuclideanLin_of_mem_supportedOperators hS hU hUu φ
  have hψ : ‖toEuclideanLin U φ‖ = 1 := by
    have h := congrArg Matrix.trace hstate
    rw [trace_regionState, trace_regionState, hφ] at h
    have h' : ‖toEuclideanLin U φ‖ ^ 2 = 1 ^ 2 := by exact_mod_cast h
    nlinarith [norm_nonneg (toEuclideanLin U φ), sq_nonneg (‖toEuclideanLin U φ‖ - 1)]
  rw [← h1, ← hstate]
  exact (traceDistance_regionState_le β _ _ hψ hη D).trans
    (traceDistance_vecMulVec_le_norm_sub hψ hη)

end Def

/-! ### Bijections of the sites -/

section Relabel

variable {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
  {X : V → Type*} {X' : V' → Type*} [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
  [∀ v, DecidableEq (X v)] [∀ v, DecidableEq (X' v)]

omit [Fintype V] [Fintype V'] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
  [∀ v, DecidableEq (X v)] [∀ v, DecidableEq (X' v)] [DecidableEq V] [DecidableEq V'] in
theorem regionConfigurationEquiv_apply (D : Finset V) (D' : Finset V') (e : V ≃ V')
    (hD : ∀ v, v ∈ D ↔ e v ∈ D') (f : ∀ v, X v ≃ X' (e v)) (a : RegionConfig X D) (v : V)
    (hv : v ∈ D) : regionConfigurationEquiv D D' e hD f a ⟨e v, (hD v).1 hv⟩ = f v (a ⟨v, hv⟩) :=
  Equiv.piCongr_apply_apply (Z := fun w : {w // w ∈ D'} ↦ X' w.val) (e.subtypeEquiv hD)
    (fun v ↦ f v.val) a ⟨v, hv⟩

/-- A state close to a product, under bijections of the sites and of their states. -/
theorem IsNearProduct.of_relabel {Ω : EuclideanSpace ℂ (Config X)} (e : V ≃ V')
    (f : ∀ v, X v ≃ X' (e v)) {D Y J : Finset V} {D' Y' J' : Finset V'}
    (hD : ∀ v, v ∈ D ↔ e v ∈ D') (hY : ∀ v, v ∈ Y ↔ e v ∈ Y') (hJ : ∀ v, v ∈ J ↔ e v ∈ J') {δ : ℝ}
    (h : IsNearProduct (relabelVector e f Ω) D' Y' J' δ) : IsNearProduct Ω D Y J δ := by
  obtain ⟨hY', hJ', α, γ, hα, hγ, hα1, hγ1, hd⟩ := h
  have hYD : Y ⊆ D := fun v hv ↦ (hD v).2 (hY' ((hY v).1 hv))
  have hJD : J ⊆ D := fun v hv ↦ (hD v).2 (hJ' ((hJ v).1 hv))
  set rD := regionConfigurationEquiv D D' e hD f
  set rY := regionConfigurationEquiv Y Y' e hY f
  set rJ := regionConfigurationEquiv J J' e hJ f
  have hres : ∀ {Z : Finset V} {Z' : Finset V'} (hZ : ∀ v, v ∈ Z ↔ e v ∈ Z') (hZD : Z ⊆ D)
      (hZD' : Z' ⊆ D') (a : RegionConfig X D), restrictRegion hZD' (rD a) =
        regionConfigurationEquiv Z Z' e hZ f (restrictRegion hZD a) := by
    intro Z Z' hZ hZD hZD' a
    funext w
    obtain ⟨w, hw⟩ := w
    obtain ⟨v, rfl⟩ := e.surjective w
    have hv : v ∈ Z := (hZ v).2 hw
    exact (regionConfigurationEquiv_apply D D' e hD f a v (hZD hv)).trans
      (regionConfigurationEquiv_apply Z Z' e hZ f (restrictRegion hZD a) v hv).symm
  refine ⟨hYD, hJD, α.submatrix rY rY, γ.submatrix rJ rJ, hα.submatrix _, hγ.submatrix _,
    by rw [trace_submatrix_equiv, hα1], by rw [trace_submatrix_equiv, hγ1], ?_⟩
  refine le_trans (le_of_eq ?_) hd
  have h1 : regionState Ω D = (regionState (relabelVector e f Ω) D').submatrix rD rD := by
    rw [regionState_relabel D D' e hD f Ω, submatrix_submatrix, Equiv.symm_comp_self,
      submatrix_id_id]
  have h2 : productMatrix hYD hJD (α.submatrix rY rY) (γ.submatrix rJ rJ) =
      (productMatrix hY' hJ' α γ).submatrix rD rD := by
    ext a b
    simp only [productMatrix, of_apply, submatrix_apply, hres hY hYD hY', hres hJ hJD hJ']
    rfl
  rw [h1, h2]
  refine traceDistance_submatrix_equiv rD (regionState_isHermitian _ _) ?_
  ext a b
  simp only [productMatrix, conjTranspose_apply, of_apply, star_mul']
  rw [hα.isHermitian.apply, hγ.isHermitian.apply]

end Relabel

/-! ### Product vectors on two sets of sites -/

section SumSites

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {X : A ⊕ B → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

omit [∀ v, DecidableEq (X v)] in
/-- The state on no site. -/
theorem regionState_empty_apply {V : Type*} [Fintype V] [DecidableEq V] {β : V → Type*}
    [∀ v, Fintype (β v)] {ψ : EuclideanSpace ℂ (∀ v, β v)} (hψ : ‖ψ‖ = 1)
    (a b : RegionConfig β (∅ : Finset V)) : regionState ψ ∅ a b = 1 := by
  have : Unique (RegionConfig β (∅ : Finset V)) :=
    { default := fun v ↦ absurd v.property (Finset.notMem_empty _)
      uniq := fun _ ↦ funext fun v ↦ absurd v.property (Finset.notMem_empty _) }
  have h1 := trace_regionState_eq_one hψ (D := (∅ : Finset V))
  rw [Matrix.trace, Fintype.sum_unique] at h1
  rw [Subsingleton.elim a default, Subsingleton.elim b default]
  exact h1

/-- The case of two empty regions. -/
theorem isNearProduct_empty {V : Type*} [Fintype V] [DecidableEq V] {β : V → Type*}
    [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)] {ψ : EuclideanSpace ℂ (∀ v, β v)} (hψ : ‖ψ‖ = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) : IsNearProduct ψ ∅ ∅ ∅ δ := by
  refine ⟨le_rfl, le_rfl, _, _, regionState_posSemidef _ ψ, regionState_posSemidef _ ψ,
    trace_regionState_eq_one hψ, trace_regionState_eq_one hψ, ?_⟩
  have h1 : productMatrix le_rfl le_rfl (regionState ψ ∅) (regionState ψ ∅) = regionState ψ ∅ := by
    ext a b
    simp only [productMatrix, of_apply, regionState_empty_apply hψ, mul_one]
  rw [h1, traceDistance_eq_traceNorm, sub_self, traceNorm_zero, zero_div]
  exact hδ

variable {f : EuclideanSpace ℂ ((a : A) → X (.inl a))}
  {g : EuclideanSpace ℂ ((b : B) → X (.inr b))} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)

omit [∀ v, DecidableEq (X v)] in
include hf hg in
/-- **The state of `f ⊗ g` on regions of the two sets of sites is a product.** -/
theorem isNearProduct_sumSitesProduct (R : Finset A) (T : Finset B) :
    ∃ (hT : (∅ : Finset A).disjSum T ⊆ R.disjSum T) (hR : R.disjSum (∅ : Finset B) ⊆ R.disjSum T),
      regionState (sumSitesProduct f g) (R.disjSum T) = productMatrix hT hR
        (regionState (sumSitesProduct f g) ((∅ : Finset A).disjSum T))
        (regionState (sumSitesProduct f g) (R.disjSum ∅)) := by
  refine ⟨Finset.disjSum_mono (Finset.empty_subset _) le_rfl,
    Finset.disjSum_mono le_rfl (Finset.empty_subset _), ?_⟩
  ext a b
  simp only [productMatrix, of_apply, regionState_sumSitesProduct, submatrix_apply,
    kroneckerMap_apply, regionState_empty_apply hf, regionState_empty_apply hg, one_mul, mul_one]
  exact mul_comm _ _

include hg in
/-- Sites in a product state can be removed. -/
theorem IsNearProduct.of_sumSitesProduct {D Y J : Finset A} {δ : ℝ}
    (h : IsNearProduct (sumSitesProduct f g) (D.disjSum ∅) (Y.disjSum ∅) (J.disjSum ∅) δ) :
    IsNearProduct f D Y J δ := by
  obtain ⟨hY', hJ', α, γ, hα, hγ, hα1, hγ1, hd⟩ := h
  have hsub : ∀ {Z : Finset A}, Z.disjSum (∅ : Finset B) ⊆ D.disjSum ∅ → Z ⊆ D := fun h v hv ↦
    Finset.inl_mem_disjSum.1 (h (Finset.inl_mem_disjSum.2 hv))
  let u : RegionConfig (fun b ↦ X (.inr b)) (∅ : Finset B) :=
    fun v ↦ absurd v.property (Finset.notMem_empty _)
  have hu : ∀ w : RegionConfig (fun b ↦ X (.inr b)) (∅ : Finset B), w = u := fun w ↦
    funext fun v ↦ absurd v.property (Finset.notMem_empty _)
  let r : ∀ Z : Finset A, RegionConfig (fun a ↦ X (.inl a)) Z ≃
      RegionConfig X (Z.disjSum (∅ : Finset B)) := fun Z ↦
    { toFun := fun a ↦ (disjSumEquiv Z ∅).symm (a, u)
      invFun := fun c ↦ (disjSumEquiv Z ∅ c).1
      left_inv := fun a ↦
        congrArg Prod.fst ((disjSumEquiv Z (∅ : Finset B)).apply_symm_apply (a, u))
      right_inv := fun c ↦ by
        rw [Equiv.symm_apply_eq]
        exact Prod.ext rfl (hu _).symm }
  have hres : ∀ {Z : Finset A} (hZ : Z ⊆ D) (hZ' : Z.disjSum (∅ : Finset B) ⊆ D.disjSum ∅) a,
      restrictRegion hZ' (r D a) = r Z (restrictRegion hZ a) := by
    intro Z hZ hZ' a
    refine (disjSumEquiv Z ∅).injective (Prod.ext ?_ ((hu _).trans (hu _).symm))
    rw [show disjSumEquiv Z ∅ (r Z (restrictRegion hZ a)) = _ from Equiv.apply_symm_apply _ _]
    rfl
  refine ⟨hsub hY', hsub hJ', α.submatrix (r Y) (r Y), γ.submatrix (r J) (r J), hα.submatrix _,
    hγ.submatrix _, by rw [trace_submatrix_equiv, hα1], by rw [trace_submatrix_equiv, hγ1], ?_⟩
  refine le_trans (le_of_eq ?_) hd
  have h1 : regionState f D =
      (regionState (sumSitesProduct f g) (D.disjSum ∅)).submatrix (r D) (r D) := by
    ext a b
    rw [regionState_sumSitesProduct, submatrix_apply, submatrix_apply, kroneckerMap_apply,
      regionState_empty_apply hg, mul_one]
    change _ = regionState f D ((disjSumEquiv D ∅) ((disjSumEquiv D ∅).symm (a, u))).1
      ((disjSumEquiv D ∅) ((disjSumEquiv D ∅).symm (b, u))).1
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h2 : productMatrix (hsub hY') (hsub hJ') (α.submatrix (r Y) (r Y))
      (γ.submatrix (r J) (r J)) = (productMatrix hY' hJ' α γ).submatrix (r D) (r D) := by
    ext a b
    simp only [productMatrix, of_apply, submatrix_apply, hres (hsub hY') hY',
      hres (hsub hJ') hJ']
  rw [h1, h2]
  refine traceDistance_submatrix_equiv (r D) (regionState_isHermitian _ _) ?_
  ext a b
  simp only [productMatrix, conjTranspose_apply, of_apply, star_mul']
  rw [hα.isHermitian.apply, hγ.isHermitian.apply]

end SumSites

end ManyBody

end
