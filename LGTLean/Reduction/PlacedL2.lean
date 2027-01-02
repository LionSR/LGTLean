/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AverageGain
import LGTLean.Realization.ProductL2
import LGTLean.Reduction.PlacedAmpliation

/-!
# Operators on `L²(G^E)` as operators on the sites of a larger system

Let `μ` be a probability measure on `G`, for instance the Haar measure of a compact group, and
`b_k`, `k ∈ κ`, a Hilbert basis of `L²(G)`. The products of the `b_k` are a Hilbert basis of
`L²(G^E)`, so that this space is `ℓ²(E → κ)` (`LGT.PlacedL2.coords`), and the operators on it are
operators on `ℓ²(E → κ)` (`LGT.PlacedL2.coordOp`). Let `η : E ↪ E'` place the sites `E` in `E'`.

* `LGT.PlacedL2.coordOp_eq_placeOp`: **let `T f = φ · (f ∘ α)` on `L²(G^E)`, with a bounded function
  `φ` and a map `α` of `G^E` that preserves the measure, and let `T'` act on `L²(G^E')` in the same
  way on the variables of `E`. Then `T'` is the placed operator `T ⊗ 1`.**
* `LGT.PlacedL2.coordOp_supportedL2`: so the projection on the functions that vanish unless the
  variables of `E` are in a set `S ⊆ G^E` is placed from `L²(G^E)`.
* `LGT.PlacedL2.coordOp_invariantL2`: and the same holds for the projection on the functions that
  are invariant under transformations of the variables of `E`.

The file mentions no gauge theory.
-/

open Function MeasureTheory ManyBody
open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace LGT.PlacedL2

variable {G κ : Type*} [MeasurableSpace G] {μ : Measure G} [IsProbabilityMeasure μ]
  (b : HilbertBasis κ ℂ (Lp ℂ 2 μ)) {E E' : Type*} [Fintype E] [Fintype E']

/-! ### Coordinates -/

variable (E) in
/-- **The coordinates** of the functions in `L²(G^E)` in the basis of the products. -/
def coords : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) ≃ₗᵢ[ℂ] ConfigL2 E κ :=
  (HilbertBasis.piL2 fun _ : E ↦ b).repr

/-- The product of basis functions. -/
def prodBasis (x : E → κ) : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) := L2.piProd fun e ↦ b (x e)

theorem coords_apply (f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) (x : E → κ) :
    coords b E f x = ⟪prodBasis b x, f⟫_ℂ := by
  rw [coords, HilbertBasis.repr_apply_apply, HilbertBasis.piL2_apply]
  rfl

theorem coords_symm_ketL2 (x : E → κ) : (coords b E).symm (ketL2 x) = prodBasis b x := by
  classical
  have h1 := (HilbertBasis.piL2 fun _ : E ↦ b).repr_symm_single x
  rw [HilbertBasis.piL2_apply] at h1
  refine Eq.trans ?_ h1
  refine congrArg _ (lp.ext (funext fun y ↦ ?_))
  rw [ketL2_apply]
  by_cases h : y = x
  · subst h; simp
  · simp [h]

variable (E) in
/-- **An operator on `L²(G^E)` in coordinates.** -/
def coordOp :
    (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) ≃⋆ₐ[ℂ]
    (ConfigL2 E κ →L[ℂ] ConfigL2 E κ) := (coords b E).conjStarAlgEquiv

theorem coordOp_coords
    (T : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ))
    (f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :
    coordOp b E T (coords b E f) = coords b E (T f) := by
  rw [coordOp, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]

theorem coordOp_ketL2_apply
    (T : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) (x y : E → κ) :
    coordOp b E T (ketL2 y) x = ⟪prodBasis b x, T (prodBasis b y)⟫_ℂ := by
  rw [coordOp, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, coords_symm_ketL2, coords_apply]

/-! ### Some of the variables -/

variable (η : E ↪ E')

open scoped Classical in
/-- A configuration as a pair: the variables outside of the image of `η`, and those of `E`. -/
def splitEquiv : (E' → G) ≃ᵐ ({s // s ∉ Set.range η} → G) × (E → G) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E' ↦ G) (· ∉ Set.range η)).trans
    (.prodCongr (.refl _) (MeasurableEquiv.piCongrLeft (fun _ : {s // ¬ s ∉ Set.range η} ↦ G)
      ((Equiv.ofInjective η η.injective).trans (Equiv.subtypeEquivRight fun _ ↦
        not_not.symm))).symm)

open scoped Classical in
/-- The two parts are independent. -/
theorem measurePreserving_splitEquiv : MeasurePreserving (splitEquiv (G := G) η)
    (Measure.pi fun _ ↦ μ) ((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ : E ↦ μ)) :=
  ((MeasurePreserving.id _).prod (measurePreserving_piCongrLeft
    (fun _ : {s // ¬ s ∉ Set.range η} ↦ μ) _).symm).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : E' ↦ μ) (· ∉ Set.range η))

open scoped Classical in
theorem prod_compl_mul_prod_range (h : E' → ℂ) :
    (∏ s : {s // s ∉ Set.range η}, h s) * ∏ e, h (η e) = ∏ e, h e := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∉ Set.range η) h]
  congr 1
  exact Fintype.prod_equiv ((Equiv.ofInjective η η.injective).trans
    (Equiv.subtypeEquivRight fun s ↦ not_not.symm)) _ _ fun e ↦ rfl

open scoped Classical in
/-- **The mean of a function of the variables of `E` and of a product of functions of the other
ones.** -/
theorem integral_split (F : (E → G) → ℂ) (g : E' → G → ℂ) :
    ∫ U : E' → G, (∏ s : {s // s ∉ Set.range η}, g s (U s)) * F (U ∘ η) ∂Measure.pi (fun _ ↦ μ) =
      (∏ s : {s // s ∉ Set.range η}, ∫ x, g s x ∂μ) * ∫ U, F U ∂Measure.pi (fun _ ↦ μ) := by
  have h1 := (measurePreserving_splitEquiv (μ := μ) η).integral_comp
    (splitEquiv (G := G) η).measurableEmbedding fun z ↦
      (∏ s : {s // s ∉ Set.range η}, g s (z.1 s)) * F z.2
  refine h1.trans ?_
  rw [integral_prod_mul (fun z : {s // s ∉ Set.range η} → G ↦
      ∏ s : {s // s ∉ Set.range η}, g s (z s)) F,
    integral_fintype_prod_eq_prod fun (s : {s // s ∉ Set.range η}) x ↦ g s x]

/-! ### Weighted compositions -/

/-- **The operator `f ↦ φ · (f ∘ α)`.** -/
def IsWeighted (T : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ))
    (φ : (E → G) → ℂ) (α : (E → G) → E → G) : Prop :=
  ∀ f, T f =ᵐ[Measure.pi fun _ ↦ μ] fun U ↦ φ U * f (α U)

variable {η} {φ : (E → G) → ℂ} {α : (E → G) → E → G} {α' : (E' → G) → E' → G}
  {T : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
  {T' : Lp ℂ 2 (Measure.pi fun _ : E' ↦ μ) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : E' ↦ μ)}

open scoped Classical in
/-- The matrix elements between products. -/
theorem inner_piProd_weighted
    (hα : MeasurePreserving α (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ))
    (hα' : MeasurePreserving α' (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ))
    (h1 : ∀ U, α' U ∘ η = α (U ∘ η)) (h2 : ∀ U, ∀ s ∉ Set.range η, α' U s = U s)
    (hT : IsWeighted T φ α) (hT' : IsWeighted T' (fun U ↦ φ (U ∘ η)) α')
    (v w : E' → Lp ℂ 2 μ) : ⟪L2.piProd v, T' (L2.piProd w)⟫_ℂ =
      (∏ s : {s // s ∉ Set.range η}, ⟪v s, w s⟫_ℂ) *
        ⟪L2.piProd (v ∘ η), T (L2.piProd (w ∘ η))⟫_ℂ := by
  have e1 : ⟪L2.piProd v, T' (L2.piProd w)⟫_ℂ = ∫ U : E' → G,
      (∏ s : {s // s ∉ Set.range η}, ⟪v s (U s), w s (U s)⟫_ℂ) *
        ⟪∏ e, v (η e) ((U ∘ η) e), φ (U ∘ η) * ∏ e, w (η e) (α (U ∘ η) e)⟫_ℂ
          ∂Measure.pi (fun _ ↦ μ) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [L2.coeFn_piProd v, hT' (L2.piProd w),
      hα'.quasiMeasurePreserving.ae (L2.coeFn_piProd w)] with U k1 k2 k3
    rw [k1, k2, k3, ← prod_compl_mul_prod_range η fun e ↦ v e (U e),
      ← prod_compl_mul_prod_range η fun e ↦ w e (α' U e)]
    have k4 : ∏ s : {s // s ∉ Set.range η}, w s (α' U s) =
        ∏ s : {s // s ∉ Set.range η}, w s (U s) :=
      Finset.prod_congr rfl fun s _ ↦ by rw [h2 U s s.property]
    have k5 : ∏ e, w (η e) (α' U (η e)) = ∏ e, w (η e) (α (U ∘ η) e) :=
      Finset.prod_congr rfl fun e _ ↦ by rw [← h1]; rfl
    rw [k4, k5]
    simp only [RCLike.inner_apply, map_mul, map_prod, Finset.prod_mul_distrib, comp_apply]
    ring
  have e2 : ⟪L2.piProd (v ∘ η), T (L2.piProd (w ∘ η))⟫_ℂ = ∫ U : E → G,
      ⟪∏ e, v (η e) (U e), φ U * ∏ e, w (η e) (α U e)⟫_ℂ ∂Measure.pi (fun _ ↦ μ) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [L2.coeFn_piProd (v ∘ η), hT (L2.piProd (w ∘ η)),
      hα.quasiMeasurePreserving.ae (L2.coeFn_piProd (w ∘ η))] with U k1 k2 k3
    rw [k1, k2, k3]
    rfl
  rw [e1, e2, integral_split η (fun U ↦ ⟪∏ e, v (η e) (U e), φ U * ∏ e, w (η e) (α U e)⟫_ℂ)
    fun s x ↦ ⟪v s x, w s x⟫_ℂ]
  simp only [L2.inner_def]

/-- **The operator on the larger system is the placed one.** See the module docstring. -/
theorem coordOp_eq_placeOp
    (hα : MeasurePreserving α (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ))
    (hα' : MeasurePreserving α' (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ))
    (h1 : ∀ U, α' U ∘ η = α (U ∘ η)) (h2 : ∀ U, ∀ s ∉ Set.range η, α' U s = U s)
    (hT : IsWeighted T φ α) (hT' : IsWeighted T' (fun U ↦ φ (U ∘ η)) α') :
    coordOp b E' T' = placeOp η (coordOp b E T) := by
  classical
  have key : ∀ x y : E' → κ, coordOp b E' T' (ketL2 y) x =
      (∏ s : {s // s ∉ Set.range η}, ⟪b (x s), b (y s)⟫_ℂ) *
        coordOp b E T (ketL2 (y ∘ η)) (x ∘ η) := fun x y ↦ by
    rw [coordOp_ketL2_apply, coordOp_ketL2_apply]
    exact inner_piProd_weighted hα hα' h1 h2 hT hT' (fun e ↦ b (x e)) fun e ↦ b (y e)
  refine eq_placeOp (fun x y h ↦ ?_) fun x y s hs hne ↦ ?_
  · rw [key, Finset.prod_eq_one fun s _ ↦ ?_, one_mul]
    rw [h s s.property, orthonormal_iff_ite.1 b.orthonormal, ite_eq_left rfl]
  · rw [key, Finset.prod_eq_zero (Finset.mem_univ ⟨s, hs⟩), zero_mul]
    rw [orthonormal_iff_ite.1 b.orthonormal, ite_eq_right hne]

/-! ### Projections -/

omit [Fintype E] [Fintype E'] in
theorem measurable_restrict : Measurable fun U : E' → G ↦ U ∘ η :=
  measurable_pi_iff.2 fun e ↦ measurable_pi_apply (η e)

/-- **The functions that vanish unless the variables of `E` are in `S`.** -/
theorem coordOp_supportedL2 {S : Set (E → G)} (hS : MeasurableSet S) :
    coordOp b E' (supportedL2 (Measure.pi fun _ : E' ↦ μ) {U | U ∘ η ∈ S}).starProjection =
      placeOp η (coordOp b E (supportedL2 (Measure.pi fun _ : E ↦ μ) S).starProjection) := by
  refine coordOp_eq_placeOp b (φ := S.indicator 1) (.id _) (.id _) (fun U ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun f ↦ ?_) fun f ↦ ?_
  · filter_upwards [coeFn_starProjection_supportedL2 hS f] with U h
    rw [h]
    by_cases hU : U ∈ S <;> simp [hU]
  · filter_upwards [coeFn_starProjection_supportedL2 (measurable_restrict (η := η) hS) f] with U h
    refine h.trans ?_
    by_cases hU : U ∘ η ∈ S
    · rw [Set.indicator_of_mem (show U ∈ (fun U : E' → G ↦ U ∘ η) ⁻¹' S from hU)]
      simp [hU]
    · rw [Set.indicator_of_notMem (show U ∉ (fun U : E' → G ↦ U ∘ η) ⁻¹' S from hU)]
      simp [hU]

/-- **The projection on a common fixed space**: if operators `T'_k` are the placed `T_k`, then the
projection on the common fixed vectors of the `T'_k` is the placed one. -/
theorem coordOp_fixed {ι : Type*}
    {T : ι → Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
    {T' : ι → Lp ℂ 2 (Measure.pi fun _ : E' ↦ μ) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : E' ↦ μ)}
    (h : ∀ k, coordOp b E' (T' k) = placeOp η (coordOp b E (T k)))
    {N : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ))} [N.HasOrthogonalProjection]
    {N' : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : E' ↦ μ))} [N'.HasOrthogonalProjection]
    (hN : ∀ f, f ∈ N ↔ ∀ k, T k f = f) (hN' : ∀ f, f ∈ N' ↔ ∀ k, T' k f = f) :
    coordOp b E' N'.starProjection = placeOp η (coordOp b E N.starProjection) := by
  set Q := (coordOp b E').symm (placeOp η (coordOp b E N.starProjection)) with hQ
  have hQ' : coordOp b E' Q = placeOp η (coordOp b E N.starProjection) :=
    (coordOp b E').apply_symm_apply _
  have hQs : star Q = Q := by
    rw [hQ, ← map_star, ← map_star, ← map_star]
    congr 3
    exact isSelfAdjoint_starProjection N
  have hfix : ∀ k, T' k * Q = Q := fun k ↦ by
    refine (coordOp b E').injective ?_
    have h3 : coordOp b E' (T' k * Q) = coordOp b E' (T' k) * coordOp b E' Q :=
      map_mul (coordOp b E') _ _
    have h4 : coordOp b E (T k) * coordOp b E N.starProjection =
        coordOp b E (T k * N.starProjection) := (map_mul (coordOp b E) _ _).symm
    change coordOp b E' (T' k * Q) = coordOp b E' Q
    rw [h3, hQ', h, ← map_mul, h4]
    congr 2
    exact ContinuousLinearMap.ext fun f ↦ (hN _).1 (N.starProjection_apply_mem f) k
  have hmem : ∀ f, Q f ∈ N' := fun f ↦ (hN' _).2 fun k ↦
    congrArg (fun S : Lp ℂ 2 (Measure.pi fun _ : E' ↦ μ) →L[ℂ] _ ↦ S f) (hfix k)
  have hQN : ∀ f ∈ N', Q f = f := fun f hf ↦ by
    refine (coords b E').injective ?_
    rw [← coordOp_coords, hQ']
    refine ext_sliceL2 (placeSplit κ η) fun y ↦ ?_
    rw [placeOp, sliceL2_ampliation]
    set g := (coords b E).symm (sliceL2 (placeSplit κ η) y (coords b E' f)) with hg
    have h1 : sliceL2 (placeSplit κ η) y (coords b E' f) = coords b E g :=
      ((coords b E).apply_symm_apply _).symm
    have h2 : g ∈ N := (hN g).2 fun k ↦ by
      refine (coords b E).injective ?_
      rw [← coordOp_coords, ← h1, ← sliceL2_ampliation, ← placeOp, ← h, coordOp_coords,
        (hN' f).1 hf k]
    rw [h1, coordOp_coords, N.starProjection_eq_self_iff.2 h2]
  have h1 : N'.starProjection = Q := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hmem f) fun w hw ↦ ?_
    have h2 : ⟪Q f, w⟫_ℂ = ⟪f, Q w⟫_ℂ := by
      conv_lhs => rw [← hQs]
      exact ContinuousLinearMap.adjoint_inner_left Q w f
    rw [inner_sub_left, h2, hQN w hw, sub_self]
  rw [h1, hQ']

/-- **The functions that are invariant under transformations of the variables of `E`.** -/
theorem coordOp_invariantL2 {K : Type*} {act : K → (E → G) → E → G} {act' : K → (E' → G) → E' → G}
    (hact : ∀ k, MeasurePreserving (act k) (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ))
    (hact' : ∀ k, MeasurePreserving (act' k) (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ))
    (h1 : ∀ k U, act' k U ∘ η = act k (U ∘ η)) (h2 : ∀ k U, ∀ s ∉ Set.range η, act' k U s = U s) :
    coordOp b E' (invariantL2 hact').starProjection =
      placeOp η (coordOp b E (invariantL2 hact).starProjection) := by
  refine coordOp_fixed b
    (T := fun k ↦ (Lp.compMeasurePreservingₗᵢ ℂ (act k) (hact k)).toContinuousLinearMap)
    (T' := fun k ↦ (Lp.compMeasurePreservingₗᵢ ℂ (act' k) (hact' k)).toContinuousLinearMap)
    (fun k ↦ coordOp_eq_placeOp b (φ := 1) (hact k) (hact' k) (h1 k) (h2 k) (fun f ↦ ?_)
      fun f ↦ ?_) (fun f ↦ Iff.rfl) fun f ↦ Iff.rfl
  · filter_upwards [Lp.coeFn_compMeasurePreserving f (hact k)] with U h
    simpa using h
  · filter_upwards [Lp.coeFn_compMeasurePreserving f (hact' k)] with U h
    simpa using h

end LGT.PlacedL2

end
