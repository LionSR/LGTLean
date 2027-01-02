/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ExcitedDensities
import LGTLean.Net.InvariantL2
import LGTLean.Realization.ProductL2
import Mathlib.Probability.ProductMeasure

/-!
# Products of functions of disjoint sets of variables

Let `ρ t : X → Y`, `t ∈ I`, be maps of probability spaces that are independent and preserve the
measure, that is, `x ↦ (ρ t x)_t` preserves the measure. For functions `f t ∈ L²(Y)` let
`F = ∏_t f t ∘ ρ t` (`LGT.productTrial`).

* `LGT.norm_productTrial`: `‖F‖ = ∏_t ‖f t‖`.
* `LGT.norm_sub_projection_productTrial_le`: let `M ⊆ L²(Y)` and `K ⊆ L²(X)` be subspaces such that
  `F ∈ K` whenever the factor `f t` is in `M`. **Then the distance of `F` from `K` is at most that
  of `f t` from `M`, times the norms of the other factors.** So the energies of the factors bound
  the energy of the product.
* `LGT.productTrial_mem_invariantL2`, `LGT.productTrial_mem_supportedL2`: two such cases.
* `LGT.measurePreserving_tiles`: the restrictions of `x ∈ Z^E` to disjoint sets of coordinates, for
  a product measure.

The file mentions no gauge theory.
-/

open MeasureTheory Function
open scoped InnerProductSpace

noncomputable section

namespace LGT

variable {I X Y : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X] [MeasurableSpace Y]
  {π : Measure X} {ν : Measure Y} [IsProbabilityMeasure ν] {ρ : I → X → Y}

/-- The product `x ↦ ∏_t f t (ρ t x)`. -/
def productTrial (hρ : MeasurePreserving (fun x t ↦ ρ t x) π (Measure.pi fun _ : I ↦ ν))
    (f : I → Lp ℂ 2 ν) : Lp ℂ 2 π :=
  Lp.compMeasurePreservingₗᵢ ℂ _ hρ (L2.piProd f)

variable (hρ : MeasurePreserving (fun x t ↦ ρ t x) π (Measure.pi fun _ : I ↦ ν))

omit [DecidableEq I] in
theorem norm_productTrial (f : I → Lp ℂ 2 ν) : ‖productTrial hρ f‖ = ∏ t, ‖f t‖ := by
  rw [productTrial, LinearIsometry.norm_map]
  exact L2.norm_piProdMultilinear f

omit [DecidableEq I] in
theorem coeFn_productTrial (f : I → Lp ℂ 2 ν) :
    productTrial hρ f =ᵐ[π] fun x ↦ ∏ t, f t (ρ t x) :=
  (Lp.coeFn_compMeasurePreserving _ hρ).trans
    (hρ.quasiMeasurePreserving.ae (L2.coeFn_piProd f))

/-- **The energy of one factor.** See the module docstring. -/
theorem norm_sub_projection_productTrial_le {M : Submodule ℂ (Lp ℂ 2 ν)}
    [M.HasOrthogonalProjection] {K : Submodule ℂ (Lp ℂ 2 π)} [K.HasOrthogonalProjection] (t : I)
    (f : I → Lp ℂ 2 ν) (h : ∀ g ∈ M, productTrial hρ (update f t g) ∈ K) :
    ‖productTrial hρ f - K.starProjection (productTrial hρ f)‖ ≤
      ‖f t - M.starProjection (f t)‖ * ∏ s ∈ Finset.univ.erase t, ‖f s‖ := by
  have h1 : productTrial hρ f - productTrial hρ (update f t (M.starProjection (f t))) =
      productTrial hρ (update f t (f t - M.starProjection (f t))) := by
    unfold productTrial
    rw [← map_sub, L2.piProd.map_update_sub, update_eq_self]
  have h2 := K.starProjection_minimal (y := productTrial hρ f)
  rw [h2]
  refine (ciInf_le ⟨0, ?_⟩ (⟨_, h _ (M.starProjection_apply_mem (f t))⟩ : K)).trans ?_
  · rintro _ ⟨y, rfl⟩
    exact norm_nonneg _
  · rw [h1, norm_productTrial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t), update_self]
    refine le_of_eq (congrArg _ (Finset.prod_congr rfl fun s hs ↦ ?_))
    rw [update_of_ne (Finset.ne_of_mem_erase hs)]

omit [DecidableEq I] in
/-- A transformation that acts on one factor only. -/
theorem productTrial_mem_invariantL2 {C : Type*} {act : C → X → X} {act' : C → Y → Y}
    {hact : ∀ k, MeasurePreserving (act k) π π} {hact' : ∀ k, MeasurePreserving (act' k) ν ν}
    (t : I) (h1 : ∀ k x, ρ t (act k x) = act' k (ρ t x))
    (h2 : ∀ k x, ∀ s ≠ t, ρ s (act k x) = ρ s x)
    {f : I → Lp ℂ 2 ν} (hf : f t ∈ invariantL2 hact') :
    productTrial hρ f ∈ invariantL2 hact := mem_invariantL2_iff.2 fun k ↦ by
  have h3 := coeFn_productTrial hρ f
  have h4 : ∀ᵐ x ∂π, f t (act' k (ρ t x)) = f t (ρ t x) :=
    (((measurePreserving_eval (fun _ : I ↦ ν) t).comp hρ).quasiMeasurePreserving).ae
      (mem_invariantL2_iff.1 hf k)
  filter_upwards [h3, (hact k).quasiMeasurePreserving.ae h3, h4] with x h3 h5 h4
  rw [comp_apply, h5, h3]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  by_cases hs : s = t
  · subst hs
    rw [h1, h4]
  · rw [h2 k x s hs]

omit [DecidableEq I] in
/-- A condition on one factor only. -/
theorem productTrial_mem_supportedL2 {S : Set X} {S' : Set Y} (hS : MeasurableSet S)
    (hS' : MeasurableSet S') (t : I) (h : ∀ x, ρ t x ∈ S' → x ∈ S) {f : I → Lp ℂ 2 ν}
    (hf : f t ∈ supportedL2 ν S') : productTrial hρ f ∈ supportedL2 π S :=
  (mem_supportedL2_iff hS).2 <| by
    have h4 : ∀ᵐ x ∂π, ρ t x ∉ S' → f t (ρ t x) = 0 :=
      (((measurePreserving_eval (fun _ : I ↦ ν) t).comp hρ).quasiMeasurePreserving).ae
        ((mem_supportedL2_iff hS').1 hf)
    filter_upwards [coeFn_productTrial hρ f, h4] with x h3 h4 hx
    rw [h3]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (h4 fun h' ↦ hx (h x h'))

/-! ### Disjoint sets of coordinates -/

section Tiles

variable {Z E A : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ] [Fintype E]
  [Fintype A]

/-- The restriction to different coordinates preserves a product measure. -/
theorem measurePreserving_comp_injective {ι : A → E} (hι : Injective ι) :
    MeasurePreserving (fun (U : E → Z) a ↦ U (ι a)) (Measure.pi fun _ ↦ μ)
      (Measure.pi fun _ ↦ μ) := by
  classical
  have hm : Measurable fun (U : E → Z) a ↦ U (ι a) :=
    measurable_pi_iff.2 fun a ↦ measurable_pi_apply _
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h1 : (fun (U : E → Z) a ↦ U (ι a)) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ fun e ↦ ⋂ a, ⋂ (_ : ι a = e), s a := by
    ext U
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_iInter]
    exact ⟨fun h e a ha ↦ ha ▸ h a, fun h a ↦ h _ a rfl⟩
  rw [h1, Measure.pi_pi, ← Finset.prod_subset (Finset.subset_univ (Finset.univ.image ι)),
    Finset.prod_image fun a _ b _ h ↦ hι h]
  · refine Finset.prod_congr rfl fun a _ ↦ congrArg μ ?_
    ext z
    simp only [Set.mem_iInter]
    exact ⟨fun h ↦ h a rfl, fun h b hb ↦ hι hb ▸ h⟩
  · intro e _ he
    have h2 : (⋂ a, ⋂ (_ : ι a = e), s a) = Set.univ := Set.eq_univ_of_forall fun z ↦ by
      simp only [Set.mem_iInter]
      exact fun a ha ↦ absurd (Finset.mem_image.2 ⟨a, Finset.mem_univ a, ha⟩) he
    rw [h2, measure_univ]

omit [DecidableEq I] in
/-- **The restrictions to disjoint sets of coordinates are independent.** -/
theorem measurePreserving_tiles {ι : I × A → E} (hι : Injective ι) :
    MeasurePreserving (fun (U : E → Z) t a ↦ U (ι (t, a))) (Measure.pi fun _ ↦ μ)
      (Measure.pi fun _ : I ↦ Measure.pi fun _ : A ↦ μ) := by
  have h1 : MeasurePreserving (MeasurableEquiv.curry I A Z) (Measure.pi fun _ : I × A ↦ μ)
      (Measure.pi fun _ : I ↦ Measure.pi fun _ : A ↦ μ) := by
    refine ⟨(MeasurableEquiv.curry I A Z).measurable, ?_⟩
    have h2 := Measure.infinitePi_map_curry (ι := I) (κ := A) (X := Z) fun _ _ ↦ μ
    simpa only [Measure.infinitePi_eq_pi] using h2
  exact h1.comp (measurePreserving_comp_injective μ hι)

end Tiles

end LGT

end
