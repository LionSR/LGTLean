/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Square-integrable functions on a finite product of measure spaces

Let `(X_e, μ_e)`, `e ∈ E`, be finitely many spaces with finite measures. The wave functions of a
lattice gauge theory in the group element basis are square-integrable functions on such a product,
one factor `X_e = G` for every link. This file proves that **the products of Hilbert bases of the
spaces `L²(X_e, μ_e)` form a Hilbert basis of `L²(∏_e X_e, ⊗_e μ_e)`** (`HilbertBasis.piL2`), that
is, that `L²` of the product is the Hilbert tensor product of the spaces `L²(X_e)`.

* The product `⊗_e f_e : x ↦ ∏_e f_e(x_e)` is a continuous multilinear map
  `MeasureTheory.L2.piProd` with `⟪⊗_e f_e, ⊗_e g_e⟫ = ∏_e ⟪f_e, g_e⟫`
  (`MeasureTheory.L2.inner_piProd`), hence `‖⊗_e f_e‖ = ∏_e ‖f_e‖`.
* **Completeness.** A function orthogonal to all products is orthogonal to the indicators of boxes,
  hence, boxes being a generating family stable under intersections, has integral zero over every
  measurable set (`MeasureTheory.L2.eq_zero_of_forall_inner_piProd`). By continuity in every
  factor it suffices that the function is orthogonal to the products of families with dense spans
  (`MeasureTheory.L2.orthogonal_span_piProd_eq_bot`).
* The product of measure-preserving maps acts on products factor by factor
  (`MeasureTheory.L2.compMeasurePreserving_piProd`).

The product carries the product `σ`-algebra, and no topology is used. For compact groups `X_e = G`
no countability is therefore needed; if `G` is second countable, as a compact Lie group is, the
product `σ`-algebra is the Borel `σ`-algebra of `G^E`.

This file mentions no gauge theory; it belongs in Mathlib or QICLean and moves there with the
Peter–Weyl theorem of `LGTLean/Realization/CompactPeterWeyl.lean`.

## Main definitions

* `MeasureTheory.L2.piProd` — the product of square-integrable functions of the factors.
* `HilbertBasis.piL2` — the product Hilbert basis.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace MeasureTheory

namespace L2

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [Fintype E] {X : E → Type*}
  [∀ e, MeasurableSpace (X e)] {μ : ∀ e, Measure (X e)} [∀ e, IsFiniteMeasure (μ e)]

/-! ### Products of square-integrable functions -/

/-- A product of square-integrable functions of the coordinates is square-integrable. -/
theorem memLp_piProd (f : ∀ e, Lp 𝕜 2 (μ e)) :
    MemLp (fun x : ∀ e, X e ↦ ∏ e, f e (x e)) 2 (Measure.pi μ) := by
  have hm : AEStronglyMeasurable (fun x : ∀ e, X e ↦ ∏ e, f e (x e)) (Measure.pi μ) :=
    Finset.aestronglyMeasurable_fun_prod _ fun e _ ↦
      (Lp.aestronglyMeasurable (f e)).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_eval μ e)
  rw [memLp_two_iff_integrable_sq_norm hm]
  simp only [norm_prod, ← Finset.prod_pow]
  exact Integrable.fintype_prod_dep (𝕜 := ℝ) (f := fun e x ↦ ‖f e x‖ ^ 2) fun e ↦
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp (f e))

/-- The product `x ↦ ∏_e f_e(x_e)` of the classes `f_e`, as a multilinear map. -/
def piProdMultilinear :
    MultilinearMap (RingHom.id 𝕜) (fun e ↦ Lp 𝕜 2 (μ e)) (Lp 𝕜 2 (Measure.pi μ)) where
  toFun f := (memLp_piProd f).toLp _
  map_update_add' {_} f e g h := by
    refine Lp.ext ?_
    filter_upwards [(memLp_piProd (Function.update f e (g + h))).coeFn_toLp,
      (memLp_piProd (Function.update f e g)).coeFn_toLp,
      (memLp_piProd (Function.update f e h)).coeFn_toLp,
      Lp.coeFn_add ((memLp_piProd (Function.update f e g)).toLp _)
        ((memLp_piProd (Function.update f e h)).toLp _),
      Measure.tendsto_eval_ae_ae.eventually (Lp.coeFn_add g h)] with x h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3]
    simp only [← Finset.mul_prod_erase _ _ (Finset.mem_univ e), Function.update_self]
    rw [show (g + h : Lp 𝕜 2 (μ e)) (x e) = g (x e) + h (x e) from h5, add_mul]
    congr 2 <;> refine Finset.prod_congr rfl fun e' he' ↦ ?_ <;>
      rw [Function.update_of_ne (Finset.ne_of_mem_erase he'),
        Function.update_of_ne (Finset.ne_of_mem_erase he')]
  map_update_smul' {_} f e c g := by
    rw [RingHom.id_apply]
    refine Lp.ext ?_
    filter_upwards [(memLp_piProd (Function.update f e (c • g))).coeFn_toLp,
      (memLp_piProd (Function.update f e g)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_piProd (Function.update f e g)).toLp _),
      Measure.tendsto_eval_ae_ae.eventually (Lp.coeFn_smul c g)] with x h1 h2 h3 h4
    rw [h1, h3, Pi.smul_apply, h2]
    simp only [← Finset.mul_prod_erase _ _ (Finset.mem_univ e), Function.update_self]
    rw [show (c • g : Lp 𝕜 2 (μ e)) (x e) = c • g (x e) from h4, smul_mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun e' he' ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he'),
      Function.update_of_ne (Finset.ne_of_mem_erase he')]

/-- The inner product of two products is the product of the inner products (Fubini). -/
theorem inner_piProdMultilinear (f g : ∀ e, Lp 𝕜 2 (μ e)) :
    ⟪piProdMultilinear f, piProdMultilinear g⟫_𝕜 = ∏ e, ⟪f e, g e⟫_𝕜 := by
  simp only [inner_def]
  rw [← integral_fintype_prod_eq_prod fun e x ↦ ⟪f e x, g e x⟫_𝕜]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_piProd f).coeFn_toLp, (memLp_piProd g).coeFn_toLp] with x hf hg
  change ⟪((memLp_piProd f).toLp _ : Lp 𝕜 2 (Measure.pi μ)) x,
    ((memLp_piProd g).toLp _ : Lp 𝕜 2 (Measure.pi μ)) x⟫_𝕜 = _
  rw [hf, hg]
  simp only [RCLike.inner_apply, map_prod, Finset.prod_mul_distrib]

theorem norm_piProdMultilinear (f : ∀ e, Lp 𝕜 2 (μ e)) :
    ‖piProdMultilinear f‖ = ∏ e, ‖f e‖ := by
  have h := inner_piProdMultilinear f f
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_prod,
    RCLike.ofReal_inj, Finset.prod_pow] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).1 h

/-- **The product `⊗_e f_e : x ↦ ∏_e f_e(x_e)`** of square-integrable functions on the factors,
a continuous multilinear map into the square-integrable functions on the product. -/
def piProd :
    ContinuousMultilinearMap 𝕜 (fun e ↦ Lp 𝕜 2 (μ e)) (Lp 𝕜 2 (Measure.pi μ)) :=
  piProdMultilinear.mkContinuous 1 fun f ↦ by rw [one_mul, norm_piProdMultilinear]

/-- The values of a product: `(⊗_e f_e)(x) = ∏_e f_e(x_e)` for almost every `x`. -/
theorem coeFn_piProd (f : ∀ e, Lp 𝕜 2 (μ e)) :
    piProd f =ᵐ[Measure.pi μ] fun x ↦ ∏ e, f e (x e) :=
  (memLp_piProd f).coeFn_toLp

/-- **The inner product of two products**: `⟪⊗_e f_e, ⊗_e g_e⟫ = ∏_e ⟪f_e, g_e⟫`. -/
theorem inner_piProd (f g : ∀ e, Lp 𝕜 2 (μ e)) :
    ⟪piProd f, piProd g⟫_𝕜 = ∏ e, ⟪f e, g e⟫_𝕜 :=
  inner_piProdMultilinear f g

/-- The norm of a product is the product of the norms. -/
theorem norm_piProd (f : ∀ e, Lp 𝕜 2 (μ e)) : ‖piProd f‖ = ∏ e, ‖f e‖ :=
  norm_piProdMultilinear f

/-- **Products of orthonormal families are orthonormal.** -/
theorem orthonormal_piProd {κ : E → Type*} {v : ∀ e, κ e → Lp 𝕜 2 (μ e)}
    (hv : ∀ e, Orthonormal 𝕜 (v e)) :
    Orthonormal 𝕜 fun x : ∀ e, κ e ↦ piProd fun e ↦ v e (x e) := by
  classical
  rw [orthonormal_iff_ite]
  intro x y
  rw [inner_piProd]
  simp only [fun e ↦ orthonormal_iff_ite.1 (hv e) (x e) (y e), Fintype.prod_boole, funext_iff]

/-! ### Completeness -/

/-- **A square-integrable function orthogonal to all products vanishes**: it has integral zero over
every box, hence over every measurable set. -/
theorem eq_zero_of_forall_inner_piProd (F : Lp 𝕜 2 (Measure.pi μ))
    (hF : ∀ f : ∀ e, Lp 𝕜 2 (μ e), ⟪piProd f, F⟫_𝕜 = 0) : F = 0 := by
  have hint : Integrable F (Measure.pi μ) := (Lp.memLp F).integrable one_le_two
  have hbox : ∀ s : ∀ e, Set (X e), (∀ e, MeasurableSet (s e)) →
      ∫ x in Set.univ.pi s, F x ∂Measure.pi μ = 0 := by
    intro s hs
    rw [← hF fun e ↦ indicatorConstLp 2 (hs e) (measure_ne_top _ _) 1, inner_def,
      ← integral_indicator (MeasurableSet.univ_pi hs)]
    refine integral_congr_ae ?_
    have h1 : ∀ᵐ x ∂Measure.pi μ, ∀ e,
        indicatorConstLp (E := 𝕜) 2 (hs e) (measure_ne_top (μ e) _) 1 (x e) =
          (s e).indicator (fun _ ↦ 1) (x e) :=
      Filter.eventually_all.2 fun e ↦ Measure.tendsto_eval_ae_ae.eventually indicatorConstLp_coeFn
    filter_upwards [coeFn_piProd fun e ↦ indicatorConstLp (E := 𝕜) 2 (hs e) (measure_ne_top _ _) 1,
      h1] with x hx h1
    rw [hx]
    simp only [h1]
    by_cases hmem : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hmem, Finset.prod_eq_one fun e _ ↦
        Set.indicator_of_mem (hmem e (Set.mem_univ e)) _]
      simp
    · obtain ⟨e, he⟩ : ∃ e, x e ∉ s e := by simpa [Set.mem_univ_pi] using hmem
      rw [Set.indicator_of_notMem hmem, Finset.prod_eq_zero (Finset.mem_univ e)
        (Set.indicator_of_notMem he _), inner_zero_left]
  have huniv : ∫ x, F x ∂Measure.pi μ = 0 := by
    simpa [Set.pi_univ] using hbox (fun _ ↦ Set.univ) fun _ ↦ .univ
  have hall : ∀ s, MeasurableSet s → ∫ x in s, F x ∂Measure.pi μ = 0 := by
    refine MeasurableSpace.induction_on_inter generateFrom_pi.symm isPiSystem_pi (by simp) ?_ ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact hbox s fun e ↦ hs e (Set.mem_univ e)
    · intro s hs h
      have := integral_add_compl hs hint
      rwa [h, zero_add, huniv] at this
    · intro s hdisj hs h
      rw [integral_iUnion hs hdisj hint.integrableOn]
      simp [h]
  refine Lp.ext ((hint.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ hall s hs).trans ?_)
  exact (Lp.coeFn_zero 𝕜 2 _).symm

/-- **Products of complete families are complete**: if in every factor only zero is orthogonal to
the family `v_e`, then in the product only zero is orthogonal to the products `⊗_e v_e(x_e)`. -/
theorem orthogonal_span_piProd_eq_bot {κ : E → Type*} {v : ∀ e, κ e → Lp 𝕜 2 (μ e)}
    (hv : ∀ e, (Submodule.span 𝕜 (Set.range (v e)))ᗮ = ⊥) :
    (Submodule.span 𝕜 (Set.range fun x : ∀ e, κ e ↦ piProd fun e ↦ v e (x e)))ᗮ = ⊥ := by
  classical
  refine (Submodule.eq_bot_iff _).2 fun F hF ↦ eq_zero_of_forall_inner_piProd F ?_
  have key : ∀ s : Finset E, ∀ f : ∀ e, Lp 𝕜 2 (μ e),
      (∀ e ∉ s, f e ∈ Set.range (v e)) → ⟪piProd f, F⟫_𝕜 = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro f hf
      choose x hx using fun e ↦ hf e (Finset.notMem_empty e)
      rw [← funext hx]
      exact (Submodule.mem_orthogonal _ _).1 hF _ (Submodule.subset_span ⟨x, rfl⟩)
    | insert e s _ ih =>
      intro f hf
      have hdense : Dense (Submodule.span 𝕜 (Set.range (v e)) : Set (Lp 𝕜 2 (μ e))) := by
        rw [Submodule.dense_iff_topologicalClosure_eq_top,
          Submodule.topologicalClosure_eq_top_iff, hv e]
      let L := piProd.toContinuousLinearMap f e
      have hL : ∀ g, L g = piProd (Function.update f e g) := fun _ ↦ rfl
      have hzero : ∀ g ∈ Submodule.span 𝕜 (Set.range (v e)), ⟪L g, F⟫_𝕜 = 0 := by
        intro g hg
        induction hg using Submodule.span_induction with
        | mem g hg =>
          rw [hL]
          refine ih _ fun e' he' ↦ ?_
          rcases eq_or_ne e' e with rfl | hne
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hne]
            exact hf e' (by simp [hne, he'])
        | zero => rw [map_zero, inner_zero_left]
        | add g h _ _ hg hh => rw [map_add, inner_add_left, hg, hh, add_zero]
        | smul c g _ hg => rw [map_smul, inner_smul_left, hg, mul_zero]
      have hcont : Continuous fun g ↦ ⟪L g, F⟫_𝕜 := L.continuous.inner continuous_const
      have := congrFun (hcont.ext_on hdense continuous_const hzero) (f e)
      rwa [hL, Function.update_eq_self] at this
  exact fun f ↦ key Finset.univ f fun e he ↦ absurd (Finset.mem_univ e) he

/-! ### Measure-preserving maps -/

/-- **A product of measure-preserving maps acts on products factor by factor**:
`(⊗_e f_e) ∘ (∏_e φ_e) = ⊗_e (f_e ∘ φ_e)`. -/
theorem compMeasurePreserving_piProd {Y : E → Type*} [∀ e, MeasurableSpace (Y e)]
    {ν : ∀ e, Measure (Y e)} [∀ e, IsFiniteMeasure (ν e)] {φ : ∀ e, X e → Y e}
    (hφ : ∀ e, MeasurePreserving (φ e) (μ e) (ν e)) (f : ∀ e, Lp 𝕜 2 (ν e)) :
    Lp.compMeasurePreserving (fun x e ↦ φ e (x e)) (measurePreserving_pi μ ν hφ) (piProd f) =
      piProd fun e ↦ Lp.compMeasurePreserving (φ e) (hφ e) (f e) := by
  refine Lp.ext ((Lp.coeFn_compMeasurePreserving _ _).trans ?_)
  have h1 : ∀ᵐ x ∂Measure.pi μ, ∀ e,
      Lp.compMeasurePreserving (φ e) (hφ e) (f e) (x e) = f e (φ e (x e)) :=
    Filter.eventually_all.2 fun e ↦ Measure.tendsto_eval_ae_ae.eventually
      (Lp.coeFn_compMeasurePreserving (f e) (hφ e))
  filter_upwards [(measurePreserving_pi μ ν hφ).quasiMeasurePreserving.ae (coeFn_piProd f),
    coeFn_piProd fun e ↦ Lp.compMeasurePreserving (φ e) (hφ e) (f e), h1] with x h2 h3 h1
  rw [h3, Function.comp_apply, h2]
  exact Finset.prod_congr rfl fun e _ ↦ (h1 e).symm

end L2

end MeasureTheory

/-! ### The product Hilbert basis -/

namespace HilbertBasis

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [Fintype E] {X : E → Type*}
  [∀ e, MeasurableSpace (X e)] {μ : ∀ e, Measure (X e)} [∀ e, IsFiniteMeasure (μ e)]
  {κ : E → Type*}

/-- **The product Hilbert basis**: if `b_e` is a Hilbert basis of `L²(X_e, μ_e)` for every `e`, the
products `⊗_e b_e(x_e)` form a Hilbert basis of `L²(∏_e X_e, ⊗_e μ_e)`. -/
def piL2 (b : ∀ e, HilbertBasis (κ e) 𝕜 (Lp 𝕜 2 (μ e))) :
    HilbertBasis (∀ e, κ e) 𝕜 (Lp 𝕜 2 (Measure.pi μ)) :=
  HilbertBasis.mkOfOrthogonalEqBot (L2.orthonormal_piProd fun e ↦ (b e).orthonormal)
    (L2.orthogonal_span_piProd_eq_bot fun e ↦
      (Submodule.topologicalClosure_eq_top_iff).1 (b e).dense_span)

/-- The vectors of the product Hilbert basis are the products of the basis vectors. -/
@[simp]
theorem piL2_apply (b : ∀ e, HilbertBasis (κ e) 𝕜 (Lp 𝕜 2 (μ e))) (x : ∀ e, κ e) :
    HilbertBasis.piL2 b x = L2.piProd fun e ↦ b e (x e) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) x

end HilbertBasis

end
