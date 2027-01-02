/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.DensityGain
import LGTLean.Models.YangMills.HeatClassDensity
import LGTLean.Net.DensityDiagonal
import LGTLean.Realization.ProductL2

/-!
# The electric energy of the heat kernel is a function of the Casimir operator

Let `G` be a compact group of matrices and `b k` an orthonormal basis of the representative
functions with `C b k = ev k b k`, `C` the Casimir operator of a colour basis. The `b k` are a
Hilbert basis of `L²(G)` (`LGT.YangMills.casimirBasis`), and the products of one of them for every
link are a Hilbert basis of `L²(G^E)` (`LGT.YangMills.linkCasimirBasis`).

* `LGT.YangMills.hasSum_heatForm`: **the electric energy `1 - p_s*` of the link `e`, `p_s` the heat
  density, is the function `1 - e^{-s C_e}` of the Casimir operator of this link**: for every
  `f ∈ L²(G^E)` it is `Σ_x (1 - e^{-s ev (x e)}) |⟨B x, f⟩|²`, `B x` the product of the `b (x e)`.
-/

open MeasureTheory Function Finset
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LGT.YangMills

open Matrix ManyBody LGT.RepFunctions LGT.CompactGroup

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
  (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (hT : IsColourBasis T)
  (hfin : ∀ r, {k | ev k ≤ r}.Finite)
  (hsum : ∀ s, 0 < s → Summable fun k ↦ Real.exp (-(s * ev k))) {s : ℝ}
  (hTh : ∀ i, (T i).val.IsHermitian) (hinj : Function.Injective D) (hev0 : ∀ k, 0 ≤ ev k)

/-! ### The Hilbert bases -/

/-- A representative function as an element of `L²(G)`. -/
def repL2 (μ : Measure G) [IsProbabilityMeasure μ] (hD : Continuous D) (f : Space D) : Lp ℂ 2 μ :=
  ContinuousMap.toLp 2 μ ℂ (toContinuousMap hD f)

omit [μ.IsMulLeftInvariant] in
theorem coeFn_repL2 (f : Space D) : repL2 μ hD f =ᵐ[μ] f.val :=
  ContinuousMap.coeFn_toLp μ (toContinuousMap hD f)

include hb in
omit [μ.IsMulLeftInvariant] in
theorem orthonormal_repL2 : Orthonormal ℂ fun k ↦ repL2 μ hD (b k) := by
  classical
  rw [orthonormal_iff_ite]
  intro k k'
  have h1 : ⟪repL2 μ hD (b k), repL2 μ hD (b k')⟫_ℂ = haarInner μ hD hU (b k) (b k') := by
    rw [repL2, repL2, ContinuousMap.inner_toLp, haarInner_eq]
    exact integral_congr_ae (.of_forall fun g ↦ mul_comm _ _)
  rw [h1, hb, basisInner_basis_left, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- **The eigenfunctions of the Casimir operator as a Hilbert basis of `L²(G)`.** -/
def casimirBasis (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
    (hinj : Function.Injective D) : HilbertBasis κ ℂ (Lp ℂ 2 μ) :=
  HilbertBasis.mk (orthonormal_repL2 hb) (by
    have h1 : Set.range (fun f : Space D ↦ repL2 μ hD f) ⊆
        (Submodule.span ℂ (Set.range fun k ↦ repL2 μ hD (b k)) : Set (Lp ℂ 2 μ)) := by
      rintro _ ⟨f, rfl⟩
      let L : Space D →ₗ[ℂ] Lp ℂ 2 μ :=
        { toFun := repL2 μ hD
          map_add' := fun f f' ↦ by simp only [repL2, map_add]
          map_smul' := fun c f ↦ by simp only [repL2, map_smul, RingHom.id_apply] }
      have h2 : L f ∈ Submodule.map L (Submodule.span ℂ (Set.range b)) :=
        Submodule.mem_map_of_mem (by rw [b.span_eq]; trivial)
      rwa [Submodule.map_span, ← Set.range_comp] at h2
    have h2 := (denseRange_toLp μ hD hU hinj).mono h1
    rw [Submodule.dense_iff_topologicalClosure_eq_top] at h2
    exact h2.ge)

theorem casimirBasis_apply (k : κ) :
    casimirBasis (μ := μ) (hD := hD) (hU := hU) hb hinj k = repL2 μ hD (b k) :=
  congrFun (HilbertBasis.coe_mk _ _) k

variable {E : Type*} [Fintype E]

omit [Group G] [TopologicalSpace G] [CompactSpace G] [BorelSpace G] [IsTopologicalGroup G]
  [μ.IsMulLeftInvariant] in
/-- A product of functions of `L²`, for given representatives. -/
theorem coeFn_piProd_of_ae {F : E → Lp ℂ 2 μ} {φ : E → G → ℂ} (h : ∀ e, F e =ᵐ[μ] φ e) :
    L2.piProd (μ := fun _ : E ↦ μ) F =ᵐ[Measure.pi fun _ ↦ μ] fun U ↦ ∏ e, φ e (U e) := by
  have h1 : ∀ᵐ U ∂Measure.pi fun _ : E ↦ μ, ∀ e, F e (U e) = φ e (U e) :=
    Filter.eventually_all.2 fun e ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : E ↦ μ) e).ae (h e)
  filter_upwards [L2.coeFn_piProd (μ := fun _ : E ↦ μ) F, h1] with U h2 h3
  rw [h2]
  exact Finset.prod_congr rfl fun e _ ↦ h3 e

/-- **The products of eigenfunctions as a Hilbert basis of `L²(G^E)`.** -/
def linkCasimirBasis (E : Type*) [Fintype E]
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') (hinj : Function.Injective D) :
    HilbertBasis (E → κ) ℂ (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :=
  HilbertBasis.piL2 fun _ ↦ casimirBasis hb hinj

theorem coeFn_linkCasimirBasis (x : E → κ) : linkCasimirBasis E (μ := μ) (hD := hD) (hU := hU) hb
    hinj x =ᵐ[Measure.pi fun _ ↦ μ] fun U ↦ ∏ e, (b (x e)).val (U e) := by
  rw [linkCasimirBasis, HilbertBasis.piL2_apply]
  refine coeFn_piProd_of_ae fun e ↦ ?_
  rw [casimirBasis_apply]
  exact coeFn_repL2 _

/-! ### The heat kernel -/

include hb hev hT hsum hTh hinj hev0

/-- **The average with the heat density** of an eigenfunction of the Casimir operator. -/
theorem integral_heatDensity_mul_translate (hs : 0 < s) (k : κ) (g : G) :
    ∫ u, (heatDensity b hfin s u : ℂ) * (b k).val (u⁻¹ * g) ∂μ =
      (Real.exp (-(s * ev k)) : ℂ) * (b k).val g := by
  have hw : ∀ x, 0 ≤ Real.exp (-(s * x)) := fun _ ↦ (Real.exp_pos _).le
  have h1 := integral_limitKernel_mul hb hev hT hfin hw (hsum s hs) (b k) g
  rw [diagonalEnd_basis] at h1
  refine Eq.trans ?_ h1
  set F : G → ℂ := fun v ↦ limitKernel b hfin (fun x ↦ Real.exp (-(s * x))) v g * (b k).val v
  have h4 : ∫ v, F v ∂μ = ∫ u, F (g⁻¹ * u)⁻¹ ∂μ := by
    rw [integral_mul_left_eq_self (fun v ↦ F v⁻¹) g⁻¹, integral_inv_eq_self F]
  rw [h4]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  have h2 : (g⁻¹ * u)⁻¹ = u⁻¹ * g := by group
  have h3 : (u⁻¹ * g)⁻¹ * g = g⁻¹ * u * g⁻¹⁻¹ := by group
  simp only [F, h2]
  rw [kernel_eq hb hev hT hfin hev0 hsum hTh hinj hs, h3, heatDensity_conj hb hev hT hfin hsum hs]

variable [DecidableEq E] [SecondCountableTopology G] [μ.IsOpenPosMeasure]

/-- The average over the multiplications of a link, on the basis. -/
theorem averageInner_linkCasimirBasis (hs : 0 < s) (e : E) (x : E → κ)
    (f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :
    averageInner (act := fun (k : G) (U : E → G) ↦ Pi.mulSingle e k * U) μ
      (fun u ↦ ENNReal.ofReal (heatDensity b hfin s u)) (fun _ ↦ measurePreserving_mul_left _ _) f
        (linkCasimirBasis E (μ := μ) (hD := hD) (hU := hU) hb hinj x) =
      (Real.exp (-(s * ev (x e))) : ℂ) *
        ⟪f, linkCasimirBasis E (μ := μ) (hD := hD) (hU := hU) hb hinj x⟫_ℂ := by
  have hν := isClassDensity_heatDensity hb hev hT hfin hsum hTh hinj hev0 hs
  choose M hM using fun k ↦ isCompact_univ.exists_bound_of_continuousOn
    (continuous hD (b k)).continuousOn
  have hact := measurable_linkAct (G := G) e
  have hm : Measurable fun U : E → G ↦ ∏ e', (b (x e')).val (U e') :=
    Finset.measurable_prod _ fun e' _ ↦
      (continuous hD (b (x e'))).measurable.comp (measurable_pi_apply e')
  refine averageInner_eq_mul (b := fun U ↦ ∏ e', (b (x e')).val (U e')) _ hact hν.lintegral
    hν.measurable
    (act' := fun k U ↦ Pi.mulSingle e k⁻¹ * U) (fun k U ↦ ?_)
    (hact.comp (measurable_fst.inv.prodMk measurable_snd))
    hm
    (M := ∏ e', M (x e')) (fun U ↦ ?_) (fun U ↦ ?_)
    (coeFn_linkCasimirBasis (hD := hD) (hU := hU) hb hinj x) f
  · rw [← mul_assoc, ← Pi.mulSingle_mul, inv_mul_cancel, Pi.mulSingle_one, one_mul]
  · rw [norm_prod]
    exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun e' _ ↦ hM _ _ (Set.mem_univ _)
  · have h1 : ∀ k : G, ∏ e', (b (x e')).val ((Pi.mulSingle e k⁻¹ * U : E → G) e') =
        (b (x e)).val (k⁻¹ * U e) * ∏ e' ∈ univ.erase e, (b (x e')).val (U e') := fun k ↦ by
      rw [← mul_prod_erase univ _ (mem_univ e)]
      refine congrArg₂ (· * ·) (by simp) (prod_congr rfl fun e' he ↦ ?_)
      simp [Pi.mulSingle_eq_of_ne (ne_of_mem_erase he)]
    have h2 := integral_heatDensity_mul_translate hb hev hT hfin hsum hTh hinj hev0 hs (x e) (U e)
    simp only [h1,
      ENNReal.toReal_ofReal (heatDensity_nonneg hb hev hT hfin hev0 hsum hTh hinj hs _),
      ← mul_assoc]
    rw [integral_mul_const, h2, ← mul_prod_erase univ _ (mem_univ e), mul_assoc]

/-- **The electric energy of the heat density is the function `1 - e^{-s C_e}` of the Casimir
operator.** See the module docstring. -/
theorem hasSum_heatForm (hs : 0 < s) (e : E) (f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :
    HasSum (fun x : E → κ ↦ (1 - Real.exp (-(s * ev (x e)))) *
      ‖⟪linkCasimirBasis E (μ := μ) (hD := hD) (hU := hU) hb hinj x, f⟫_ℂ‖ ^ 2)
      (densityForm (act := fun (k : G) (U : E → G) ↦ Pi.mulSingle e k * U) μ
        (fun u ↦ ENNReal.ofReal (heatDensity b hfin s u))
          (fun _ ↦ measurePreserving_mul_left _ _) f) := by
  have hν := isClassDensity_heatDensity hb hev hT hfin hsum hTh hinj hev0 hs
  exact hasSum_densityForm _ (measurable_linkAct e) hν.lintegral hν.measurable
    (linkCasimirBasis E (μ := μ) (hD := hD) (hU := hU) hb hinj)
    (c := fun x ↦ Real.exp (-(s * ev (x e)))) (fun f x ↦
      averageInner_linkCasimirBasis hb hev hT hfin hsum hTh hinj hev0 hs e x f) f

end LGT.YangMills

end
