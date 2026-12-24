/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CompactBackground

/-!
# Electric operators of a link for a compact gauge group

In the setting of `LGTLean/Realization/CompactBackground.lean`, for a second countable compact group
`G`, the electric operator of a link `e` with coefficient function `c ∈ L¹(G)` is
`X_c = ∫ c(h) Θᴸ_h dμ(h)`, that is
`(X_c Ψ)(𝒢) = ∫ c(h) Ψ(𝒢[e ↦ h⁻¹ 𝒢(e)]) dμ(h)`. For `c = d_j conj χ_j` it is the projection `Π_j`
onto the irreducible representation `j` of the link, so finite combinations `Σ_j f_j Π_j` have this
form, and so has every function `Σ_j f_j Π_j` of the representation whose Fourier series
`Σ_j f_j d_j conj χ_j` is integrable, such as the heat kernel `exp(-t E²)`. The electric energy `E²`
itself is unbounded and is not an operator of this file.

The main result `LGT.CompactGroup.expect_electric` is the expectation value of `X_c` as an average
over the configurations with the probability density `p`: the average of
`∫ c(h) ⟨ψ(𝒢[e ↦ h 𝒢(e)])|ψ(𝒢)⟩ dμ(h) / ⟨ψ(𝒢)|ψ(𝒢)⟩`.

The operator `∫ c(a) T_a dν(a)` of a strongly measurable family of contractions
(`ManyBody.smearedOp`) mentions no gauge theory and belongs in QICLean.

**Scope restriction (bounded electric operators):** the source allows any function of the
electric field, in particular the electric energy; here the operator is bounded. See
`docs/paper-gaps/zc17_gauged_fermionic_peps.tex`.

Source: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, appendix `appe`, lines 552–587.
-/

open Matrix MeasureTheory ManyBody ManyBody.FibreL2
open scoped ENNReal InnerProductSpace

noncomputable section

namespace ManyBody

variable {X K : Type*} [MeasurableSpace X] {ν : Measure X} [NormedAddCommGroup K]
  [NormedSpace ℂ K]

theorem integrable_smul_contraction {T : X → K →L[ℂ] K}
    (hT : ∀ v, AEStronglyMeasurable (fun a ↦ T a v) ν) (hb : ∀ a v, ‖T a v‖ ≤ ‖v‖) {c : X → ℂ}
    (hc : Integrable c ν) (v : K) : Integrable (fun a ↦ c a • T a v) ν :=
  (hc.norm.mul_const ‖v‖).mono' (hc.aestronglyMeasurable.smul (hT v))
    (.of_forall fun a ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hb a v) (norm_nonneg _))

/-- **The operator `∫ c(a) T_a dν(a)`** of a strongly measurable family of contractions `T_a` and an
integrable function `c`. -/
def smearedOp (T : X → K →L[ℂ] K) (hT : ∀ v, AEStronglyMeasurable (fun a ↦ T a v) ν)
    (hb : ∀ a v, ‖T a v‖ ≤ ‖v‖) (c : X → ℂ) (hc : Integrable c ν) : K →L[ℂ] K :=
  LinearMap.mkContinuous
    { toFun v := ∫ a, c a • T a v ∂ν
      map_add' v w := by
        simp only [map_add, smul_add]
        exact integral_add (integrable_smul_contraction hT hb hc v)
          (integrable_smul_contraction hT hb hc w)
      map_smul' z v := by
        simp only [map_smul, RingHom.id_apply, smul_comm _ z]
        exact integral_smul z _ }
    (∫ a, ‖c a‖ ∂ν) fun v ↦ by
      rw [← integral_mul_const]
      refine norm_integral_le_of_norm_le (hc.norm.mul_const _) (.of_forall fun a ↦ ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hb a v) (norm_nonneg _)

theorem smearedOp_apply {T : X → K →L[ℂ] K} (hT : ∀ v, AEStronglyMeasurable (fun a ↦ T a v) ν)
    (hb : ∀ a v, ‖T a v‖ ≤ ‖v‖) {c : X → ℂ} (hc : Integrable c ν) (v : K) :
    smearedOp T hT hb c hc v = ∫ a, c a • T a v ∂ν :=
  rfl

/-- What commutes with every `T_a` commutes with `∫ c(a) T_a dν(a)`. -/
theorem commute_smearedOp [CompleteSpace K] {T : X → K →L[ℂ] K}
    (hT : ∀ v, AEStronglyMeasurable (fun a ↦ T a v) ν) (hb : ∀ a v, ‖T a v‖ ≤ ‖v‖) {c : X → ℂ}
    (hc : Integrable c ν) {B : K →L[ℂ] K} (hB : ∀ a, Commute B (T a)) :
    Commute B (smearedOp T hT hb c hc) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, smearedOp_apply, smearedOp_apply,
    ← ContinuousLinearMap.integral_comp_comm _ (integrable_smul_contraction hT hb hc v)]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  simp only [map_smul]
  exact congrArg (c a • ·) (DFunLike.congr_fun (hB a).eq v)

/-- The matrix elements of `∫ c(a) T_a dν(a)`. -/
theorem inner_smearedOp {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {T : X → K →L[ℂ] K} (hT : ∀ v, AEStronglyMeasurable (fun a ↦ T a v) ν)
    (hb : ∀ a v, ‖T a v‖ ≤ ‖v‖) {c : X → ℂ} (hc : Integrable c ν) (w v : K) :
    ⟪w, smearedOp T hT hb c hc v⟫_ℂ = ∫ a, c a * ⟪w, T a v⟫_ℂ ∂ν := by
  rw [smearedOp_apply, ← integral_inner (integrable_smul_contraction hT hb hc v)]
  simp only [inner_smul_right]

end ManyBody

namespace LGT

namespace CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {V E : Type*} [Fintype E] [DecidableEq E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [SecondCountableTopology G] in
theorem norm_linkShiftOp_apply (e : E) (h : G × G) (Ψ : Lp H 2 (Measure.pi fun _ : E ↦ μ)) :
    ‖linkShiftOp μ H e h Ψ‖ = ‖Ψ‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_linkShift μ e h.1⁻¹ h.2)).norm_map Ψ

/-- **The translations of a link are strongly continuous.** -/
theorem continuous_linkShiftOp_apply (e : E) (Ψ : Lp H 2 (Measure.pi fun _ : E ↦ μ)) :
    Continuous fun h : G × G ↦ linkShiftOp μ H e h Ψ := by
  refine Continuous.compMeasurePreservingLp (f := fun _ : G × G ↦ Ψ) continuous_const
    (g := fun h : G × G ↦ (⟨linkShift e h.1⁻¹ h.2, ?_⟩ : C(E → G, E → G))) ?_
    (fun h ↦ measurePreserving_linkShift μ e _ _) (by simp)
  · exact continuous_id.update e ((continuous_const.mul (continuous_apply e)).mul continuous_const)
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact Continuous.update (f := fun q : (G × G) × (E → G) ↦ q.2) continuous_snd e
      (g := fun q ↦ q.1.1⁻¹ * q.2 e * q.1.2) (by fun_prop)

theorem aestronglyMeasurable_linkShiftOp (e : E) (Ψ : Lp H 2 (Measure.pi fun _ : E ↦ μ)) :
    AEStronglyMeasurable (fun h : G ↦ linkShiftOp μ H e (h, 1) Ψ) μ :=
  ((continuous_linkShiftOp_apply μ e Ψ).comp (by fun_prop :
    Continuous fun h : G ↦ (h, (1 : G)))).aestronglyMeasurable

variable [CompleteSpace H]

variable (H) in
/-- **The electric operator `∫ c(h) Θᴸ_h dμ(h)`** of the link `e`, an operator of the link. Source:
arXiv:1710.11013, appendix `appe`, lines 552–564. -/
def electricOp (e : E) (c : G → ℂ) (hc : Integrable c μ) : linkAlgebra μ H e :=
  ⟨smearedOp (fun h ↦ linkShiftOp μ H e (h, 1)) (aestronglyMeasurable_linkShiftOp μ e)
    (fun h Ψ ↦ (norm_linkShiftOp_apply μ e (h, 1) Ψ).le) c hc,
    (Subalgebra.mem_centralizer_iff ℂ).mpr fun _ hB ↦ (commute_smearedOp _ _ hc fun h ↦
      ((Subalgebra.mem_centralizer_iff ℂ).mp hB _ (.inr ⟨(h, 1), rfl⟩)).symm).eq⟩

theorem electricOp_apply (e : E) {c : G → ℂ} (hc : Integrable c μ)
    (Ψ : Lp H 2 (Measure.pi fun _ : E ↦ μ)) :
    (electricOp μ H e c hc).val Ψ = ∫ h, c h • linkShiftOp μ H e (h, 1) Ψ ∂μ :=
  rfl

omit [CompleteSpace H] [SecondCountableTopology G] in
/-- The matrix element of a translation of a link. -/
theorem inner_linkShiftOp (e : E) (h : G) {ψ : (E → G) → H}
    (hψ : MemLp ψ 2 (Measure.pi fun _ : E ↦ μ)) :
    ⟪hψ.toLp ψ, linkShiftOp μ H e (h, 1) (hψ.toLp ψ)⟫_ℂ =
      ∫ g, ⟪ψ (Function.update g e (h * g e)), ψ g⟫_ℂ ∂Measure.pi fun _ : E ↦ μ := by
  have h2 : linkShiftOp μ H e (h⁻¹, 1) (hψ.toLp ψ) =ᵐ[Measure.pi fun _ : E ↦ μ]
      fun g ↦ ψ (Function.update g e (h * g e)) := by
    filter_upwards [translateOp_toLp _ (measurePreserving_linkShift μ e h⁻¹⁻¹ (1 : G)) hψ]
      with g hg
    refine hg.trans ?_
    rw [linkShift, inv_inv, mul_one]
  have h3 : ⟪hψ.toLp ψ, linkShiftOp μ H e (h, 1) (hψ.toLp ψ)⟫_ℂ =
      ⟪linkShiftOp μ H e (h⁻¹, 1) (hψ.toLp ψ), hψ.toLp ψ⟫_ℂ := by
    have h4 := (Lp.compMeasurePreservingₗᵢ ℂ _
      (measurePreserving_linkShift μ e h⁻¹ (1 : G))).inner_map_map
        (linkShiftOp μ H e (h⁻¹, 1) (hψ.toLp ψ)) (hψ.toLp ψ)
    rw [← h4]
    congr 1
    change _ = (linkShiftOp μ H e (h, 1) * linkShiftOp μ H e (h⁻¹, 1)) (hψ.toLp ψ)
    rw [← map_mul, Prod.mk_mul_mk, mul_inv_cancel, one_mul]
    exact (congrArg (fun A ↦ A (hψ.toLp ψ)) (map_one (linkShiftOp μ H e))).symm
  rw [h3, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h2, hψ.coeFn_toLp] with g h1 h2
  rw [h1, h2]

omit [CompleteSpace H] in
private theorem integrable_electric (e : E) {c : G → ℂ} (hc : Integrable c μ) {ψ : (E → G) → H}
    (hψ : MemLp ψ 2 (Measure.pi fun _ : E ↦ μ)) :
    Integrable (Function.uncurry fun (h : G) (g : E → G) ↦
      c h * ⟪ψ (Function.update g e (h * g e)), ψ g⟫_ℂ)
      (μ.prod (Measure.pi fun _ : E ↦ μ)) := by
  set ν := Measure.pi fun _ : E ↦ μ with hν
  have hS : MeasurePreserving (fun q : G × (E → G) ↦ (q.1, Function.update q.2 e (q.1 * q.2 e)))
      (μ.prod ν) (μ.prod ν) := by
    refine MeasurePreserving.skew_product (MeasurePreserving.id μ)
      (g := fun (h : G) (g : E → G) ↦ Function.update g e (h * g e)) ?_ (.of_forall fun h ↦ ?_)
    · refine Continuous.measurable ?_
      exact Continuous.update (f := fun q : G × (E → G) ↦ q.2) continuous_snd e
        (g := fun q ↦ q.1 * q.2 e) (by fun_prop)
    · refine Eq.trans (congrArg (Measure.map · ν) (funext fun g ↦ ?_))
        (measurePreserving_linkShift μ e h 1).map_eq
      rw [linkShift, mul_one]
  have hm := (measurePreserving_snd (μ := μ) (ν := ν)).comp hS
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (h : G) (g : E → G) ↦
      c h * ⟪ψ (Function.update g e (h * g e)), ψ g⟫_ℂ) (μ.prod ν) :=
    (hc.aestronglyMeasurable.comp_measurePreserving measurePreserving_fst).mul
      ((hψ.aestronglyMeasurable.comp_measurePreserving hm).inner
        (hψ.aestronglyMeasurable.comp_measurePreserving measurePreserving_snd))
  have h1 : Integrable (fun q : G × (E → G) ↦ ‖c q.1‖ * ‖ψ q.2‖ ^ 2) (μ.prod ν) :=
    hc.norm.mul_prod (hψ.integrable_norm_pow two_ne_zero)
  have h2 := hS.integrable_comp_of_integrable h1
  refine (h2.add h1).mono' hmeas (.of_forall fun q ↦ ?_)
  simp only [Function.uncurry, norm_mul, Pi.add_apply, Function.comp_apply, ← mul_add]
  refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
  nlinarith [sq_nonneg (‖ψ (Function.update q.2 e (q.1 * q.2 e))‖ - ‖ψ q.2‖),
    sq_nonneg ‖ψ (Function.update q.2 e (q.1 * q.2 e))‖, sq_nonneg ‖ψ q.2‖]

/-- The matrix element of an electric operator. -/
theorem inner_electricOp (e : E) {c : G → ℂ} (hc : Integrable c μ) {ψ : (E → G) → H}
    (hψ : MemLp ψ 2 (Measure.pi fun _ : E ↦ μ)) :
    ⟪hψ.toLp ψ, (electricOp μ H e c hc).val (hψ.toLp ψ)⟫_ℂ =
      ∫ g, ∫ h, c h * ⟪ψ (Function.update g e (h * g e)), ψ g⟫_ℂ ∂μ
        ∂Measure.pi fun _ : E ↦ μ := by
  rw [← integral_integral_swap (integrable_electric μ e hc hψ)]
  refine (inner_smearedOp (T := fun h ↦ linkShiftOp μ H e (h, 1))
    (aestronglyMeasurable_linkShiftOp μ e)
    (fun h Ψ ↦ (norm_linkShiftOp_apply μ e (h, 1) Ψ).le) hc _ _).trans ?_
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  dsimp only
  rw [inner_linkShiftOp, integral_const_mul]

variable {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} (hD : Continuous D)
  {AM : V → Type*} [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  (Λ : Lattice V E) (emb : ∀ v, AM v →ₐ[ℂ] (H →L[ℂ] H))
  (hemb : ∀ ⦃v v' : V⦄, v ≠ v' → ∀ a b, Commute (emb v a) (emb v' b))
  (matter : ∀ v, Matter D (AM v))

/-- **The expectation value of the electric operator** `∫ c(h) Θᴸ_h dμ(h)` of the link `e` is the
average over `p` of `∫ c(h) ⟨ψ(𝒢[e ↦ h 𝒢(e)])|ψ(𝒢)⟩ dμ(h) / ⟨ψ(𝒢)|ψ(𝒢)⟩`. Source:
arXiv:1710.11013, appendix `appe`, lines 552–587. -/
theorem expect_electric (e : E) {c : G → ℂ} (hc : Integrable c μ) {ψ : (E → G) → H}
    (hψ : MemLp ψ 2 (Measure.pi fun _ : E ↦ μ)) :
    expect ((matterSystem μ hD Λ emb hemb matter).linkEmb e (electricOp μ H e c hc))
        (hψ.toLp ψ) =
      ∫ g, (∫ h, c h * ⟪ψ (Function.update g e (h * g e)), ψ g⟫_ℂ ∂μ) / ⟪ψ g, ψ g⟫_ℂ *
        (density (Measure.pi fun _ : E ↦ μ) ψ g : ℂ) ∂Measure.pi fun _ : E ↦ μ := by
  exact expect_eq_integral_div hψ (inner_electricOp μ e hc hψ) fun g h ↦ by simp [h]

end CompactGroup

end LGT

end
