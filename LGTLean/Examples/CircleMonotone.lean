/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleDeconfinement
import LGTLean.Examples.SpatialAreaLaw
import LGTLean.Net.GinibreOrder

/-!
# Draft
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions Filter Topology LGT.FluxTail
open scoped InnerProductSpace lp TensorProduct ComplexOrder

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

namespace YangMills

/-! ### Means of traces over a compact space of operators -/

section Means

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [IsProbabilityMeasure ν] {Γ : X → 𝓗 →L[ℂ] 𝓗}

theorem continuous_tsum_inner (hΓc : ∀ f f', Continuous fun g ↦ ⟪f, Γ g f'⟫_ℂ)
    (hΓ : ∀ g f, ‖Γ g f‖ ≤ ‖f‖) {ζ : Type*} {r : ζ → ℝ} (hr0 : ∀ k, 0 ≤ r k) (hr : Summable r)
    (f f' : ζ → 𝓗) {M : ℝ} (hM : ∀ k, ‖f k‖ * ‖f' k‖ ≤ M) :
    Continuous (fun g ↦ ∑' k, (r k : ℂ) * ⟪f k, Γ g (f' k)⟫_ℂ) ∧
      ∀ g, ‖∑' k, (r k : ℂ) * ⟪f k, Γ g (f' k)⟫_ℂ‖ ≤ (∑' k, r k) * M := by
  have hbd : ∀ k g, ‖(r k : ℂ) * ⟪f k, Γ g (f' k)⟫_ℂ‖ ≤ r k * M := fun k g ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr0 k)]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (hr0 k)
    exact (mul_le_mul_of_nonneg_left (hΓ g _) (norm_nonneg _)).trans (hM k)
  exact ⟨continuous_tsum (fun k ↦ continuous_const.mul (hΓc _ _)) (hr.mul_right M) hbd,
    fun g ↦ tsum_of_norm_bounded (hr.hasSum.mul_right M) fun k ↦ hbd k g⟩

/-- **Means of traces as limits of the means of regularized traces.** -/
theorem exists_tendsto_means (hΓc : ∀ f f', Continuous fun g ↦ ⟪f, Γ g f'⟫_ℂ)
    (hΓ : ∀ g f, ‖Γ g f‖ ≤ ‖f‖) {η ι : Type*} (v : HilbertBasis η ℂ 𝓗) (w : HilbertBasis ι ℂ 𝓗)
    {W : 𝓗 →L[ℂ] 𝓗} {p : η → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp : Summable p)
    (hW : ∀ k, W (v k) = (p k : ℂ) • v k) {R A : ℕ → 𝓗 →L[ℂ] 𝓗}
    (hR : ∀ f, Tendsto (fun n ↦ R n f) atTop (𝓝 (W f))) {q : ℕ → ι → ℝ} (hq0 : ∀ i j, 0 ≤ q i j)
    (hq : ∀ i, Summable (q i)) (hA : ∀ i j, A i (w j) = (q i j : ℂ) • w j)
    (hA1 : ∀ f, Tendsto (fun i ↦ A i f) atTop (𝓝 f)) {F : X → ℂ} (hF : Continuous F) :
    ∃ l : ℕ → ℂ, (∀ i, Tendsto (fun j ↦ ∫ g, F g *
        ∑' y, (q i y : ℂ) * ⟪w y, R j (Γ g (w y))⟫_ℂ ∂ν) atTop (𝓝 (l i))) ∧
      Tendsto l atTop (𝓝 (∫ g, F g * ∑' k, (p k : ℂ) * ⟪v k, Γ g (v k)⟫_ℂ ∂ν)) := by
  obtain ⟨CF, hCF⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hCF0 : 0 ≤ CF := (norm_nonneg _).trans (hCF (Classical.arbitrary X) (Set.mem_univ _))
  obtain ⟨CR, hCR⟩ : ∃ C, ∀ j, ‖R j‖ ≤ C := banach_steinhaus fun f ↦ by
    obtain ⟨C, hC⟩ := (hR f).norm.bddAbove_range
    exact ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩
  obtain ⟨CA, hCA⟩ : ∃ C, ∀ j, ‖A j‖ ≤ C := banach_steinhaus fun f ↦ by
    obtain ⟨C, hC⟩ := (hA1 f).norm.bddAbove_range
    exact ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩
  have hreg : ∀ i j, Continuous (fun g ↦ ∑' y, (q i y : ℂ) * ⟪w y, R j (Γ g (w y))⟫_ℂ) ∧
      ∀ g, ‖∑' y, (q i y : ℂ) * ⟪w y, R j (Γ g (w y))⟫_ℂ‖ ≤ (∑' y, q i y) * CR := fun i j ↦ by
    have h1 := continuous_tsum_inner hΓc hΓ (hq0 i) (hq i)
      (fun y ↦ ContinuousLinearMap.adjoint (R j) (w y)) (fun y ↦ w y) (M := CR) fun y ↦ by
        rw [w.orthonormal.1, mul_one]
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [w.orthonormal.1, mul_one, LinearIsometryEquiv.norm_map]
        exact hCR j
    simpa only [ContinuousLinearMap.adjoint_inner_left] using h1
  have hlc : ∀ i, Continuous (fun g ↦ ∑' k, (p k : ℂ) * ⟪v k, Γ g (A i (v k))⟫_ℂ) ∧
      ∀ g, ‖∑' k, (p k : ℂ) * ⟪v k, Γ g (A i (v k))⟫_ℂ‖ ≤ (∑' k, p k) * CA := fun i ↦
    continuous_tsum_inner hΓc hΓ hp0 hp (fun k ↦ v k) (fun k ↦ A i (v k)) fun k ↦ by
      rw [v.orthonormal.1, one_mul]
      refine ((A i).le_opNorm _).trans ?_
      rw [v.orthonormal.1, mul_one]
      exact hCA i
  refine ⟨fun i ↦ ∫ g, F g * ∑' k, (p k : ℂ) * ⟪v k, Γ g (A i (v k))⟫_ℂ ∂ν, fun i ↦ ?_, ?_⟩
  · refine tendsto_integral_of_dominated_convergence (fun _ ↦ CF * ((∑' y, q i y) * CR))
      (fun j ↦ (hF.mul (hreg i j).1).aestronglyMeasurable) (integrable_const _)
      (fun j ↦ .of_forall fun g ↦ ?_) (.of_forall fun g ↦ ?_)
    · rw [norm_mul]
      exact mul_le_mul (hCF g (Set.mem_univ _)) ((hreg i j).2 g) (norm_nonneg _) hCF0
    · refine Tendsto.const_mul _ ?_
      rw [← tsum_inner_swap v w hp0 hp (hq0 i) (hq i) hW (hA i) (Γ g)]
      exact tendsto_tsum_inner w (hq0 i) (hq i) hR (ContinuousLinearMap.id ℂ 𝓗) (Γ g)
  · refine tendsto_integral_of_dominated_convergence (fun _ ↦ CF * ((∑' k, p k) * CA))
      (fun i ↦ (hF.mul (hlc i).1).aestronglyMeasurable) (integrable_const _)
      (fun i ↦ .of_forall fun g ↦ ?_) (.of_forall fun g ↦ ?_)
    · rw [norm_mul]
      exact mul_le_mul (hCF g (Set.mem_univ _)) ((hlc i).2 g) (norm_nonneg _) hCF0
    · exact (tendsto_tsum_inner v hp0 hp (W := ContinuousLinearMap.id ℂ 𝓗) hA1 (Γ g)
        (ContinuousLinearMap.id ℂ 𝓗)).const_mul _

end Means

/-! ### A regularized trace as a double integral -/

section Trace

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  (hb : IsLinkBasis μ hD hU T b ev o c₀) (hT : IsColourBasis T) (hinj : Function.Injective D)
  {a : E → ℝ}

include hT hinj in
/-- **The trace of `e^{-s H_E} R Γ(g)`** for an operator `R` with a bounded kernel. -/
theorem IsLinkBasis.tsum_regularized_eq
    {J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
    (hJ : ∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ hD ψ) (ha : ∀ e, 0 < a e) {s : ℝ}
    (hs : 0 < s) {R : ConfigL2 E κ →L[ℂ] ConfigL2 E κ} {K : (E → G) → (E → G) → ℝ}
    (hK : HasKernel J R K) (g : V → G) :
    ∑' y : E → κ, (Real.exp (-(s * ∑ e, a e * ev (y e))) : ℂ) *
        ⟪ketL2 y, R (linksGaugeL2 b Λ g (ketL2 y))⟫_ℂ =
      ∫ y, ∫ x, (((∏ e, heatDensity b hb.finite (s * a e) ((x e)⁻¹ * y e)) *
        K y (GroupElement.gaugeAct (Λ := Λ) g x) : ℝ) : ℂ)
          ∂Measure.pi (fun _ : E ↦ μ) ∂Measure.pi (fun _ : E ↦ μ) := by
  classical
  have := secondCountableTopology hD hinj
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  have hs1 : ∀ s, 0 < s → Summable fun k ↦ Real.exp (-(s * ev k)) :=
    fun s hs ↦ summable_exp_ev hb hT hs
  have hev := hb.ev_nonneg_of_isColourBasis hT
  have hcountκ : Countable κ := by
    have h1 := (hs1 1 one_pos).countable_support
    have h2 : (Function.support fun k ↦ Real.exp (-(1 * ev k))) = Set.univ :=
      Set.eq_univ_of_forall fun k ↦ (Real.exp_pos _).ne'
    rw [h2] at h1
    exact Set.countable_univ_iff.1 h1
  have hcount : Countable (E → κ) := inferInstance
  have hstep : ∀ (f : ConfigL2 E κ) (k : E → κ),
      electricStep ev a s f k = Real.exp (-(s * ∑ e, a e * ev (k e))) * f k :=
    electricStep_apply hev (fun e ↦ (ha e).le) hs.le
  have hAk : HasKernel J (electricStep ev a s) fun x y ↦
      ∏ e, heatDensity b hb.finite (s * a e) ((x e)⁻¹ * y e) :=
    hb.hasKernel_heat hT hinj hJ (s := fun e ↦ s * a e) (fun e ↦ mul_pos hs (ha e)) fun f k ↦ by
      rw [hstep, Finset.mul_sum]
      simp only [mul_assoc]
  obtain ⟨CK, hCK⟩ := hK.bounded
  have hact : Measurable fun u : E → G ↦ GroupElement.gaugeAct (Λ := Λ) g u := by
    refine Measurable.of_eval fun e ↦ ?_
    have h3 : Measurable fun u : E → G ↦ g (Λ.src e) * u e * (g (Λ.dst e))⁻¹ := by fun_prop
    exact h3
  let w : HilbertBasis (E → κ) ℂ (ConfigL2 E κ) := ⟨LinearIsometryEquiv.refl ℂ _⟩
  have hwk : ∀ y, w y = ketL2 y := fun y ↦ rfl
  have hstepk : ∀ (y : E → κ) (f : ConfigL2 E κ), ⟪ketL2 y, electricStep ev a s f⟫_ℂ =
      (Real.exp (-(s * ∑ e, a e * ev (y e))) : ℂ) * ⟪ketL2 y, f⟫_ℂ := fun y f ↦ by
    rw [inner_ketL2, inner_ketL2, hstep]
  have hm2 : Measurable (Function.uncurry fun (y x : E → G) ↦
      (K y (GroupElement.gaugeAct (Λ := Λ) g x) : ℂ)) :=
    Complex.measurable_ofReal.comp (hK.measurable.comp
      (measurable_fst.prodMk (hact.comp measurable_snd)))
  have hbd2 : ∀ y x, ‖(K y (GroupElement.gaugeAct (Λ := Λ) g x) : ℂ)‖ ≤ CK := fun y x ↦ by
    rw [Complex.norm_real]
    exact hCK _ _
  have hZ : ∀ f, J ((R * linksGaugeL2 b Λ g) f) =ᵐ[Measure.pi fun _ : E ↦ μ] fun y ↦
      ∫ x, (K y (GroupElement.gaugeAct (Λ := Λ) g x) : ℂ) * J f x
        ∂Measure.pi fun _ : E ↦ μ := fun f ↦ by
    have hgp := CompactGroup.measurePreserving_gaugeAct μ Λ g
    have h3 : (fun x ↦ J (linksGaugeL2 b Λ g f) (GroupElement.gaugeAct (Λ := Λ) g x))
        =ᵐ[Measure.pi fun _ : E ↦ μ] fun x ↦ J f x := by
      filter_upwards [hgp.quasiMeasurePreserving.ae (CompactGroup.coeFn_gaugeL2 μ Λ g (J f))]
        with u h4
      rw [linksGaugeL2, hb.waveIso_gauge hJ, h4]
      congr 1
      funext e
      rw [GroupElement.gaugeAct]
      group
    filter_upwards [hK.apply (linksGaugeL2 b Λ g f)] with y h4
    change J (R (linksGaugeL2 b Λ g f)) y = _
    have h6 : AEStronglyMeasurable (fun u ↦ (K y u : ℂ) * J (linksGaugeL2 b Λ g f) u)
        ((Measure.pi fun _ : E ↦ μ).map (GroupElement.gaugeAct (Λ := Λ) g)) := by
      rw [hgp.map_eq]
      exact (Complex.measurable_ofReal.comp (hK.measurable.comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable.mul
          (integrable_coe _).aestronglyMeasurable
    have h7 := integral_map hgp.measurable.aemeasurable h6
    rw [hgp.map_eq] at h7
    rw [h4, h7]
    refine integral_congr_ae ?_
    filter_upwards [h3] with x h8
    rw [h8]
  have h1 := hasSum_inner_mul_kernel hAk hm2 hbd2 hZ w
  simp only [hwk, hstepk] at h1
  refine h1.tsum_eq.trans ?_
  refine integral_congr_ae (.of_forall fun y ↦ integral_congr_ae (.of_forall fun x ↦ ?_))
  dsimp only
  rw [Complex.ofReal_mul]

variable {P η : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {β₀ : ℝ}
  {ψ : η → ConfigL2 E κ} {lam p : η → ℝ} {z : ℝ}

/-- The regularized trace with `j + 1` time steps. -/
def regTrace (b : Module.Basis κ ℂ (Space D)) (Λ : Lattice V E) (ev : κ → ℝ) (a : E → ℝ)
    (R : ConfigL2 E κ →L[ℂ] ConfigL2 E κ) (s : ℝ) (g : V → G) : ℂ :=
  ∑' y : E → κ, (Real.exp (-(s * ∑ e, a e * ev (y e))) : ℂ) *
    ⟪ketL2 y, R (linksGaugeL2 b Λ g (ketL2 y))⟫_ℂ

variable {hb}

/-- **Means over the gauge transformations as limits of regularized traces.** -/
theorem IsPureThermal.exists_regularized (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z)
    (hT : IsColourBasis T) (hinj : Function.Injective D) (ha : ∀ e, 0 < a e) (hβ₀ : 0 < β₀) :
    ∃ (J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ))
      (B : ℝ → ConfigL2 E κ →L[ℂ] ConfigL2 E κ),
      (∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ hD ψ) ∧
      (∀ h f, J (B h f) =ᵐ[Measure.pi fun _ : E ↦ μ] fun u ↦
        ((Real.exp (-(h * ∑ p, plaquetteValue D β plaq p u)) : ℝ) : ℂ) * J f u) ∧
      ∀ s : ℕ → ℝ, (∀ i, 0 < s i) → Tendsto s atTop (𝓝 0) → ∀ F : (V → G) → ℂ, Continuous F →
        ∃ l : ℕ → ℂ, (∀ i, Tendsto (fun j : ℕ ↦ ∫ g, F g * regTrace b Λ ev a
          ((electricStep ev a (β₀ / (j + 1 : ℕ)) * B (β₀ / (j + 1 : ℕ))) ^ j *
            electricStep ev a (β₀ / (j + 1 : ℕ))) (s i) g ∂Measure.pi fun _ : V ↦ μ) atTop
              (𝓝 (l i))) ∧
          Tendsto l atTop (𝓝 (∫ g, F g * loopPartition b Λ β₀ ψ lam g
            ∂Measure.pi fun _ : V ↦ μ)) := by
  classical
  have := secondCountableTopology hD hinj
  have hev := hb.ev_nonneg_of_isColourBasis hT
  have hu : ∀ k : E → κ, 0 ≤ ∑ e, a e * ev (k e) := fun k ↦
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e).le (hev _)
  obtain ⟨J, hJ⟩ := hb.exists_waveIso (V := V) (E := E) hinj Λ
  obtain ⟨v, hv⟩ := h.thermal.exists_hilbertBasis h.complete
  have heig : ∀ k x, ((∑ e, a e * ev (x e) : ℝ) : ℂ) * v k x +
      (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (v k) x = lam k * v k x := fun k x ↦ by
    rw [hv]
    exact h.thermal.eigen k x
  set S := ∑ p, hb.magneticOperator (β p) (plaq p).2.steps with hS
  have hlam : ∀ k, 0 ≤ lam k + ‖S‖ := fun k ↦ by linarith [h.thermal.neg_le_eigenvalue hu k]
  set W : ConfigL2 E κ →L[ℂ] ConfigL2 E κ :=
    (Real.exp (β₀ * ‖S‖) : ℂ) • expOp v hlam hβ₀.le with hWdef
  have hW : ∀ k, W (v k) = (Real.exp (-(β₀ * lam k)) : ℂ) • v k := fun k ↦ by
    have h1 : expOp v hlam hβ₀.le (v k) = (Real.exp (-(β₀ * (lam k + ‖S‖))) : ℂ) • v k := by
      refine v.repr.injective (lp.ext (funext fun l ↦ ?_))
      rw [expOp, repr_specOp, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, v.repr_self]
      by_cases hl : l = k
      · rw [hl]
      · rw [lp.single_apply_ne _ _ _ hl, mul_zero, mul_zero]
    change (Real.exp (β₀ * ‖S‖) : ℂ) • expOp v hlam hβ₀.le (v k) = _
    rw [h1, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  obtain ⟨B, M, hM0, hB, hB1, hB2⟩ := hb.exists_magneticStep (β := β) (plaq := plaq) hJ
  have hstep : ∀ r, 0 < r → ∀ (f : ConfigL2 E κ) (k : E → κ),
      electricStep ev a r f k = Real.exp (-(r * ∑ e, a e * ev (k e))) * f k := fun r hr ↦
    electricStep_apply hev (fun e ↦ (ha e).le) hr.le
  have hlim := tendsto_product_formula hu heig hstep hB1 (by positivity : 0 < (M + 1)⁻¹) hB2 hM0
    hβ₀ hW
  refine ⟨J, B, hJ, hB, fun s hs0 hsl F hF ↦ ?_⟩
  set R : ℕ → ConfigL2 E κ →L[ℂ] ConfigL2 E κ := fun j ↦
    (electricStep ev a (β₀ / (j + 1 : ℕ)) * B (β₀ / (j + 1 : ℕ))) ^ j *
      electricStep ev a (β₀ / (j + 1 : ℕ)) with hR
  let w : HilbertBasis (E → κ) ℂ (ConfigL2 E κ) := ⟨LinearIsometryEquiv.refl ℂ _⟩
  have hwk : ∀ y, w y = ketL2 y := fun y ↦ rfl
  set q : ℕ → (E → κ) → ℝ := fun i y ↦ Real.exp (-(s i * ∑ e, a e * ev (y e))) with hq
  have hq0 : ∀ i y, 0 ≤ q i y := fun i y ↦ (Real.exp_pos _).le
  have hqs : ∀ i, Summable (q i) := fun i ↦ (isPureThermal_ketL2 (hb := hb) (Λ := Λ)
    (plaq := plaq) hT ha (hs0 i)).thermal.summable_exp
  have hA : ∀ i y, electricStep ev a (s i) (w y) = (q i y : ℂ) • w y := fun i y ↦ by
    refine lp.ext (funext fun x ↦ ?_)
    rw [hstep _ (hs0 i), hwk]
    change _ = (Real.exp (-(s i * ∑ e, a e * ev (y e))) : ℂ) * ketL2 y x
    by_cases hxy : x = y
    · rw [hxy]
    · rw [ketL2_apply, ite_eq_right hxy, mul_zero, mul_zero]
  have hA1 : ∀ f, Tendsto (fun i ↦ electricStep ev a (s i) f) atTop (𝓝 f) :=
    tendsto_diagonal hu hstep hs0 hsl
  have hps := h.thermal.summable_exp
  have key := exists_tendsto_means (ν := Measure.pi fun _ : V ↦ μ)
    (Γ := fun g : V → G ↦ linksGaugeL2 b Λ g) (continuous_inner_linksGaugeL2 hb)
    (norm_linksGaugeL2_apply_le (hb := hb)) v w (fun k ↦ (Real.exp_pos (-(β₀ * lam k))).le) hps hW
    (R := R) (A := fun i ↦ electricStep ev a (s i)) hlim hq0 hqs hA hA1 hF
  simp only [hv] at key
  exact key

end Trace

/-! ### The kernels of the product formula for `U(1)` -/

section Kernels

variable {E V P : Type} [Fintype E] [Fintype P] {Λ : Lattice V E}

omit [Fintype E] in
/-- The holonomy of a path is a character of the configurations. -/
theorem exists_holonomyHom : ∀ {x y : V} (p : Λ.Path x y), ∃ χ : (E → Circle) →* Circle,
    Continuous χ ∧ ∀ u, χ u = p.holonomy u
  | _, _, .nil _ => ⟨1, continuous_const, fun _ ↦ rfl⟩
  | _, _, .forward e p => by
    obtain ⟨χ, hχ, h⟩ := exists_holonomyHom p
    exact ⟨Pi.evalMonoidHom (fun _ : E ↦ Circle) e * χ, (continuous_apply e).mul hχ, fun u ↦ by
      rw [Lattice.Path.holonomy, ← h]; rfl⟩
  | _, _, .backward e p => by
    obtain ⟨χ, hχ, h⟩ := exists_holonomyHom p
    exact ⟨(Pi.evalMonoidHom (fun _ : E ↦ Circle) e)⁻¹ * χ, (continuous_apply e).inv.mul hχ,
      fun u ↦ by rw [Lattice.Path.holonomy, ← h]; rfl⟩

/-- The character `u_e⁻¹ v_e`. -/
def linkHom (e : E) : (E → Circle) × (E → Circle) →* Circle :=
  ((Pi.evalMonoidHom (fun _ : E ↦ Circle) e).comp (MonoidHom.fst _ _))⁻¹ *
    (Pi.evalMonoidHom (fun _ : E ↦ Circle) e).comp (MonoidHom.snd _ _)

omit [Fintype E] in
theorem linkHom_apply (e : E) (p : (E → Circle) × (E → Circle)) :
    linkHom e p = (p.1 e)⁻¹ * p.2 e := rfl

omit [Fintype E] in
theorem continuous_linkHom (e : E) : Continuous (linkHom e) :=
  ((continuous_apply e).comp continuous_fst).inv.mul ((continuous_apply e).comp continuous_snd)

/-- The kernel of an electric step. -/
def stepKer (s : E → ℝ) (p : (E → Circle) × (E → Circle)) : ℝ :=
  ∏ e, circleHeat (s e) (linkHom e p)

/-- The factor of a magnetic step. -/
def cosFactor (χ : P → (E → Circle) →* Circle) (J : P → ℝ) (u : E → Circle) : ℝ :=
  ∏ p, Real.exp (J p * (χ p u : ℂ).re)

/-- The kernel of `(A B)^j A`. -/
def pathKer (μ : Measure Circle) (χ : P → (E → Circle) →* Circle) (s : E → ℝ) (J : P → ℝ) :
    ℕ → (E → Circle) × (E → Circle) → ℝ
  | 0 => stepKer s
  | j + 1 => fun p ↦ ∫ w, pathKer μ χ s J j (p.1, w) * (cosFactor χ J w * stepKer s (w, p.2))
      ∂Measure.pi fun _ : E ↦ μ

variable {χ : P → (E → Circle) →* Circle} (hχ : ∀ p, Continuous (χ p)) {s s' : E → ℝ}
  {J J' : P → ℝ} {μ : Measure Circle} [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

theorem isAngleWeight_stepKer (hs : ∀ e, 0 < s e) : IsAngleWeight (stepKer s) := by
  have h : ∀ e, IsAngleWeight fun p : (E → Circle) × (E → Circle) ↦
      circleHeat (s e) (linkHom e p) := fun e ↦
    (IsAngleWeight.circleHeat (hs e)).comp (φ := linkHom e) (continuous_linkHom e)
  exact IsAngleWeight.prod Finset.univ h

theorem isLessOrdered_stepKer (hs : ∀ e, 0 < s e) (hs' : ∀ e, 0 < s' e) (h : ∀ e, s' e ≤ s e) :
    IsLessOrdered (stepKer s) (stepKer s') := by
  have h1 : ∀ (s : E → ℝ), (∀ e, 0 < s e) → ∀ e, IsAngleWeight
      fun p : (E → Circle) × (E → Circle) ↦ circleHeat (s e) (linkHom e p) := fun s hs e ↦
    (IsAngleWeight.circleHeat (hs e)).comp (φ := linkHom e) (continuous_linkHom e)
  have h2 : ∀ e, IsLessOrdered (fun p : (E → Circle) × (E → Circle) ↦
      circleHeat (s e) (linkHom e p)) fun p ↦ circleHeat (s' e) (linkHom e p) := fun e ↦
    (IsLessOrdered.circleHeat (hs' e) (h e)).comp (ψ := linkHom e) (continuous_linkHom e)
  exact IsLessOrdered.prod Finset.univ h2 (h1 s hs) (h1 s' hs')

include hχ

theorem isAngleWeight_cosFactor (hJ : ∀ p, 0 ≤ J p) : IsAngleWeight (cosFactor χ J) :=
  .prod _ fun p ↦ (IsAngleWeight.exp_re (hJ p)).comp (hχ p)

theorem isLessOrdered_cosFactor (hJ : ∀ p, 0 ≤ J p) (h : ∀ p, J p ≤ J' p) :
    IsLessOrdered (cosFactor χ J) (cosFactor χ J') :=
  .prod _ (fun p ↦ (IsLessOrdered.exp_re (hJ p) (h p)).comp (hχ p))
    (fun p ↦ (IsAngleWeight.exp_re (hJ p)).comp (hχ p))
    fun p ↦ (IsAngleWeight.exp_re ((hJ p).trans (h p))).comp (hχ p)

omit hχ [Fintype E] in
theorem exists_sq_pi (z : E → Circle) : ∃ y, y * y = z := by
  have h : ∀ z : Circle, ∃ w, w * w = z := fun z ↦ by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    exact ⟨Circle.exp (θ / 2), by rw [← Circle.exp_add, add_halves]⟩
  choose y hy using fun e ↦ h (z e)
  exact ⟨y, funext hy⟩

/-- The integrand of one step, on the triples of configurations. -/
def tripleWeight (K : (E → Circle) × (E → Circle) → ℝ) (χ : P → (E → Circle) →* Circle)
    (s : E → ℝ) (J : P → ℝ) (q : ((E → Circle) × (E → Circle)) × (E → Circle)) : ℝ :=
  K (q.1.1, q.2) * (cosFactor χ J q.2 * stepKer s (q.2, q.1.2))

omit hχ in
/-- The pairs of configurations in a triple. -/
theorem tripleHoms : ∃ φ₁ φ₂ : ((E → Circle) × (E → Circle)) × (E → Circle) →*
    (E → Circle) × (E → Circle), Continuous φ₁ ∧ Continuous φ₂ ∧
      (∀ q, φ₁ q = (q.1.1, q.2)) ∧ ∀ q, φ₂ q = (q.2, q.1.2) :=
  ⟨((MonoidHom.fst _ _).comp (MonoidHom.fst _ _)).prod (MonoidHom.snd _ _),
    (MonoidHom.snd _ _).prod ((MonoidHom.snd _ _).comp (MonoidHom.fst _ _)),
    (continuous_fst.comp continuous_fst).prodMk continuous_snd,
    continuous_snd.prodMk (continuous_snd.comp continuous_fst), fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem isAngleWeight_tripleWeight {K : (E → Circle) × (E → Circle) → ℝ} (hK : IsAngleWeight K)
    (hs : ∀ e, 0 < s e) (hJ : ∀ p, 0 ≤ J p) : IsAngleWeight (tripleWeight K χ s J) := by
  obtain ⟨φ₁, φ₂, h1, h2, h3, h4⟩ := tripleHoms (E := E)
  have h := (hK.comp h1).mul (((isAngleWeight_cosFactor hχ hJ).comp
    (φ := MonoidHom.snd ((E → Circle) × (E → Circle)) (E → Circle)) continuous_snd).mul
      ((isAngleWeight_stepKer hs).comp h2))
  simp only [h3, h4] at h
  exact h

theorem isAngleWeight_pathKer (hs : ∀ e, 0 < s e) (hJ : ∀ p, 0 ≤ J p) (j : ℕ) :
    IsAngleWeight (pathKer μ χ s J j) := by
  induction j with
  | zero => exact isAngleWeight_stepKer hs
  | succ j ih =>
    exact (isAngleWeight_tripleWeight hχ ih hs hJ).marginal (μ := Measure.pi fun _ : E ↦ μ)
      exists_sq_pi

theorem isLessOrdered_pathKer (hs : ∀ e, 0 < s e) (hs' : ∀ e, 0 < s' e) (h : ∀ e, s' e ≤ s e)
    (hJ : ∀ p, 0 ≤ J p) (hJJ : ∀ p, J p ≤ J' p) (j : ℕ) :
    IsLessOrdered (pathKer μ χ s J j) (pathKer μ χ s' J' j) := by
  have hJ' : ∀ p, 0 ≤ J' p := fun p ↦ (hJ p).trans (hJJ p)
  induction j with
  | zero => exact isLessOrdered_stepKer hs hs' h
  | succ j ih =>
    have hW := isAngleWeight_tripleWeight hχ (isAngleWeight_pathKer (μ := μ) hχ hs hJ j) hs hJ
    have hW' := isAngleWeight_tripleWeight hχ (isAngleWeight_pathKer (μ := μ) hχ hs' hJ' j) hs' hJ'
    refine IsLessOrdered.marginal (μ := Measure.pi fun _ : E ↦ μ) exists_sq_pi
      (W := tripleWeight (pathKer μ χ s J j) χ s J)
      (W' := tripleWeight (pathKer μ χ s' J' j) χ s' J') ?_ hW.continuous hW'.continuous
    obtain ⟨φ₁, φ₂, h1, h2, h3, h4⟩ := tripleHoms (E := E)
    have hsnd : Continuous (MonoidHom.snd ((E → Circle) × (E → Circle)) (E → Circle)) :=
      continuous_snd
    have h5 := (ih.comp h1).mul (((isLessOrdered_cosFactor hχ hJ hJJ).comp hsnd).mul
      ((isLessOrdered_stepKer hs hs' h).comp h2) ((isAngleWeight_cosFactor hχ hJ).comp hsnd)
        ((isAngleWeight_cosFactor hχ hJ').comp hsnd) ((isAngleWeight_stepKer hs).comp h2)
          ((isAngleWeight_stepKer hs').comp h2))
      ((isAngleWeight_pathKer hχ hs hJ j).comp h1) ((isAngleWeight_pathKer hχ hs' hJ' j).comp h1)
      (((isAngleWeight_cosFactor hχ hJ).comp hsnd).mul ((isAngleWeight_stepKer hs).comp h2))
      (((isAngleWeight_cosFactor hχ hJ').comp hsnd).mul ((isAngleWeight_stepKer hs').comp h2))
    simp only [h3, h4] at h5
    exact h5

end Kernels

end YangMills

end LGT

end
