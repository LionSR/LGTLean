/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleDeconfinement
import LGTLean.Examples.SpatialAreaLaw
import LGTLean.Net.GinibreOrder

/-!
# Compact QED at positive temperature: the free energy of static charges is monotone

The gauge group `U(1)` on a finite lattice without a cutoff of the links, with any set of plaquettes
and

`H = Σ_e a_e E_e² + Σ_p β_p (U_p + h.c.)`, `a_e > 0`, `β_p ≤ 0`.

**Main result** (`LGT.YangMills.IsPureThermal.circle_static_mul_le`). The ratio `Z_{xy}/Z` of the
partition functions with and without two static charges decreases with every `a_e/T` and increases
with every `|β_p|/T`.

*Proof.* `Z_{xy}` and `Z` are the integrals of `Tr (e^{-H/T} Γ(g))` over the gauge transformations
`g`, with and without the factor `g_x ḡ_y`. A factor `e^{-ε H_E}` is inserted into the trace, and
`e^{-H/T}` is replaced by the products of the product formula
(`LGT.YangMills.IsPureThermal.exists_regularized`). The trace is then an integral over closed paths
(`LGT.YangMills.IsLinkBasis.tsum_regularized_eq`), and for `U(1)` a model of angles: `g` and the
configurations of the links at every step (`LGT.YangMills.re_integral_regTrace`). Its weights are
heat kernels with the times `h a_e/2` and factors `e^{2 h |β_p| cos}`, and Ginibre's inequality
applies in the form of `LGTLean/Net/GinibreOrder.lean`.

The first part of the file, up to the limits, is for every compact group.

For the gauge group `ℤ₂` see `LGT.GroupElement.sum_exp_pair_mul_le`.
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

omit hχ in
/-- The pairs of configurations in the closed path with a gauge transformation. -/
theorem closedHoms [Fintype V] (Λ : Lattice V E) :
    ∃ φ₁ φ₂ : (V → Circle) × ((E → Circle) × (E → Circle)) →* (E → Circle) × (E → Circle),
      Continuous φ₁ ∧ Continuous φ₂ ∧ (∀ q, φ₁ q = (q.2.2, q.2.1)) ∧
        ∀ q, φ₂ q = (q.2.1, GroupElement.gaugeAct (Λ := Λ) q.1 q.2.2) := by
  set π₂ := MonoidHom.snd (V → Circle) ((E → Circle) × (E → Circle)) with hπ₂
  have hπ : Continuous π₂ := continuous_snd
  set y := (MonoidHom.fst (E → Circle) (E → Circle)).comp π₂ with hy
  set x := (MonoidHom.snd (E → Circle) (E → Circle)).comp π₂ with hx
  have hyc : Continuous y := continuous_fst.comp hπ
  have hxc : Continuous x := continuous_snd.comp hπ
  set γ : (V → Circle) × ((E → Circle) × (E → Circle)) →* (E → Circle) :=
    { toFun := fun q ↦ GroupElement.gaugeAct (Λ := Λ) q.1 q.2.2
      map_one' := by
        funext e
        simp [GroupElement.gaugeAct]
      map_mul' := fun q q' ↦ by
        funext e
        simp only [GroupElement.gaugeAct, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, mul_inv]
        ac_rfl } with hγ
  have hγc : Continuous γ := by
    refine continuous_pi fun e ↦ ?_
    exact (((continuous_apply (Λ.src e)).comp continuous_fst).mul
      ((continuous_apply e).comp hxc)).mul ((continuous_apply (Λ.dst e)).comp continuous_fst).inv
  exact ⟨x.prod y, y.prod γ, hxc.prodMk hyc, hyc.prodMk hγc, fun _ ↦ rfl, fun _ ↦ rfl⟩

omit hχ in
/-- The weight of the closed paths with a gauge transformation. -/
def closedWeight (μ : Measure Circle) (Λ : Lattice V E) (χ : P → (E → Circle) →* Circle)
    (t s : E → ℝ) (J : P → ℝ) (j : ℕ) (q : (V → Circle) × ((E → Circle) × (E → Circle))) : ℝ :=
  stepKer t (q.2.2, q.2.1) * pathKer μ χ s J j (q.2.1, GroupElement.gaugeAct (Λ := Λ) q.1 q.2.2)

theorem isAngleWeight_closedWeight [Fintype V] (Λ : Lattice V E) {t : E → ℝ} (ht : ∀ e, 0 < t e)
    (hs : ∀ e, 0 < s e) (hJ : ∀ p, 0 ≤ J p) (j : ℕ) :
    IsAngleWeight (closedWeight μ Λ χ t s J j) := by
  obtain ⟨φ₁, φ₂, h1, h2, h3, h4⟩ := closedHoms Λ
  have h := ((isAngleWeight_stepKer ht).comp h1).mul
    ((isAngleWeight_pathKer (μ := μ) hχ hs hJ j).comp h2)
  simp only [h3, h4] at h
  exact h

theorem isLessOrdered_closedWeight [Fintype V] (Λ : Lattice V E) {t t' : E → ℝ}
    (ht : ∀ e, 0 < t e) (ht' : ∀ e, 0 < t' e) (htt : ∀ e, t' e ≤ t e) (hs : ∀ e, 0 < s e)
    (hs' : ∀ e, 0 < s' e) (h : ∀ e, s' e ≤ s e) (hJ : ∀ p, 0 ≤ J p) (hJJ : ∀ p, J p ≤ J' p)
    (j : ℕ) : IsLessOrdered (closedWeight μ Λ χ t s J j) (closedWeight μ Λ χ t' s' J' j) := by
  obtain ⟨φ₁, φ₂, h1, h2, h3, h4⟩ := closedHoms Λ
  have hJ' : ∀ p, 0 ≤ J' p := fun p ↦ (hJ p).trans (hJJ p)
  have h5 := ((isLessOrdered_stepKer ht ht' htt).comp h1).mul
    ((isLessOrdered_pathKer (μ := μ) hχ hs hs' h hJ hJJ j).comp h2)
    ((isAngleWeight_stepKer ht).comp h1) ((isAngleWeight_stepKer ht').comp h1)
    ((isAngleWeight_pathKer (μ := μ) hχ hs hJ j).comp h2)
    ((isAngleWeight_pathKer (μ := μ) hχ hs' hJ' j).comp h2)
  simp only [h3, h4] at h5
  exact h5

end Kernels

/-! ### The monotonicity for `U(1)` -/

section Circle

open LGT.CircleIrreps

variable {μ : Measure Circle} [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (zpowHom 1)} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (zpowHom 1))} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
  {hb : IsLinkBasis μ (continuous_chargeRep fun _ ↦ 1) (chargeRep_mem_unitaryGroup _) T b ev
    o c₀} {V E P : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {a a' : E → ℝ} {β β' : P → ℝ} {β₀ β₀' : ℝ}

theorem trace_zpowHom_one (u : Circle) : (zpowHom 1 u).trace = (u : ℂ) := by
  rw [Matrix.trace, Fintype.sum_unique, Matrix.diag_apply, zpowHom_apply, _root_.zpow_one]

include hb in
/-- The kernel of the product formula for `U(1)`. -/
theorem hasKernel_pathKer (hT : IsColourBasis T) {χ : P → (E → Circle) →* Circle}
    (hχ : ∀ p, Continuous (χ p)) (hχp : ∀ p u, χ p u = (plaq p).2.holonomy u)
    {J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
    (hJ : ∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ (continuous_chargeRep fun _ ↦ 1) ψ)
    (ha : ∀ e, 0 < a e) {h : ℝ} (hh : 0 < h) {B : ConfigL2 E κ →L[ℂ] ConfigL2 E κ}
    (hB : ∀ f, J (B f) =ᵐ[Measure.pi fun _ : E ↦ μ] fun u ↦
      ((Real.exp (-(h * ∑ p, plaquetteValue (zpowHom 1) (fun p ↦ (β p : ℂ)) plaq p u)) : ℝ) : ℂ) *
        J f u) (hβ : ∀ p, 0 ≤ -(h * β p)) (j : ℕ) :
    HasKernel J ((electricStep ev a h * B) ^ j * electricStep ev a h) fun x y ↦
      pathKer μ χ (fun e ↦ h * a e / 2) (fun p ↦ 2 * -(h * β p)) j (x, y) := by
  classical
  have hev := hb.ev_nonneg_of_isColourBasis hT
  have hA : HasKernel J (electricStep ev a h) fun x y ↦ stepKer (fun e ↦ h * a e / 2) (x, y) := by
    have h1 := hb.hasKernel_heat hT injective_zpowHom_one hJ (s := fun e ↦ h * a e)
      (A := electricStep ev a h) (fun e ↦ mul_pos hh (ha e)) fun f k ↦ by
        rw [electricStep_apply hev (fun e ↦ (ha e).le) hh.le, Finset.mul_sum]
        simp only [mul_assoc]
    have h2 : (fun x y : E → Circle ↦ ∏ e, heatDensity b hb.finite (h * a e) ((x e)⁻¹ * y e)) =
        fun x y ↦ stepKer (fun e ↦ h * a e / 2) (x, y) := by
      funext x y
      exact Finset.prod_congr rfl fun e _ ↦ heatDensity_circle hb hT (mul_pos hh (ha e)) _
    rwa [h2] at h1
  have hc : IsAngleWeight (cosFactor χ fun p ↦ 2 * -(h * β p)) :=
    isAngleWeight_cosFactor hχ fun p ↦ mul_nonneg zero_le_two (hβ p)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuous.continuousOn
  have hB' : ∀ f, J (B f) =ᵐ[Measure.pi fun _ : E ↦ μ] fun u ↦
      ((cosFactor χ (fun p ↦ 2 * -(h * β p)) u : ℝ) : ℂ) * J f u := fun f ↦ by
    filter_upwards [hB f] with u h1
    rw [h1, cosFactor, ← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 3
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [plaquetteValue_eq (chargeRep_mem_unitaryGroup _), trace_zpowHom_one, ← hχp,
      Complex.re_ofReal_mul]
    ring
  induction j with
  | zero =>
    rw [pow_zero, one_mul]
    exact hA
  | succ j ih =>
    have h1 := ih.mul hA hc.continuous.measurable (fun u ↦ hC u (Set.mem_univ u)) hB'
    have h2 : (electricStep ev a h * B) ^ j * electricStep ev a h * B * electricStep ev a h =
        (electricStep ev a h * B) ^ (j + 1) * electricStep ev a h := by
      rw [pow_succ, mul_assoc ((electricStep ev a h * B) ^ j)]
    rw [h2] at h1
    exact h1

include hb in
/-- The mean of a regularized trace over the gauge transformations is an integral over closed
paths. -/
theorem re_integral_regTrace (hT : IsColourBasis T) {χ : P → (E → Circle) →* Circle}
    (hχ : ∀ p, Continuous (χ p)) {J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
    (hJ : ∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ (continuous_chargeRep fun _ ↦ 1) ψ)
    (ha : ∀ e, 0 < a e) {s : ℝ} (hs : 0 < s) {R : ConfigL2 E κ →L[ℂ] ConfigL2 E κ} {t : E → ℝ}
    (ht : ∀ e, 0 < t e) {q : P → ℝ} (hq : ∀ p, 0 ≤ q p) {j : ℕ}
    (hR : HasKernel J R fun x y ↦ pathKer μ χ t q j (x, y)) {F : (V → Circle) → ℂ}
    (hF : Continuous F) :
    (∫ g, F g * regTrace b Λ ev a R s g ∂Measure.pi fun _ : V ↦ μ).re =
      ∫ r, (F r.1).re * closedWeight μ Λ χ (fun e ↦ s * a e / 2) t q j r
        ∂(Measure.pi fun _ : V ↦ μ).prod
          ((Measure.pi fun _ : E ↦ μ).prod (Measure.pi fun _ : E ↦ μ)) := by
  have hs' : ∀ e, 0 < s * a e / 2 := fun e ↦ half_pos (mul_pos hs (ha e))
  have hW := isAngleWeight_closedWeight (μ := μ) hχ Λ hs' ht hq j
  set W := closedWeight μ Λ χ (fun e ↦ s * a e / 2) t q j with hWd
  set π₂ := (Measure.pi fun _ : E ↦ μ).prod (Measure.pi fun _ : E ↦ μ) with hπ₂
  have hWg : ∀ g, Continuous fun r : (E → Circle) × (E → Circle) ↦ W (g, r) := fun g ↦
    hW.continuous.comp (continuous_const.prodMk continuous_id)
  have h1 : ∀ g, regTrace b Λ ev a R s g = ((∫ r, W (g, r) ∂π₂ : ℝ) : ℂ) := fun g ↦ by
    rw [regTrace, hb.tsum_regularized_eq hT injective_zpowHom_one hJ ha hs hR g,
      integral_prod _ ((hWg g).integrable_of_hasCompactSupport (.of_compactSpace _)),
      ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [hWd, closedWeight]
    congr 2
    exact Finset.prod_congr rfl fun e _ ↦ heatDensity_circle hb hT (mul_pos hs (ha e)) _
  have hρ : Continuous fun g ↦ ∫ r, W (g, r) ∂π₂ := by
    have h2 := continuous_parametric_integral_of_continuous (μ := π₂) (s := Set.univ)
      (f := fun g r ↦ W (g, r)) hW.continuous isCompact_univ
    simpa only [Measure.restrict_univ] using h2
  simp only [h1]
  have h2 : Integrable (fun g ↦ F g * ((∫ r, W (g, r) ∂π₂ : ℝ) : ℂ)) (Measure.pi fun _ : V ↦ μ) :=
    (hF.mul (Complex.continuous_ofReal.comp hρ)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h3 : Integrable (fun r : (V → Circle) × ((E → Circle) × (E → Circle)) ↦
      (F r.1).re * W r) ((Measure.pi fun _ : V ↦ μ).prod π₂) :=
    ((Complex.continuous_re.comp (hF.comp continuous_fst)).mul
      hW.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_re h2).symm.trans ?_
  rw [integral_prod _ h3]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  change (F g * ((∫ r, W (g, r) ∂π₂ : ℝ) : ℂ)).re = ∫ r, (F g).re * W (g, r) ∂π₂
  rw [Complex.re_mul_ofReal, integral_const_mul]

variable {η η' : Type*} {ψ : η → ConfigL2 E κ} {lam p : η → ℝ} {z : ℝ} {ψ' : η' → ConfigL2 E κ}
  {lam' p' : η' → ℝ} {z' : ℝ}

/-- **The free energy of two static charges of `U(1)` is monotone in the couplings**, on every
finite lattice and for every set of plaquettes, without a cutoff. For
`H = Σ_e a_e E_e² + Σ_p β_p (U_p + h.c.)`, `a_e > 0`, `β_p ≤ 0`, the ratio `Z_{xy}/Z` at the inverse
temperature `β₀` decreases with every `β₀ a_e` and increases with every `β₀ |β_p|`. -/
theorem IsPureThermal.circle_static_mul_le (hT : IsColourBasis T)
    (h : IsPureThermal hb Λ plaq a (fun p ↦ (β p : ℂ)) β₀ ψ lam p z)
    (h' : IsPureThermal hb Λ plaq a' (fun p ↦ (β' p : ℂ)) β₀' ψ' lam' p' z')
    (ha : ∀ e, 0 < a e) (ha' : ∀ e, 0 < a' e) (hβ₀ : 0 < β₀) (hβ₀' : 0 < β₀')
    (haa : ∀ e, β₀' * a' e ≤ β₀ * a e) (hβ : ∀ p, β p ≤ 0) (hββ : ∀ p, β₀' * β' p ≤ β₀ * β p)
    (x y : V) :
    (staticPartition μ b Λ β₀ ψ lam x y).re *
        (∫ g, loopPartition b Λ β₀' ψ' lam' g ∂Measure.pi fun _ : V ↦ μ).re ≤
      (staticPartition μ b Λ β₀' ψ' lam' x y).re *
        (∫ g, loopPartition b Λ β₀ ψ lam g ∂Measure.pi fun _ : V ↦ μ).re := by
  choose χ hχ hχp using fun p ↦ exists_holonomyHom (plaq p).2
  obtain ⟨J, B, hJ, hB, hlim⟩ := h.exists_regularized hT injective_zpowHom_one ha hβ₀
  obtain ⟨J', B', hJ', hB', hlim'⟩ := h'.exists_regularized hT injective_zpowHom_one ha' hβ₀'
  set s : ℕ → ℝ := fun i ↦ β₀ * (1 / ((i : ℝ) + 1)) with hs
  set s' : ℕ → ℝ := fun i ↦ β₀' * (1 / ((i : ℝ) + 1)) with hs'
  have hs0 : ∀ i, 0 < s i := fun i ↦ by positivity
  have hs0' : ∀ i, 0 < s' i := fun i ↦ by positivity
  have hsl : Tendsto s atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul β₀
    rwa [mul_zero] at h1
  have hsl' : Tendsto s' atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul β₀'
    rwa [mul_zero] at h1
  set F : (V → Circle) → ℂ := fun g ↦ (g x : ℂ) * star (g y : ℂ) with hF
  have hFc : Continuous F := (continuous_subtypeVal.comp (continuous_apply x)).mul
    (continuous_subtypeVal.comp (continuous_apply y)).star
  have h1c : Continuous fun _ : V → Circle ↦ (1 : ℂ) := continuous_const
  obtain ⟨l, hl, hll⟩ := hlim s hs0 hsl F hFc
  obtain ⟨m, hm, hmm⟩ := hlim s hs0 hsl _ h1c
  obtain ⟨l', hl', hll'⟩ := hlim' s' hs0' hsl' F hFc
  obtain ⟨m', hm', hmm'⟩ := hlim' s' hs0' hsl' _ h1c
  have hstat : staticPartition μ b Λ β₀ ψ lam x y =
      ∫ g, F g * loopPartition b Λ β₀ ψ lam g ∂Measure.pi fun _ : V ↦ μ := by
    rw [staticPartition]
    simp only [trace_zpowHom_one, hF]
  have hstat' : staticPartition μ b Λ β₀' ψ' lam' x y =
      ∫ g, F g * loopPartition b Λ β₀' ψ' lam' g ∂Measure.pi fun _ : V ↦ μ := by
    rw [staticPartition]
    simp only [trace_zpowHom_one, hF]
  simp only [one_mul] at hmm hmm'
  rw [hstat, hstat']
  have hre : ∀ {u : ℕ → ℂ} {c : ℂ}, Tendsto u atTop (𝓝 c) →
      Tendsto (fun n ↦ (u n).re) atTop (𝓝 c.re) := fun hu ↦
    (Complex.continuous_re.tendsto _).comp hu
  refine le_of_tendsto_of_tendsto' ((hre hll).mul (hre hmm')) ((hre hll').mul (hre hmm)) fun i ↦ ?_
  refine le_of_tendsto_of_tendsto' ((hre (hl i)).mul (hre (hm' i)))
    ((hre (hl' i)).mul (hre (hm i))) fun j ↦ ?_
  -- finitely many steps
  have hj : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  set r : ℝ := β₀ / (j + 1 : ℕ) with hr
  set r' : ℝ := β₀' / (j + 1 : ℕ) with hr'
  have hr0 : 0 < r := div_pos hβ₀ hj
  have hr0' : 0 < r' := div_pos hβ₀' hj
  have hJ0 : ∀ p, 0 ≤ -(r * β p) := fun p ↦ by nlinarith [hβ p]
  have hJJ : ∀ p, -(r * β p) ≤ -(r' * β' p) := fun p ↦ by
    rw [neg_le_neg_iff, hr, hr', div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hββ p) hj.le
  have hK := hasKernel_pathKer (hb := hb) hT hχ hχp hJ ha hr0 (hB r) hJ0 j
  have hK' := hasKernel_pathKer (hb := hb) hT hχ hχp hJ' ha' hr0' (hB' r')
    (fun p ↦ (hJ0 p).trans (hJJ p)) j
  have hq0 : ∀ p, 0 ≤ 2 * -(r * β p) := fun p ↦ mul_nonneg zero_le_two (hJ0 p)
  have hq0' : ∀ p, 0 ≤ 2 * -(r' * β' p) := fun p ↦
    mul_nonneg zero_le_two ((hJ0 p).trans (hJJ p))
  have ht0 : ∀ e, 0 < r * a e / 2 := fun e ↦ half_pos (mul_pos hr0 (ha e))
  have ht0' : ∀ e, 0 < r' * a' e / 2 := fun e ↦ half_pos (mul_pos hr0' (ha' e))
  rw [re_integral_regTrace (hb := hb) hT hχ hJ ha (hs0 i) ht0 hq0 hK hFc,
    re_integral_regTrace (hb := hb) hT hχ hJ ha (hs0 i) ht0 hq0 hK h1c,
    re_integral_regTrace (hb := hb) hT hχ hJ' ha' (hs0' i) ht0' hq0' hK' hFc,
    re_integral_regTrace (hb := hb) hT hχ hJ' ha' (hs0' i) ht0' hq0' hK' h1c]
  have hord := isLessOrdered_closedWeight (μ := μ) hχ Λ
    (t := fun e ↦ s i * a e / 2) (t' := fun e ↦ s' i * a' e / 2)
    (fun e ↦ half_pos (mul_pos (hs0 i) (ha e))) (fun e ↦ half_pos (mul_pos (hs0' i) (ha' e)))
    (fun e ↦ by
      have h1 := mul_le_mul_of_nonneg_right (haa e) (by positivity : (0 : ℝ) ≤ 1 / ((i : ℝ) + 1))
      simp only [hs, hs']
      linarith) ht0 ht0' (fun e ↦ by
      have h1 := div_le_div_of_nonneg_right (haa e) hj.le
      rw [mul_div_right_comm, mul_div_right_comm] at h1
      linarith) hq0 (fun p ↦ mul_le_mul_of_nonneg_left (hJJ p) zero_le_two) j
  have hsq : ∀ z : (V → Circle) × ((E → Circle) × (E → Circle)), ∃ y, y * y = z := by
    rintro ⟨g, u, v⟩
    obtain ⟨g', hg⟩ := exists_sq_pi g
    obtain ⟨u', hu⟩ := exists_sq_pi u
    obtain ⟨v', hv⟩ := exists_sq_pi v
    exact ⟨(g', u', v'), Prod.ext hg (Prod.ext hu hv)⟩
  set f : (V → Circle) × ((E → Circle) × (E → Circle)) → ℝ := fun q ↦ (F q.1).re with hf
  have hfg : IsGinibreFun f := by
    have h1 := isGinibreFun_re.comp ((Pi.evalMonoidHom (fun _ : V ↦ Circle) x *
      (Pi.evalMonoidHom (fun _ : V ↦ Circle) y)⁻¹).comp
        (MonoidHom.fst (V → Circle) ((E → Circle) × (E → Circle))))
    have h2 : f = fun q ↦ (((Pi.evalMonoidHom (fun _ : V ↦ Circle) x *
      (Pi.evalMonoidHom (fun _ : V ↦ Circle) y)⁻¹).comp
        (MonoidHom.fst (V → Circle) ((E → Circle) × (E → Circle))) q : Circle) : ℂ).re := by
      funext q
      change ((q.1 x : ℂ) * star (q.1 y : ℂ)).re = ((q.1 x * (q.1 y)⁻¹ : Circle) : ℂ).re
      rw [Circle.coe_mul, Circle.coe_inv_eq_conj]
      rfl
    rw [h2]
    exact h1
  have hfc : Continuous f := Complex.continuous_re.comp (hFc.comp continuous_fst)
  have i1 : (Measure.pi fun _ : E ↦ μ).IsHaarMeasure := inferInstance
  have i2 : (Measure.pi fun _ : V ↦ μ).IsHaarMeasure := inferInstance
  have i3 : ((Measure.pi fun _ : E ↦ μ).prod (Measure.pi fun _ : E ↦ μ)).IsHaarMeasure :=
    Measure.prod.instIsHaarMeasure _ _
  have i4 : ((Measure.pi fun _ : V ↦ μ).prod
      ((Measure.pi fun _ : E ↦ μ).prod (Measure.pi fun _ : E ↦ μ))).IsHaarMeasure :=
    Measure.prod.instIsHaarMeasure _ _
  have key := hord _ ((Measure.pi fun _ : V ↦ μ).prod
    ((Measure.pi fun _ : E ↦ μ).prod (Measure.pi fun _ : E ↦ μ))) hsq (MonoidHom.id _)
    continuous_id (fun _ ↦ 1) f .one hfc hfg
  simpa only [one_mul, MonoidHom.id_apply, Complex.one_re] using key

end Circle

end YangMills

end LGT

end
