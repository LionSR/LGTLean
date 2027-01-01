/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MagneticConfinement
import LGTLean.Models.YangMills.ChargeSector
import LGTLean.Realization.HaarHolonomy
import LGTLean.Reduction.DominatedSlices
import LGTLean.Reduction.PathKernels
import LGTLean.Reduction.PathPolymers
import LGTLean.Reduction.StrongProductFormula

/-!
# The kernels of the Kogut–Susskind Hamiltonian, and two static charges after a short time

The pure gauge theory of a compact group `G` of unitary `N × N` matrices on a finite lattice,
`H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + h.c.)`, `a_e > 0`, couplings of any phases, without a cutoff
of the links. The states are the functions in `L²(G^E)`.

* **The heat kernel.** `e^{-Σ_e s_e E_e²}` has the kernel `Π_e p_{s_e}(U_e⁻¹ U'_e)`, with the heat
  density `p_s` of a link (`LGT.YangMills.IsLinkBasis.hasKernel_heat`). With the gap `c₀` of the
  electric energy of a link, `|p_s - 1| ≤ M e^{-s c₀}` for `s ≥ 1`
  (`LGT.YangMills.IsLinkBasis.exists_abs_heatDensity_sub_one_le`).
* **Two charges.** Let `G` contain a central element `z₀`, let `φ` and `ψ` be continuous functions
  on `G`, `|φ|, |ψ| ≤ 1`, with `φ(z₀ g) = ω φ(g)`, `ψ(z₀ g) = ω' ψ(g)`, `ω, ω' ≠ 1`, for example
  matrix elements of `D` and of its conjugate, and let `Γ(g)` be the gauge transformations. If
  `|p_{t a_e} - 1|` and `e^{2 t |β_p| N} - 1` are small, then `|f| ≤ f'` implies

  `|e^{-t H} ∫ φ(g_x) ψ(g_y) Γ(g) f dg| ≤ C e^{-|x-y|} e^{-t H} ∫ Γ(g) f' dg`

  (`LGT.YangMills.IsLinkBasis.opDominated_average`), with an absolute constant `C`.

*Proof.* `e^{-t H}` is the strong limit of the products of `e^{-h H_E}` and `e^{-h V}`
(`LGTLean/Reduction/StrongProductFormula.lean`). The kernels of these products between two
configurations `U` and `g · U'` are integrals over paths of the links with positive weights
(`LGTLean/Reduction/PathKernels.lean`). For fixed `U` and `U'` they are the weights of a classical
model with the spins `g_v`. The mass of the paths of a link is `p_{t a_e}`, close to one, and the
magnetic term gives a factor close to one for every plaquette, for any number of steps. A centre
transformation changes neither, so the expansion of `LGTLean/Reduction/PathPolymers.lean` gives the
decay in `|x-y|`, uniformly in `U`, `U'` and the number of steps.
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions Filter Topology
open scoped InnerProductSpace lp TensorProduct ComplexOrder

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

namespace YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)}
  {ev : κ → ℝ} {o : κ} {c₀ : ℝ}

/-- The basis states have a dense span. -/
theorem ketL2_mem_closure {A : Type*} (f : ℓ²(A, ℂ)) :
    f ∈ closure (Submodule.span ℂ (Set.range fun k ↦ (ketL2 k : ℓ²(A, ℂ))) : Set ℓ²(A, ℂ)) :=
  mem_closure_of_tendsto (hasSum_smul_ketL2 f) (.of_forall fun _ ↦ Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

/-! ### The heat kernel of a link -/

section Heat

variable (hb : IsLinkBasis μ hD hU T b ev o c₀) (hT : IsColourBasis T)
  (hinj : Function.Injective D)

include hT hinj

/-- The heat density is not negative, for any colour basis. -/
theorem IsLinkBasis.heatDensity_nonneg' {s : ℝ} (hs : 0 < s) (u : G) :
    0 ≤ heatDensity b hb.finite s u := by
  classical
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  exact heatDensity_nonneg hb.haarInner_eq
    (fun k ↦ by rw [casimir_eq_casimir hT hT']; exact hb.casimir_eq k) hT' hb.finite
    (hb.ev_nonneg_of_isColourBasis hT) (fun s hs ↦ summable_exp_ev hb hT hs) hTh hinj hs u

theorem IsLinkBasis.integral_heatDensity_mul_translate {s : ℝ} (hs : 0 < s) (f : Space D) (u : G) :
    ∫ v, (heatDensity b hb.finite s (u⁻¹ * v) : ℂ) * f.val v ∂μ =
      (diagonalEnd b (fun k ↦ (Real.exp (-(s * ev k)) : ℂ)) f).val u := by
  classical
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hcas : ∀ k, casimir T' (b k) = (ev k : ℂ) • b k := fun k ↦ by
    rw [casimir_eq_casimir hT hT']; exact hb.casimir_eq k
  have hs1 : ∀ s, 0 < s → Summable fun k ↦ Real.exp (-(s * ev k)) :=
    fun s hs ↦ summable_exp_ev hb hT hs
  rw [← integral_limitKernel_mul hb.haarInner_eq hcas hT' hb.finite (exp_weight_nonneg s)
    (hs1 s hs) f u]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  beta_reduce
  rw [kernel_eq hb.haarInner_eq hcas hT' hb.finite (hb.ev_nonneg_of_isColourBasis hT) hs1 hTh hinj
    hs, ← heatDensity_inv hb.haarInner_eq hcas hT' hb.finite hs1 hs (u⁻¹ * v), _root_.mul_inv_rev,
    inv_inv]

/-- The semigroup property, for the kernel of two points. -/
theorem IsLinkBasis.heatDensity_add_translate {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : G) :
    heatDensity b hb.finite (s + t) (x⁻¹ * y) =
      ∫ z, heatDensity b hb.finite s (x⁻¹ * z) * heatDensity b hb.finite t (z⁻¹ * y) ∂μ := by
  classical
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  rw [heatDensity_add hb.haarInner_eq
    (fun k ↦ by rw [casimir_eq_casimir hT hT']; exact hb.casimir_eq k) hT' hb.finite
    (hb.ev_nonneg_of_isColourBasis hT) (fun s hs ↦ summable_exp_ev hb hT hs) hTh hinj hs ht,
    ← integral_mul_left_eq_self _ x⁻¹]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  beta_reduce
  congr 2
  group

/-- **The heat density is close to one for long times**: `|p_s - 1| ≤ M e^{-s c₀}`, `s ≥ 1`. -/
theorem IsLinkBasis.exists_abs_heatDensity_sub_one_le :
    ∃ M : ℝ, 0 < M ∧ ∀ s, 1 ≤ s → ∀ u,
      |heatDensity b hb.finite s u - 1| ≤ M * Real.exp (-(s * c₀)) := by
  classical
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hcas : ∀ k, casimir T' (b k) = (ev k : ℂ) • b k := fun k ↦ by
    rw [casimir_eq_casimir hT hT']; exact hb.casimir_eq k
  have hs1 : ∀ s, 0 < s → Summable fun k ↦ Real.exp (-(s * ev k)) :=
    fun s hs ↦ summable_exp_ev hb hT hs
  obtain ⟨M, hM, h⟩ := exists_sum_excited_le hb hT
  refine ⟨M, hM, fun s hs u ↦ ?_⟩
  have hs0 : 0 < s := one_pos.trans_le hs
  have hs2 : 0 < s / 2 := by positivity
  set p := heatDensity b hb.finite (s / 2) with hp
  have hpc : Continuous p := continuous_heatDensity hb.haarInner_eq hcas hT' hb.finite hs1 hs2
  have hint : ∀ {f : G → ℝ}, Continuous f → Integrable f μ := fun hf ↦
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp1 : ∫ y, p y ∂μ = 1 := integral_heatDensity hb.haarInner_eq hcas hT' hb.finite
    (hb.ev_nonneg_of_isColourBasis hT) hs1 hTh hinj hs2
  have hinv : ∀ y, p y⁻¹ = p y := heatDensity_inv hb.haarInner_eq hcas hT' hb.finite hs1 hs2
  have hflip : ∀ v y, p (y⁻¹ * v) = p (v⁻¹ * y) := fun v y ↦ by
    rw [← hinv, _root_.mul_inv_rev, inv_inv]
  have htr : ∀ v, ∫ y, p (y⁻¹ * v) ∂μ = 1 := fun v ↦ by
    simp only [hflip v]
    rw [integral_mul_left_eq_self p v⁻¹, hp1]
  -- the square of the density without its mean
  have key : ∀ v, heatDensity b hb.finite s v - 1 = ∫ y, (p y - 1) * (p (y⁻¹ * v) - 1) ∂μ :=
    fun v ↦ by
      have h1 := heatDensity_add hb.haarInner_eq hcas hT' hb.finite
        (hb.ev_nonneg_of_isColourBasis hT) hs1 hTh hinj hs2 hs2 v
      rw [add_halves] at h1
      have c1 : Continuous fun y ↦ p (y⁻¹ * v) := hpc.comp (continuous_inv.mul continuous_const)
      have h2 : ∀ y, (p y - 1) * (p (y⁻¹ * v) - 1) =
          (p y * p (y⁻¹ * v) - p y) - (p (y⁻¹ * v) - 1) := fun y ↦ by ring
      simp only [h2]
      have c2 : Continuous fun y ↦ p y * p (y⁻¹ * v) := hpc.mul c1
      have i1 : Integrable (fun y ↦ p y * p (y⁻¹ * v) - p y) μ := hint (c2.sub hpc)
      have i2 : Integrable (fun y ↦ p (y⁻¹ * v) - 1) μ := hint (c1.sub continuous_const)
      rw [integral_sub i1 i2, integral_sub (hint c2) (hint hpc),
        integral_sub (hint c1) (integrable_const _), hp1, htr, ← h1]
      simp
  have hsq : ∀ v, ∫ y, (p (y⁻¹ * v) - 1) ^ 2 ∂μ = heatDensity b hb.finite s 1 - 1 := fun v ↦ by
    simp only [hflip v]
    rw [key, integral_mul_left_eq_self (fun y ↦ (p y - 1) ^ 2) v⁻¹]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    beta_reduce
    rw [mul_one, hinv, sq]
  have hle : |heatDensity b hb.finite s u - 1| ≤ heatDensity b hb.finite s 1 - 1 := by
    have c1 : ∀ v, Continuous fun y ↦ p (y⁻¹ * v) := fun v ↦
      hpc.comp (continuous_inv.mul continuous_const)
    have h1 : ∀ y, ‖(p y - 1) * (p (y⁻¹ * u) - 1)‖ ≤
        ((p (y⁻¹ * 1) - 1) ^ 2 + (p (y⁻¹ * u) - 1) ^ 2) / 2 := fun y ↦ by
      rw [mul_one, hinv, Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|p y - 1| - |p (y⁻¹ * u) - 1|), sq_abs (p y - 1),
        sq_abs (p (y⁻¹ * u) - 1)]
    have i1 : ∀ v, Integrable (fun y ↦ (p (y⁻¹ * v) - 1) ^ 2) μ := fun v ↦
      hint (((c1 v).sub continuous_const).pow 2)
    rw [key u, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (((i1 1).add (i1 u)).div_const 2)
      (.of_forall h1)).trans_eq ?_
    rw [integral_div]
    change (∫ y, ((p (y⁻¹ * 1) - 1) ^ 2 + (p (y⁻¹ * u) - 1) ^ 2) ∂μ) / 2 = _
    rw [integral_add (i1 1) (i1 u), hsq, hsq]
    ring
  refine hle.trans ?_
  rw [heatDensity_one hb.haarInner_eq hcas hT' hb.finite hs1 hs0, sub_le_iff_le_add]
  refine (hs1 s hs0).tsum_le_of_sum_le fun F ↦ ?_
  have h2 := h s hs (F.erase o) (Finset.notMem_erase o F)
  have h3 : ∑ k ∈ F, Real.exp (-(s * ev k)) ≤
      Real.exp (-(s * ev o)) + ∑ k ∈ F.erase o, Real.exp (-(s * ev k)) := by
    by_cases ho : o ∈ F
    · exact (Finset.add_sum_erase F _ ho).ge
    · rw [Finset.erase_eq_of_notMem ho]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  rw [hb.ev_vacuum, mul_zero, neg_zero, Real.exp_zero] at h3
  linarith

/-- **The kernel of `e^{-Σ_e s_e E_e²}`** is the product of the heat kernels of the links. -/
theorem IsLinkBasis.hasKernel_heat {J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
    (hJ : ∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ hD ψ) {s : E → ℝ} (hs : ∀ e, 0 < s e)
    {A : ConfigL2 E κ →L[ℂ] ConfigL2 E κ}
    (hA : ∀ f k, A f k = Real.exp (-∑ e, s e * ev (k e)) * f k) :
    HasKernel J A fun x y ↦ ∏ e, heatDensity b hb.finite (s e) ((x e)⁻¹ * y e) := by
  classical
  have := secondCountableTopology hD hinj
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hcas : ∀ k, casimir T' (b k) = (ev k : ℂ) • b k := fun k ↦ by
    rw [casimir_eq_casimir hT hT']; exact hb.casimir_eq k
  have hs1 : ∀ s, 0 < s → Summable fun k ↦ Real.exp (-(s * ev k)) :=
    fun s hs ↦ summable_exp_ev hb hT hs
  have hpc : ∀ e, Continuous (heatDensity b hb.finite (s e)) := fun e ↦
    continuous_heatDensity hb.haarInner_eq hcas hT' hb.finite hs1 (hs e)
  have hp0 := fun e ↦ hb.heatDensity_nonneg' hT hinj (hs e)
  refine .of_span (e := fun k ↦ (ketL2 k : ConfigL2 E κ))
    (Finset.measurable_prod _ fun e _ ↦ (hpc e).measurable.comp
      (((measurable_pi_apply e).comp measurable_fst).inv.mul
        ((measurable_pi_apply e).comp measurable_snd)))
    ⟨∏ e, heatDensity b hb.finite (s e) 1, fun x y ↦ ?_⟩ ketL2_mem_closure fun k ↦ ?_
  · rw [abs_of_nonneg (Finset.prod_nonneg fun e _ ↦ hp0 e _)]
    exact Finset.prod_le_prod₀ (fun e _ ↦ hp0 e _) fun e _ ↦
      heatDensity_le_one hb.haarInner_eq hcas hT' hb.finite hs1 (hs e) _
  · have hwave : J (ketL2 k) =ᵐ[Measure.pi fun _ : E ↦ μ] fun u ↦ ∏ e, (b (k e)).val (u e) := by
      rw [← toL2_basis_eq_ketL2 (b := configBasis b V E), hJ]
      filter_upwards [coeFn_waveLp (μ := μ) hD (configBasis b V E k)] with u h1
      rw [h1, wave_configBasis]
    have hAk : A (ketL2 k) = (Real.exp (-∑ e, s e * ev (k e)) : ℂ) • ketL2 k := by
      refine lp.ext (funext fun l ↦ ?_)
      rw [hA]
      change _ = (Real.exp (-∑ e, s e * ev (k e)) : ℂ) * ketL2 k l
      by_cases h : l = k
      · rw [h]
      · rw [ketL2_apply, ite_eq_right h, mul_zero, mul_zero]
    rw [hAk, map_smul]
    filter_upwards [hwave, Lp.coeFn_smul (Real.exp (-∑ e, s e * ev (k e)) : ℂ) (J (ketL2 k))]
      with x h1 h2
    rw [h2, Pi.smul_apply, h1, smul_eq_mul]
    have h3 : ∫ y, ((∏ e, heatDensity b hb.finite (s e) ((x e)⁻¹ * y e) : ℝ) : ℂ) * J (ketL2 k) y
        ∂Measure.pi (fun _ : E ↦ μ) = ∫ y, ∏ e, ((heatDensity b hb.finite (s e)
          ((x e)⁻¹ * y e) : ℂ) * (b (k e)).val (y e)) ∂Measure.pi (fun _ : E ↦ μ) := by
      refine integral_congr_ae ?_
      filter_upwards [hwave] with y h4
      rw [h4, Finset.prod_mul_distrib]
      push_cast
      rfl
    rw [h3, integral_fintype_prod_eq_prod (𝕜 := ℂ) (f := fun e v ↦
      (heatDensity b hb.finite (s e) ((x e)⁻¹ * v) : ℂ) * (b (k e)).val v)]
    have h4 : ∀ e, ∫ v, (heatDensity b hb.finite (s e) ((x e)⁻¹ * v) : ℂ) * (b (k e)).val v ∂μ =
        (Real.exp (-(s e * ev (k e))) : ℂ) * (b (k e)).val (x e) := fun e ↦ by
      rw [hb.integral_heatDensity_mul_translate hT hinj (hs e), diagonalEnd_basis]
      rfl
    simp only [h4]
    rw [Finset.prod_mul_distrib, ← Finset.sum_neg_distrib, Real.exp_sum]
    push_cast
    rfl

end Heat

/-! ### The gauge group and its averages -/

section Average

variable (hb : IsLinkBasis μ hD hU T b ev o c₀) (Λ : Lattice V E)

/-- **The gauge group** on the square-summable functions, as a representation. -/
def gaugeRep : (V → G) →* (ConfigL2 E κ →L[ℂ] ConfigL2 E κ) where
  toFun := linksGaugeL2 b Λ
  map_one' := by
    refine ContinuousLinearMap.ext fun f ↦ sub_eq_zero.1 (norm_eq_zero.1 ?_)
    change ‖linksGaugeL2 b Λ 1 f - f‖ = 0
    rw [← norm_linksGaugeL2 (Λ := Λ) hb 1, map_sub, ← linksGaugeL2_mul hb, one_mul, sub_self,
      norm_zero]
  map_mul' g g' := ContinuousLinearMap.ext fun f ↦ linksGaugeL2_mul hb g g' f

theorem gaugeRep_apply (g : V → G) (f : ConfigL2 E κ) :
    gaugeRep hb Λ g f = linksGaugeL2 b Λ g f := rfl

theorem isUnitaryRep_gaugeRep [SecondCountableTopology G] :
    CompactGroup.IsUnitaryRep (gaugeRep hb Λ) where
  norm_apply_le g f := (norm_linksGaugeL2 hb g f).le
  continuous_apply f := by
    refine continuous_iff_continuousAt.2 fun g₀ ↦ ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h1 : ∀ g, ‖gaugeRep hb Λ g f - gaugeRep hb Λ g₀ f‖ ^ 2 =
        2 * ‖f‖ ^ 2 - 2 * (⟪gaugeRep hb Λ g₀ f, linksGaugeL2 b Λ g f⟫_ℂ).re := fun g ↦ by
      rw [norm_sub_sq (𝕜 := ℂ), gaugeRep_apply, gaugeRep_apply, norm_linksGaugeL2 hb,
        norm_linksGaugeL2 hb, inner_re_symm]
      change _ - 2 * (⟪_, _⟫_ℂ).re + _ = _
      ring
    have h2 : Tendsto (fun g ↦ ‖gaugeRep hb Λ g f - gaugeRep hb Λ g₀ f‖ ^ 2) (𝓝 g₀) (𝓝 0) := by
      simp only [h1]
      have h3 := ((Complex.continuous_re.comp (continuous_inner_linksGaugeL2 (Λ := Λ) hb
        (gaugeRep hb Λ g₀ f) f)).tendsto g₀).const_mul 2 |>.const_sub (2 * ‖f‖ ^ 2)
      refine h3.trans_eq ?_
      congr 1
      change 2 * ‖f‖ ^ 2 - 2 * (⟪gaugeRep hb Λ g₀ f, gaugeRep hb Λ g₀ f⟫_ℂ).re = 0
      have h4 : (⟪gaugeRep hb Λ g₀ f, gaugeRep hb Λ g₀ f⟫_ℂ).re = ‖gaugeRep hb Λ g₀ f‖ ^ 2 :=
        inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [h4, gaugeRep_apply, norm_linksGaugeL2 hb]
      ring
    simpa using h2.sqrt

end Average

/-! ### The magnetic term, plaquette by plaquette -/

section Plaquettes

variable {Λ : Lattice V E} {P : Type*} [Fintype P] (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x)

variable (D) in
/-- The magnetic energy `β_p tr U_p + h.c.` of a plaquette. -/
def plaquetteValue (p : P) (u : E → G) : ℝ :=
  (β p * (D ((plaq p).2.holonomy u)).trace +
    star (β p) * (D ((plaq p).2.reverse.holonomy u)).trace).re

include hU in
omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
theorem magneticValue_eq_sum (u : E → G) :
    magneticValue D β plaq u = ((∑ p, plaquetteValue D β plaq p u : ℝ) : ℂ) := by
  have h1 : (magneticValue D β plaq u).im = 0 := by
    have h2 := (Complex.nonneg_iff.1 (magneticValue_mem (hU := hU) β plaq u).1).2
    simpa using h2.symm
  refine Complex.ext ?_ (h1.trans (Complex.ofReal_im _).symm)
  rw [Complex.ofReal_re, magneticValue, Complex.re_sum]
  rfl

include hU in
omit [Fintype P] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [TopologicalSpace G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
theorem abs_plaquetteValue_le (p : P) (u : E → G) :
    |plaquetteValue D β plaq p u| ≤ 2 * ‖β p‖ * Fintype.card n := by
  have h1 := norm_magneticValue_le (P := Unit) (fun _ ↦ β p) (fun _ ↦ plaq p) hU u
  rw [Fintype.sum_unique, magneticValue, Fintype.sum_unique] at h1
  exact (Complex.abs_re_le_norm _).trans h1

include hD in
omit [Fintype P] [Fintype V] [DecidableEq V] [DecidableEq E] [CompactSpace G] in
theorem measurable_plaquetteValue (p : P) : Measurable (plaquetteValue D β plaq p) := by
  have h1 : ∀ {v : V} (l : Λ.Path v v), Measurable fun u : E → G ↦ (D (l.holonomy u)).trace :=
    fun l ↦ Finset.measurable_fun_sum _ fun i _ ↦ CompactGroup.measurable_holonomy_apply hD l i i
  exact Complex.measurable_re.comp (((h1 _).const_mul _).add ((h1 _).const_mul _))

omit [Fintype P] [Fintype V] [DecidableEq V] [Fintype E] [TopologicalSpace G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
theorem plaquetteValue_congr (p : P) {u u' : E → G} (h : ∀ e ∈ (plaq p).2.links, u e = u' e) :
    plaquetteValue D β plaq p u = plaquetteValue D β plaq p u' := by
  have h1 : (plaq p).2.holonomy u = (plaq p).2.holonomy u' :=
    Lattice.Path.holonomy_congr _ fun e he ↦ h e (by
      rw [Lattice.Path.links_eq_toFinset_linkList]
      exact List.mem_toFinset.2 he)
  rw [plaquetteValue, plaquetteValue, Lattice.Path.holonomy_reverse, Lattice.Path.holonomy_reverse,
    h1]

omit [Fintype P] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [TopologicalSpace G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
theorem plaquetteValue_gaugeAct (p : P) (g : V → G) (u : E → G) :
    plaquetteValue D β plaq p (GroupElement.gaugeAct (Λ := Λ) g u) =
      plaquetteValue D β plaq p u := by
  have h1 : ∀ {v : V} (l : Λ.Path v v),
      (D (l.holonomy (GroupElement.gaugeAct (Λ := Λ) g u))).trace =
        (D (l.holonomy u)).trace := fun {v} l ↦ by
    rw [GroupElement.holonomy_gaugeAct, map_mul, map_mul, Matrix.trace_mul_comm, ← mul_assoc,
      ← map_mul, inv_mul_cancel, map_one, one_mul]
  rw [plaquetteValue, plaquetteValue, h1, h1]

end Plaquettes

/-! ### A short time -/

section Short

variable (hb : IsLinkBasis μ hD hU T b ev o c₀) (hT : IsColourBasis T)
  (hinj : Function.Injective D) {Λ : Lattice V E} {P : Type*} [Fintype P] {β : P → ℂ}
  {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ} {η : Type*}
  {v : HilbertBasis η ℂ (ConfigL2 E κ)} {lam : η → ℝ}

open scoped Classical in
/-- The electric step `e^{-h Σ_e a_e E_e²}`. -/
def electricStep (ev : κ → ℝ) (a : E → ℝ) (h : ℝ) : ConfigL2 E κ →L[ℂ] ConfigL2 E κ :=
  if hh : ∀ k : E → κ, |Real.exp (-(h * ∑ e, a e * ev (k e)))| ≤ 1 then
    FluxTail.mulOp (fun k : E → κ ↦ Real.exp (-(h * ∑ e, a e * ev (k e)))) 1 hh else 0

omit [DecidableEq E] in
theorem electricStep_apply (hev : ∀ k, 0 ≤ ev k) (ha : ∀ e, 0 ≤ a e) {h : ℝ} (hh : 0 ≤ h)
    (f : ConfigL2 E κ) (k : E → κ) :
    electricStep ev a h f k = Real.exp (-(h * ∑ e, a e * ev (k e))) * f k := by
  have h1 : ∀ k : E → κ, |Real.exp (-(h * ∑ e, a e * ev (k e)))| ≤ 1 := fun k ↦ by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hh (Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e) (hev _))
  rw [electricStep, dite_eq_left h1, FluxTail.mulOp_apply]

omit [μ.IsOpenPosMeasure] [DecidableEq ι] in
/-- **The magnetic steps** `B(h)`, the multiplications by `e^{-h V}`, `V = Σ_p (β_p tr U_p + h.c.)`:
`‖B(h)‖ ≤ e^{h M}` and `B(h) = 1 - h V + O(h²)`, `M = Σ_p 2 |β_p| N`. -/
theorem IsLinkBasis.exists_magneticStep
    {J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
    (hJ : ∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ hD ψ) :
    ∃ (B : ℝ → ConfigL2 E κ →L[ℂ] ConfigL2 E κ) (M : ℝ), 0 ≤ M ∧
      (∀ h f, J (B h f) =ᵐ[Measure.pi fun _ : E ↦ μ] fun u ↦
        ((Real.exp (-(h * ∑ p, plaquetteValue D β plaq p u)) : ℝ) : ℂ) * J f u) ∧
      (∀ h, 0 < h → ‖B h‖ ≤ Real.exp (h * M)) ∧
      ∀ h, 0 < h → h ≤ (M + 1)⁻¹ → ∀ f, ‖B h f - f +
        (h : ℂ) • (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) f‖ ≤ M ^ 2 * h ^ 2 * ‖f‖ := by
  classical
  set N : ℝ := (Fintype.card n : ℝ) with hN
  set U : (E → G) → ℝ := fun u ↦ ∑ p, plaquetteValue D β plaq p u with hUdef
  set M : ℝ := ∑ p, 2 * ‖β p‖ * N with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hUM : ∀ u, |U u| ≤ M := fun u ↦ (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun p _ ↦ abs_plaquetteValue_le (hU := hU) β plaq p u)
  have hUm : Measurable U :=
    Finset.measurable_fun_sum _ fun p _ ↦ measurable_plaquetteValue (hD := hD) β plaq p
  have hmult : ∀ h : ℝ, ∃ B : ConfigL2 E κ →L[ℂ] ConfigL2 E κ, ∀ f,
      J (B f) =ᵐ[Measure.pi fun _ : E ↦ μ] fun u ↦ ((Real.exp (-(h * U u)) : ℝ) : ℂ) * J f u :=
    fun h ↦ exists_multiplication J (m := fun u ↦ Real.exp (-(h * U u)))
      (Real.measurable_exp.comp (hUm.const_mul h).neg) (C := Real.exp (|h| * M)) fun u ↦ by
        rw [abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.2 ((neg_le_abs _).trans ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hUM u) (abs_nonneg _)
  choose B hB using hmult
  set S := ∑ p, hb.magneticOperator (β p) (plaq p).2.steps with hS
  have hSJ : ∀ f, J (S f) =ᵐ[Measure.pi fun _ : E ↦ μ] fun u ↦ ((U u : ℝ) : ℂ) * J f u := fun f ↦ by
    filter_upwards [hb.coeFn_magneticOperator hJ β plaq f] with u h1
    rw [h1, magneticValue_eq_sum (hU := hU)]
  have hB1 : ∀ h, 0 < h → ‖B h‖ ≤ Real.exp (h * M) := fun h hh ↦
    ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun f ↦
      norm_le_of_mul (fun u ↦ by
        rw [abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.2 ((neg_le_abs _).trans ?_)
        rw [abs_mul, abs_of_pos hh]
        exact mul_le_mul_of_nonneg_left (hUM u) hh.le) (hB h f)
  have hB2 : ∀ h, 0 < h → h ≤ (M + 1)⁻¹ → ∀ f,
      ‖B h f - f + (h : ℂ) • S f‖ ≤ M ^ 2 * h ^ 2 * ‖f‖ := fun h hh hh1 f ↦ by
    refine norm_le_of_mul (J := J) (m := fun u ↦ Real.exp (-(h * U u)) - 1 + h * U u)
      (fun u ↦ ?_) ?_
    · have h1 : |h * U u| ≤ h * M := by
        rw [abs_mul, abs_of_pos hh]
        exact mul_le_mul_of_nonneg_left (hUM u) hh.le
      have h2 : h * M ≤ 1 := by
        have h3 := mul_le_mul_of_nonneg_right hh1 (by positivity : 0 ≤ M + 1)
        rw [inv_mul_cancel₀ (by positivity)] at h3
        nlinarith
      have h3 := Real.abs_exp_sub_one_sub_id_le (x := -(h * U u)) (by
        rw [abs_neg]; exact h1.trans h2)
      rw [show Real.exp (-(h * U u)) - 1 + h * U u =
        Real.exp (-(h * U u)) - 1 - -(h * U u) by ring]
      refine h3.trans ?_
      rw [neg_sq, ← sq_abs, ← mul_pow, mul_comm M]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    · rw [map_add, map_sub, map_smul]
      filter_upwards [hB h f, hSJ f, Lp.coeFn_add (J (B h f) - J f) ((h : ℂ) • J (S f)),
        Lp.coeFn_sub (J (B h f)) (J f), Lp.coeFn_smul (h : ℂ) (J (S f))] with u h1 h2 h3 h4 h5
      rw [h3, Pi.add_apply, h4, Pi.sub_apply, h5, Pi.smul_apply, h1, h2, smul_eq_mul]
      push_cast
      ring
  exact ⟨B, M, hM0, hB, hB1, hB2⟩

include hT hinj in
/-- The product of `j` electric and magnetic steps of the length `h = t / (j + 1)`, and one more
electric step, times an average with two charges. -/
theorem IsLinkBasis.opDominated_steps
    {J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
    (hJ : ∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ hD ψ) (ha : ∀ e, 0 < a e)
    {t h : ℝ} {j : ℕ} (hh0 : 0 < h) (hht : ((j + 1 : ℕ) : ℝ) * h = t)
    {B : ConfigL2 E κ →L[ℂ] ConfigL2 E κ} (hB : ∀ f, J (B f) =ᵐ[Measure.pi fun _ : E ↦ μ] fun u ↦
      ((Real.exp (-(h * ∑ p, plaquetteValue D β plaq p u)) : ℝ) : ℂ) * J f u)
    {δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hδ : ∀ e u, |heatDensity b hb.finite (t * a e) u - 1| ≤ δ)
    (hθ : ∀ p, Real.exp (t * (2 * ‖β p‖ * Fintype.card n)) - 1 ≤ θ)
    {φ ψ : G → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ) (hφ1 : ∀ x, ‖φ x‖ ≤ 1)
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) {z₀ : G} (hz₀ : ∀ u, z₀ * u = u * z₀) {ω ω' : ℂ} (hω : ω ≠ 1)
    (hω' : ω' ≠ 1) (hφz : ∀ x, φ (z₀ * x) = ω * φ x) (hψz : ∀ x, ψ (z₀ * x) = ω' * ψ x)
    (hne : ∀ p, (plaq p).2.links.Nonempty) (hlen : ∀ p, (plaq p).2.links.card ≤ 4) {n₁ n₂ : ℕ}
    (hn₁ : ∀ w, (Finset.univ.filter fun p ↦
      w ∈ (plaq p).2.links.biUnion fun e ↦ {Λ.src e, Λ.dst e}).card ≤ n₁)
    (hn₂ : ∀ w, (Finset.univ.filter fun e ↦ Λ.src e = w ∨ Λ.dst e = w).card ≤ n₂)
    (h₁ : n₁ * (θ * (2 ^ 4 * Real.exp 32)) ≤ 1 / 64) (h₂ : n₂ * (δ * Real.exp 8) ≤ 1 / 64)
    {x y : V} {ℓ : V → ℕ} (hℓy : ℓ y = 0)
    (hℓ : ∀ e, ℓ (Λ.src e) ≤ ℓ (Λ.dst e) + 1 ∧ ℓ (Λ.dst e) ≤ ℓ (Λ.src e) + 1)
    {Q Q₀ : ConfigL2 E κ →L[ℂ] ConfigL2 E κ}
    (hQ : ∀ f f', ⟪f, Q f'⟫_ℂ = ∫ g, φ (g x) * ψ (g y) * ⟪f, linksGaugeL2 b Λ g f'⟫_ℂ
      ∂Measure.pi fun _ : V ↦ μ)
    (hQ₀ : ∀ f f', ⟪f, Q₀ f'⟫_ℂ = ∫ g, ⟪f, linksGaugeL2 b Λ g f'⟫_ℂ ∂Measure.pi fun _ : V ↦ μ) :
    OpDominated J (((electricStep ev a h * B) ^ j * electricStep ev a h) * Q)
      (((32 * Real.exp 3 * (64 * Real.exp 4) ^ 2 * Real.exp (-(ℓ x : ℝ)) : ℝ) : ℂ) •
        (((electricStep ev a h * B) ^ j * electricStep ev a h) * Q₀)) := by
  classical
  have := secondCountableTopology hD hinj
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hcas : ∀ k, casimir T' (b k) = (ev k : ℂ) • b k := fun k ↦ by
    rw [casimir_eq_casimir hT hT']; exact hb.casimir_eq k
  have hs1 : ∀ s, 0 < s → Summable fun k ↦ Real.exp (-(s * ev k)) :=
    fun s hs ↦ summable_exp_ev hb hT hs
  have hev := hb.ev_nonneg_of_isColourBasis hT
  set ε : ℝ := 32 * Real.exp 3 * (64 * Real.exp 4) ^ 2 * Real.exp (-(ℓ x : ℝ)) with hε
  have hε0 : 0 ≤ ε := by positivity
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hA : ∀ (f : ConfigL2 E κ) (k : E → κ),
      electricStep ev a h f k = Real.exp (-(h * ∑ e, a e * ev (k e))) * f k :=
    electricStep_apply hev (fun e ↦ (ha e).le) hh0.le
  set q : ℕ → E → G → G → ℝ := fun i e x y ↦
    heatDensity b hb.finite ((i + 1 : ℕ) * (h * a e)) (x⁻¹ * y) with hq
  have hpos : ∀ (i : ℕ) e, 0 < ((i + 1 : ℕ) : ℝ) * (h * a e) := fun i e ↦
    mul_pos (by positivity) (mul_pos hh0 (ha e))
  have hqm : ∀ e, Measurable (Function.uncurry (q 0 e)) := fun e ↦
    (continuous_heatDensity hb.haarInner_eq hcas hT' hb.finite hs1 (hpos 0 e)).measurable.comp
      (measurable_fst.inv.mul measurable_snd)
  have hq0 : ∀ e x y, 0 ≤ q 0 e x y := fun e x y ↦ hb.heatDensity_nonneg' hT hinj (hpos 0 e) _
  have hqC : ∃ C, ∀ e x y, q 0 e x y ≤ C :=
    ⟨∑ e, heatDensity b hb.finite ((0 + 1 : ℕ) * (h * a e)) 1, fun e x y ↦
      (heatDensity_le_one hb.haarInner_eq hcas hT' hb.finite hs1 (hpos 0 e) _).trans
        (Finset.single_le_sum (f := fun e ↦ heatDensity b hb.finite ((0 + 1 : ℕ) * (h * a e)) 1)
          (fun e _ ↦ hb.heatDensity_nonneg' hT hinj (hpos 0 e) _) (Finset.mem_univ e))⟩
  have hAk : HasKernel J (electricStep ev a h) fun x y ↦ ∏ e, q 0 e (x e) (y e) := by
    refine hb.hasKernel_heat hT hinj hJ (s := fun e ↦ ((0 + 1 : ℕ) : ℝ) * (h * a e))
      (fun e ↦ hpos 0 e) fun f k ↦ ?_
    rw [hA, Finset.mul_sum]
    congr 4
    exact Finset.sum_congr rfl fun e _ ↦ by push_cast; ring
  obtain ⟨K, hK, Ω, _, ρ, _, k, F, hk, hk0, ⟨C, hC⟩, hkq, hF, hFT, hFc, hKe⟩ :=
    hAk.exists_isPathKernel (B := B) (fun p ↦ (plaq p).2.links) hqm hq0 hqC
      (fun i e x y ↦ by
        have h3 := hb.heatDensity_add_translate hT hinj (hpos i e) (hpos 0 e) x y
        rw [← h3]
        change heatDensity b hb.finite _ _ = heatDensity b hb.finite _ _
        congr 1
        push_cast
        ring)
      (w := fun p u ↦ Real.exp (-(h * plaquetteValue D β plaq p u)))
      (c := fun p ↦ h * (2 * ‖β p‖ * N))
      (fun p ↦ Real.measurable_exp.comp
        ((measurable_plaquetteValue (hD := hD) β plaq p).const_mul h).neg)
      (fun p u u' huu ↦ by rw [plaquetteValue_congr β plaq p huu])
      (fun p u ↦ by
        have h3 := abs_le.1 (abs_plaquetteValue_le (hU := hU) β plaq p u)
        constructor <;> refine Real.exp_le_exp.2 ?_ <;> nlinarith [h3.1, h3.2])
      (fun f ↦ by
        filter_upwards [hB f] with u h3
        rw [h3, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]) j
  have hK0 : ∀ x y, 0 ≤ K x y := fun x y ↦ by
    rw [hKe]
    exact integral_nonneg fun ω ↦ mul_nonneg (Finset.prod_nonneg fun e _ ↦ hk0 _ _ _ _)
      (Finset.prod_nonneg fun p _ ↦ (Real.exp_pos _).le.trans (hFc p ω).1)
  -- the classical model for two fixed configurations
  have hpw : ∀ (u u' : E → G) (g : V → G), K u (GroupElement.gaugeAct (Λ := Λ) g u') =
      pathWeight ρ Λ.src Λ.dst (fun e x y ω ↦ k e (u e) (x * u' e * y⁻¹) ω)
        (fun p ω ↦ F p ω - 1) g := fun u u' g ↦ by
    rw [hKe, pathWeight]
    simp only [add_sub_cancel]
    rfl
  have hP : ∀ u u' : E → G, IsPathWeight ρ (fun e x y ω ↦ k e (u e) (x * u' e * y⁻¹) ω)
      (fun p ω ↦ F p ω - 1) (fun p ↦ (plaq p).2.links) δ θ := fun u u' ↦
    { measurable_link := fun e ↦ (hk e).comp (measurable_const.prodMk
        (((measurable_fst.mul measurable_const).mul measurable_snd.fst.inv).prodMk
          measurable_snd.snd))
      nonneg := fun e x y ω ↦ hk0 _ _ _ _
      bounded := ⟨C, fun e x y ω ↦ hC _ _ _ _⟩
      mass := fun e x y ↦ by
        rw [hkq]
        have h3 := hδ e ((u e)⁻¹ * (x * u' e * y⁻¹))
        rwa [← hht, mul_assoc] at h3
      measurable_term := fun p ↦ (hF p).sub_const 1
      local_term := fun p ω ω' h3 ↦ by rw [hFT p ω ω' h3]
      abs_le := fun p ω ↦ by
        obtain ⟨h3, h4⟩ := hFc p ω
        have h5 : (j • fun p ↦ h * (2 * ‖β p‖ * N)) p ≤ t * (2 * ‖β p‖ * N) := by
          rw [Pi.smul_apply, nsmul_eq_mul, ← mul_assoc, ← hht]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hh0.le) (by positivity)
          push_cast
          linarith
        set c := (j • fun p ↦ h * (2 * ‖β p‖ * N)) p with hc
        have h6 := hθ p
        have h7 := Real.exp_le_exp.2 h5
        have h8 := Real.add_one_le_exp (-c)
        have h9 := Real.add_one_le_exp c
        rw [_root_.abs_le]
        constructor <;> linarith }
  have hzm : MeasurePreserving (z₀ * ·) μ μ := measurePreserving_mul_left μ z₀
  have hcen : ∀ x w y : G, z₀ * x * w * (z₀ * y)⁻¹ = x * w * y⁻¹ := fun x w y ↦ by
    have h3 : z₀ * x * w * (z₀ * y)⁻¹ = z₀ * (x * w * y⁻¹) * z₀⁻¹ := by group
    rw [h3, hz₀, mul_inv_cancel_right]
  have hle : ∀ u u' : E → G, ‖∫ g, φ (g x) * ψ (g y) *
      (K u (GroupElement.gaugeAct (Λ := Λ) g u') : ℂ) ∂Measure.pi fun _ : V ↦ μ‖ ≤
        ε * ∫ g, K u (GroupElement.gaugeAct (Λ := Λ) g u') ∂Measure.pi fun _ : V ↦ μ :=
    fun u u' ↦ by
      simp only [hpw]
      exact (hP u u').norm_integral_charges_le hφ.measurable hψ.measurable hφ1 hψ1 hzm
        (fun e x y ω ↦ by rw [hcen]) hω hω' hφz hψz hne hlen hδ0 hδ1 hθ0 hθ1 hn₁ hn₂ h₁ h₂ hℓ
        (fun p ↦ by
          have h4 := isGapless_path hℓ (plaq p).2
          rwa [Finset.insert_eq_of_mem (mem_ends_of_links_nonempty (plaq p).2 (hne p))] at h4)
        hℓy le_rfl
  have hact : Measurable (Function.uncurry fun (g : V → G) (u : E → G) ↦
      GroupElement.gaugeAct (Λ := Λ) g u) := by
    refine Measurable.of_eval fun e ↦ ?_
    have h3 : Measurable fun c : (V → G) × (E → G) ↦
        c.1 (Λ.src e) * c.2 e * (c.1 (Λ.dst e))⁻¹ := by fun_prop
    exact h3
  intro f f' hff
  refine hK.dominated_average (ν := Measure.pi fun _ : V ↦ μ) (Θ := fun g ↦ linksGaugeL2 b Λ g)
    (c := fun g ↦ φ (g x) * ψ (g y)) hK0 hact (CompactGroup.measurePreserving_gaugeAct μ Λ)
    (fun g f ↦ ?_) ((hφ.measurable.comp (measurable_pi_apply x)).mul
      (hψ.measurable.comp (measurable_pi_apply y))) (fun g ↦ ?_) hQ hQ₀ hε0 hle hff
  · have h3 := (CompactGroup.measurePreserving_gaugeAct μ Λ g).quasiMeasurePreserving.ae
      (CompactGroup.coeFn_gaugeL2 μ Λ g (J f))
    filter_upwards [h3] with u h4
    rw [linksGaugeL2, hb.waveIso_gauge hJ, h4]
    congr 1
    funext e
    rw [GroupElement.gaugeAct]
    group
  · rw [norm_mul]
    exact (mul_le_mul (hφ1 _) (hψ1 _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

include hT hinj in
/-- **The averages with two charges after a short time.** Let `t > 0`, `|p_{t a_e} - 1| ≤ δ` for the
heat kernels of the links and `e^{2 t |β_p| N} - 1 ≤ θ`, with `δ` and `θ` small. Let `φ` and `ψ` be
functions on the group that are multiplied by numbers `≠ 1` under the multiplication by a central
element. Then `e^{-t H} ∫ φ(g_x) ψ(g_y) Γ(g) dg` is dominated by `C e^{-ℓ(x)} e^{-t H} ∫ Γ(g) dg`.
-/ theorem IsLinkBasis.opDominated_average
    {J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
    (hJ : ∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ hD ψ) (ha : ∀ e, 0 < a e)
    (hv : ∀ k x, ((∑ e, a e * ev (x e) : ℝ) : ℂ) * v k x +
      (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (v k) x = lam k * v k x)
    {t : ℝ} (ht : 0 < t) {W : ConfigL2 E κ →L[ℂ] ConfigL2 E κ}
    (hW : ∀ k, W (v k) = (Real.exp (-(t * lam k)) : ℂ) • v k)
    {δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hδ : ∀ e u, |heatDensity b hb.finite (t * a e) u - 1| ≤ δ)
    (hθ : ∀ p, Real.exp (t * (2 * ‖β p‖ * Fintype.card n)) - 1 ≤ θ)
    {φ ψ : G → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ) (hφ1 : ∀ x, ‖φ x‖ ≤ 1)
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) {z₀ : G} (hz₀ : ∀ u, z₀ * u = u * z₀) {ω ω' : ℂ} (hω : ω ≠ 1)
    (hω' : ω' ≠ 1) (hφz : ∀ x, φ (z₀ * x) = ω * φ x) (hψz : ∀ x, ψ (z₀ * x) = ω' * ψ x)
    (hne : ∀ p, (plaq p).2.links.Nonempty) (hlen : ∀ p, (plaq p).2.links.card ≤ 4) {n₁ n₂ : ℕ}
    (hn₁ : ∀ w, (Finset.univ.filter fun p ↦
      w ∈ (plaq p).2.links.biUnion fun e ↦ {Λ.src e, Λ.dst e}).card ≤ n₁)
    (hn₂ : ∀ w, (Finset.univ.filter fun e ↦ Λ.src e = w ∨ Λ.dst e = w).card ≤ n₂)
    (h₁ : n₁ * (θ * (2 ^ 4 * Real.exp 32)) ≤ 1 / 64) (h₂ : n₂ * (δ * Real.exp 8) ≤ 1 / 64)
    {x y : V} {ℓ : V → ℕ} (hℓy : ℓ y = 0)
    (hℓ : ∀ e, ℓ (Λ.src e) ≤ ℓ (Λ.dst e) + 1 ∧ ℓ (Λ.dst e) ≤ ℓ (Λ.src e) + 1)
    {Q Q₀ : ConfigL2 E κ →L[ℂ] ConfigL2 E κ}
    (hQ : ∀ f f', ⟪f, Q f'⟫_ℂ = ∫ g, φ (g x) * ψ (g y) * ⟪f, linksGaugeL2 b Λ g f'⟫_ℂ
      ∂Measure.pi fun _ : V ↦ μ)
    (hQ₀ : ∀ f f', ⟪f, Q₀ f'⟫_ℂ = ∫ g, ⟪f, linksGaugeL2 b Λ g f'⟫_ℂ ∂Measure.pi fun _ : V ↦ μ) :
    OpDominated J (W * Q) (((32 * Real.exp 3 * (64 * Real.exp 4) ^ 2 * Real.exp (-(ℓ x : ℝ)) :
      ℝ) : ℂ) • (W * Q₀)) := by
  classical
  have hev := hb.ev_nonneg_of_isColourBasis hT
  obtain ⟨B, M, hM0, hB, hB1, hB2⟩ := hb.exists_magneticStep (β := β) (plaq := plaq) hJ
  have hu : ∀ k : E → κ, 0 ≤ ∑ e, a e * ev (k e) := fun k ↦
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e).le (hev _)
  have hA : ∀ h, 0 < h → ∀ (f : ConfigL2 E κ) (k : E → κ),
      electricStep ev a h f k = Real.exp (-(h * ∑ e, a e * ev (k e))) * f k := fun h hh ↦
    electricStep_apply hev (fun e ↦ (ha e).le) hh.le
  -- the product formula
  have hlim := tendsto_product_formula hu hv hA hB1 (by positivity : 0 < (M + 1)⁻¹) hB2 hM0 ht hW
  set R : ℕ → ConfigL2 E κ →L[ℂ] ConfigL2 E κ := fun n ↦
    (electricStep ev a (t / (n + 1 : ℕ)) * B (t / (n + 1 : ℕ))) ^ n *
      electricStep ev a (t / (n + 1 : ℕ)) with hR
  set ε : ℝ := 32 * Real.exp 3 * (64 * Real.exp 4) ^ 2 * Real.exp (-(ℓ x : ℝ)) with hε
  have hstep : ∀ n, OpDominated J (R n * Q) ((ε : ℂ) • (R n * Q₀)) := fun n ↦
    hb.opDominated_steps hT hinj hJ ha (t := t) (h := t / (n + 1 : ℕ)) (j := n)
      (div_pos ht (by positivity)) (mul_div_cancel₀ t (by positivity)) (hB _) hδ0 hδ1 hθ0 hθ1 hδ hθ
      hφ hψ hφ1 hψ1 hz₀ hω hω' hφz hψz hne hlen hn₁ hn₂ h₁ h₂ hℓy hℓ hQ hQ₀
  have h3 : ∀ f, Tendsto (fun n ↦ (R n * Q) f) atTop (𝓝 ((W * Q) f)) := fun f ↦ hlim (Q f)
  have h4 : ∀ f, Tendsto (fun n ↦ ((ε : ℂ) • (R n * Q₀)) f) atTop (𝓝 (((ε : ℂ) • (W * Q₀)) f)) :=
    fun f ↦ (hlim (Q₀ f)).const_smul (ε : ℂ)
  exact OpDominated.of_tendsto h3 h4 hstep

end Short

end YangMills

end LGT

end
