/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MagneticKernels
import LGTLean.Realization.CompactIsotypic

/-!
# Placeholder
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions Filter Topology LGT.FluxTail
open scoped InnerProductSpace lp TensorProduct ComplexOrder

noncomputable section

namespace LGT

/-! ### Averages with the matrix elements of a representation -/

namespace CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {ρ : G →* (H →L[ℂ] H)} (hρ : IsUnitaryRep ρ)

/-- **The averages with the matrix elements of a representation multiply as matrix units**:
`Σ_c P_{ac} P_{cb} = P_{ab}` if `Σ_c c_{ac}(g) c_{cb}(h) = c_{ab}(g h)`. -/
theorem sum_averageOp_mul {K : Type*} [Fintype K] {c : K → K → C(G, ℂ)}
    (hc : ∀ g h a b, ∑ k, c a k g * c k b h = c a b (g * h)) (a b : K) :
    ∑ k, averageOp μ hρ (c a k) * averageOp μ hρ (c k b) = averageOp μ hρ (c a b) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h1 : ∀ h, ∑ k, c a k h • ρ h (averageOp μ hρ (c k b) v) = averageOp μ hρ (c a b) v :=
    fun h ↦ by
      have h2 : ∀ k, c a k h • ρ h (averageOp μ hρ (c k b) v) =
          ∫ g, (c a k h * c k b (h⁻¹ * g)) • ρ g v ∂μ := fun k ↦ by
        rw [averageOp_apply, ← ContinuousLinearMap.integral_comp_comm _
          (integrable_smul_apply μ hρ (c k b) v), ← integral_smul,
          ← integral_mul_left_eq_self (fun g ↦ (c a k h * c k b (h⁻¹ * g)) • ρ g v) h]
        refine integral_congr_ae (.of_forall fun g ↦ ?_)
        simp only [map_smul, inv_mul_cancel_left, IsUnitaryRep.mul_apply, smul_smul]
      simp only [h2]
      rw [← integral_finsetSum _ fun k _ ↦ ?_, averageOp_apply]
      · refine integral_congr_ae (.of_forall fun g ↦ ?_)
        beta_reduce
        rw [← Finset.sum_smul, hc, mul_inv_cancel_left]
      · exact Continuous.integrable_of_hasCompactSupport ((continuous_const.mul
          ((c k b).continuous.comp (continuous_const.mul continuous_id))).smul
            (hρ.continuous_apply v)) (.of_compactSpace _)
  rw [_root_.sum_apply]
  change ∑ k, averageOp μ hρ (c a k) (averageOp μ hρ (c k b) v) = _
  have h3 : ∀ k, averageOp μ hρ (c a k) (averageOp μ hρ (c k b) v) =
      ∫ h, c a k h • ρ h (averageOp μ hρ (c k b) v) ∂μ := fun k ↦ averageOp_apply ..
  simp only [h3]
  rw [← integral_finsetSum _ fun k _ ↦ integrable_smul_apply μ hρ (c a k) _]
  simp only [h1]
  rw [integral_const, probReal_univ, one_smul]

end CompactGroup

namespace YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)}
  {ev : κ → ℝ} {o : κ} {c₀ : ℝ} {Λ : Lattice V E} {P : Type*} [Fintype P] {β : P → ℂ}
  {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ} {η : Type*}

section Commute

variable (hb : IsLinkBasis μ hD hU T b ev o c₀) (hT : IsColourBasis T)

include hb hT

omit [μ.IsOpenPosMeasure] in
theorem electricStep_linksGaugeL2 (ha : ∀ e, 0 ≤ a e) {h : ℝ} (hh : 0 ≤ h) (g : V → G)
    (f : ConfigL2 E κ) : electricStep ev a h (linksGaugeL2 b Λ g f) =
      linksGaugeL2 b Λ g (electricStep ev a h f) := by
  classical
  have hev := hb.ev_nonneg_of_isColourBasis hT
  have h1 : electricStep ev a h * linksGaugeL2 b Λ g = linksGaugeL2 b Λ g * electricStep ev a h := by
    refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
    change electricStep ev a h (linksGaugeL2 b Λ g (ketL2 y)) x =
      linksGaugeL2 b Λ g (electricStep ev a h (ketL2 y)) x
    have h2 : electricStep ev a h (ketL2 y : ConfigL2 E κ) =
        (Real.exp (-(h * ∑ e, a e * ev (y e))) : ℂ) • ketL2 y := by
      refine lp.ext (funext fun l ↦ ?_)
      rw [electricStep_apply hev ha hh]
      change _ = (Real.exp (-(h * ∑ e, a e * ev (y e))) : ℂ) * ketL2 y l
      by_cases hl : l = y
      · rw [hl]
      · rw [ketL2_apply, ite_eq_right hl, mul_zero, mul_zero]
    rw [electricStep_apply hev ha hh, h2, map_smul]
    change _ = (Real.exp (-(h * ∑ e, a e * ev (y e))) : ℂ) * linksGaugeL2 b Λ g (ketL2 y) x
    rw [linksGaugeL2_ketL2 hb]
    by_cases h3 : ∀ e, ev (x e) = ev (y e)
    · simp only [h3]
    · obtain ⟨e, he⟩ := not_forall.1 h3
      rw [Finset.prod_eq_zero (Finset.mem_univ e), mul_zero, mul_zero]
      by_contra h4
      exact he (ev_eq_of_commute hb.casimir_eq
        ((commute_casimir_leftHom hT (g (Λ.src e))).mul_right
          (commute_casimir_rightHom T (g (Λ.dst e)))) h4)
  exact congrArg (fun S ↦ S f) h1

/-- **The gauge transformations commute with `e^{-t H}`.** -/
theorem IsLinkBasis.semigroup_linksGaugeL2 (hinj : Function.Injective D) (ha : ∀ e, 0 < a e)
    {v : HilbertBasis η ℂ (ConfigL2 E κ)} {lam : η → ℝ}
    (hv : ∀ k x, ((∑ e, a e * ev (x e) : ℝ) : ℂ) * v k x +
      (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (v k) x = lam k * v k x)
    {t : ℝ} (ht : 0 < t) {W : ConfigL2 E κ →L[ℂ] ConfigL2 E κ}
    (hW : ∀ k, W (v k) = (Real.exp (-(t * lam k)) : ℂ) • v k) (g : V → G) (f : ConfigL2 E κ) :
    W (linksGaugeL2 b Λ g f) = linksGaugeL2 b Λ g (W f) := by
  classical
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  have hev := hb.ev_nonneg_of_isColourBasis hT
  obtain ⟨J, hJ⟩ := hb.exists_waveIso (V := V) (E := E) hinj Λ
  obtain ⟨B, M, hM0, hB, hB1, hB2⟩ := hb.exists_magneticStep (β := β) (plaq := plaq) hJ
  have hu : ∀ k : E → κ, 0 ≤ ∑ e, a e * ev (k e) := fun k ↦
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e).le (hev _)
  have hA : ∀ h, 0 < h → ∀ (f : ConfigL2 E κ) (k : E → κ),
      electricStep ev a h f k = Real.exp (-(h * ∑ e, a e * ev (k e))) * f k := fun h hh ↦
    electricStep_apply hev (fun e ↦ (ha e).le) hh.le
  have hlim := tendsto_product_formula hu hv hA hB1 (by positivity : 0 < (M + 1)⁻¹) hB2 hM0 ht hW
  have hBg : ∀ h f, B h (linksGaugeL2 b Λ g f) = linksGaugeL2 b Λ g (B h f) := fun h f ↦ by
    refine J.injective (Lp.ext ?_)
    have h2 := (CompactGroup.measurePreserving_gaugeAct μ Λ g⁻¹).quasiMeasurePreserving.ae (hB h f)
    rw [linksGaugeL2, hb.waveIso_gauge hJ]
    filter_upwards [hB h (linksGaugeL2 b Λ g f), CompactGroup.coeFn_gaugeL2 μ Λ g (J (B h f)),
      CompactGroup.coeFn_gaugeL2 μ Λ g (J f), h2] with u h3 h4 h5 h6
    have h7 : (fun e ↦ (g (Λ.src e))⁻¹ * u e * g (Λ.dst e)) =
        GroupElement.gaugeAct (Λ := Λ) g⁻¹ u := by
      funext e
      rw [GroupElement.gaugeAct, Pi.inv_apply, Pi.inv_apply, inv_inv]
    rw [linksGaugeL2, hb.waveIso_gauge hJ] at h3
    rw [h3, h4, h5, h7, h6]
    simp only [plaquetteValue_gaugeAct]
  have hpow : ∀ {S : ConfigL2 E κ →L[ℂ] ConfigL2 E κ},
      Commute S (linksGaugeL2 b Λ g) → ∀ (j : ℕ) f,
        (S ^ j) (linksGaugeL2 b Λ g f) = linksGaugeL2 b Λ g ((S ^ j) f) := fun hS j f ↦
    congrArg (fun S ↦ S f) (hS.pow_left j).eq
  refine tendsto_nhds_unique (hlim _) ((((linksGaugeL2 b Λ g).continuous.tendsto _).comp
    (hlim f)).congr fun j ↦ ?_)
  have hj : 0 < t / (j + 1 : ℕ) := div_pos ht (by positivity)
  have h1 : Commute (electricStep ev a (t / (j + 1 : ℕ)) * B (t / (j + 1 : ℕ)))
      (linksGaugeL2 b Λ g) := ContinuousLinearMap.ext fun f ↦ by
    change electricStep ev a _ (B _ (linksGaugeL2 b Λ g f)) =
      linksGaugeL2 b Λ g (electricStep ev a _ (B _ f))
    rw [hBg, electricStep_linksGaugeL2 hb hT (fun e ↦ (ha e).le) hj.le]
  change linksGaugeL2 b Λ g (((electricStep ev a (t / (j + 1 : ℕ)) * B (t / (j + 1 : ℕ))) ^ j)
    (electricStep ev a (t / (j + 1 : ℕ)) f)) =
      ((electricStep ev a (t / (j + 1 : ℕ)) * B (t / (j + 1 : ℕ))) ^ j)
        (electricStep ev a (t / (j + 1 : ℕ)) (linksGaugeL2 b Λ g f))
  rw [electricStep_linksGaugeL2 hb hT (fun e ↦ (ha e).le) hj.le, hpow h1]

end Commute

/-! ### The traces of the averages -/

section Trace

variable {hb : IsLinkBasis μ hD hU T b ev o c₀} {β₀ : ℝ} {ψ : η → ConfigL2 E κ} {lam p : η → ℝ}
  {z : ℝ}

/-- `Tr (e^{-β₀ H} ∫ c(g) Γ(g) dg) = ∫ c(g) Z(g) dg`. -/
theorem IsPureThermal.twistedPartition_averageOp [SecondCountableTopology G]
    (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z) (c : C(V → G, ℂ)) :
    twistedPartition β₀ ψ lam (CompactGroup.averageOp (Measure.pi fun _ : V ↦ μ)
      (isUnitaryRep_gaugeRep hb Λ) c) =
        ∫ g, c g * loopPartition b Λ β₀ ψ lam g ∂Measure.pi fun _ : V ↦ μ := by
  have : Countable η := by
    have h1 := h.thermal.summable_exp.countable_support
    rw [Function.support_eq_univ fun k ↦ (Real.exp_pos _).ne'] at h1
    exact Set.countable_univ_iff.1 h1
  set π := Measure.pi fun _ : V ↦ μ with hπ
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuous.continuousOn
  have hC' : ∀ g, ‖c g‖ ≤ C := fun g ↦ hC g (Set.mem_univ _)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC' 1)
  have hcont : ∀ k, Continuous fun g ↦ c g * ((Real.exp (-(β₀ * lam k)) : ℂ) *
      ⟪ψ k, linksGaugeL2 b Λ g (ψ k)⟫_ℂ) := fun k ↦
    c.continuous.mul (continuous_const.mul (continuous_inner_linksGaugeL2 hb _ _))
  have hbd : ∀ k g, ‖c g * ((Real.exp (-(β₀ * lam k)) : ℂ) *
      ⟪ψ k, linksGaugeL2 b Λ g (ψ k)⟫_ℂ)‖ ≤ C * Real.exp (-(β₀ * lam k)) := fun k g ↦ by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul (hC' g) (mul_le_of_le_one_right (Real.exp_pos _).le ?_) (by positivity) hC0
    refine (norm_inner_le_norm _ _).trans_eq ?_
    rw [norm_linksGaugeL2 hb, h.thermal.orthonormal.1, one_mul]
  have h1 := hasSum_integral_of_summable_integral_norm (μ := π)
    (fun k ↦ (hcont k).integrable_of_hasCompactSupport (.of_compactSpace _))
    (Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun g ↦ norm_nonneg _) (fun k ↦ by
      have h2 := norm_integral_le_of_norm_le_const (μ := π) (f := fun g ↦ ‖c g *
        ((Real.exp (-(β₀ * lam k)) : ℂ) * ⟪ψ k, linksGaugeL2 b Λ g (ψ k)⟫_ℂ)‖)
        (C := C * Real.exp (-(β₀ * lam k))) (.of_forall fun g ↦ by
          rw [norm_norm]; exact hbd k g)
      rw [probReal_univ, mul_one] at h2
      exact (le_abs_self _).trans h2) (h.thermal.summable_exp.mul_left C))
  rw [twistedPartition]
  have h3 : ∀ g, ∑' k, c g * ((Real.exp (-(β₀ * lam k)) : ℂ) *
      ⟪ψ k, linksGaugeL2 b Λ g (ψ k)⟫_ℂ) = c g * loopPartition b Λ β₀ ψ lam g := fun g ↦ by
    rw [tsum_mul_left, loopPartition, twistedPartition]
  simp only [h3] at h1
  rw [← h1.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [CompactGroup.inner_averageOp, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  beta_reduce
  rw [gaugeRep_apply]
  ring

end Trace

/-! ### The theorem -/

section Theorem

variable {hb : IsLinkBasis μ hD hU T b ev o c₀} {β₀ : ℝ} {ψ : η → ConfigL2 E κ} {lam p : η → ℝ}
  {z : ℝ}

/-- The function `D(g_x)_{ik} (D(g_y)_{jl})*` of a gauge transformation. -/
def pairElement (hD : Continuous D) (x y : V) (i k : n × n) : C(V → G, ℂ) :=
  ⟨fun g ↦ D (g x) i.1 k.1 * star (D (g y) i.2 k.2),
    ((hD.matrix_elem i.1 k.1).comp (continuous_apply x)).mul
      ((hD.matrix_elem i.2 k.2).comp (continuous_apply y)).star⟩

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [Fintype V]
  [DecidableEq V] in
theorem pairElement_mul (x y : V) (g h : V → G) (i j : n × n) :
    ∑ k, pairElement hD x y i k g * pairElement hD x y k j h = pairElement hD x y i j (g * h) := by
  change ∑ k : n × n, (D (g x) i.1 k.1 * star (D (g y) i.2 k.2)) *
    (D (h x) k.1 j.1 * star (D (h y) k.2 j.2)) = D (g x * h x) i.1 j.1 * star (D (g y * h y) i.2 j.2)
  rw [map_mul, map_mul, Matrix.mul_apply, Matrix.mul_apply, star_sum, Finset.sum_mul_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [star_mul']
  ring

/-- **Time slices for two static charges.** Let the averages with the matrix elements of two charges
be dominated by `ε` times the average without charges after the time `β₁ > 0`. Then
`|Z_{xy}| ≤ (N² ε)^{m+1} Z` for `β₀ ≥ (m + 1) β₁`. -/
theorem IsPureThermal.norm_staticPartition_le_pow [SecondCountableTopology G]
    (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z) (hT : IsColourBasis T)
    (hinj : Function.Injective D) (ha : ∀ e, 0 < a e)
    {J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
    (hJ : ∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ hD ψ) {β₁ : ℝ} (hβ₁ : 0 < β₁) (m : ℕ)
    (hm : (m + 1) * β₁ ≤ β₀) {ε : ℝ} (hε : 0 ≤ ε) (x y : V)
    (hshort : ∀ {v : HilbertBasis η ℂ (ConfigL2 E κ)} (_ : ⇑v = ψ)
      {W : ConfigL2 E κ →L[ℂ] ConfigL2 E κ}
      (_ : ∀ k, W (v k) = (Real.exp (-(β₁ * lam k)) : ℂ) • v k) (i j : n × n),
      OpDominated J (W * CompactGroup.averageOp (Measure.pi fun _ : V ↦ μ)
        (isUnitaryRep_gaugeRep hb Λ) (pairElement hD x y i j))
        ((ε : ℂ) • (W * CompactGroup.averageOp (Measure.pi fun _ : V ↦ μ)
          (isUnitaryRep_gaugeRep hb Λ) 1))) :
    ‖staticPartition μ b Λ β₀ ψ lam x y‖ ≤ ((Fintype.card n : ℝ) ^ 2 * ε) ^ (m + 1) *
      (∫ g, loopPartition b Λ β₀ ψ lam g ∂Measure.pi fun _ : V ↦ μ).re := by
  classical
  set π := Measure.pi fun _ : V ↦ μ with hπ
  have hβ₀ : 0 < β₀ := lt_of_lt_of_le (by positivity) hm
  have hev := hb.ev_nonneg_of_isColourBasis hT
  have hu : ∀ k : E → κ, 0 ≤ ∑ e, a e * ev (k e) := fun k ↦
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e).le (hev _)
  obtain ⟨v, hv⟩ := h.thermal.exists_hilbertBasis h.complete
  have heig : ∀ k x, ((∑ e, a e * ev (x e) : ℝ) : ℂ) * v k x +
      (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (v k) x = lam k * v k x := fun k x ↦ by
    rw [hv]
    exact h.thermal.eigen k x
  set S := ∑ p, hb.magneticOperator (β p) (plaq p).2.steps with hS
  have hSs : IsSelfAdjoint S := isSelfAdjoint_sum _ fun _ _ ↦ hb.isSelfAdjoint_magneticOperator _ _
  have hlam : ∀ k, 0 ≤ lam k + ‖S‖ := fun k ↦ by linarith [h.thermal.neg_le_eigenvalue hu k]
  -- the semigroup, with the energies `λ + ‖S‖`
  set U : ℝ → ConfigL2 E κ →L[ℂ] ConfigL2 E κ := fun s ↦
    if hs : 0 ≤ s then expOp v hlam hs else 0 with hUdef
  have hU' : ∀ s (hs : 0 ≤ s), U s = expOp v hlam hs := fun s hs ↦ dite_eq_left hs
  have hUv : ∀ s, 0 ≤ s → ∀ k, U s (v k) = (Real.exp (-(s * (lam k + ‖S‖))) : ℂ) • v k :=
    fun s hs k ↦ by
      refine v.repr.injective (lp.ext (funext fun l ↦ ?_))
      rw [hU' s hs, expOp, repr_specOp, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        v.repr_self]
      by_cases hl : l = k
      · rw [hl]
      · rw [lp.single_apply_ne _ _ _ hl, mul_zero, mul_zero]
  have hUadd : ∀ s t, 0 ≤ s → 0 ≤ t → U (s + t) = U s * U t := fun s t hs ht ↦ by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    rw [hU' _ (add_nonneg hs ht), hU' s hs, hU' t ht]
    refine (specOp_specOp v _ _ _ (fun k ↦ ?_) f).symm
    rw [← Real.exp_add]
    congr 1
    ring
  -- the operators `e^{-s H}`
  set W : ℝ → ConfigL2 E κ →L[ℂ] ConfigL2 E κ := fun s ↦ (Real.exp (s * ‖S‖) : ℂ) • U s with hWdef
  have hW : ∀ s, 0 ≤ s → ∀ k, W s (v k) = (Real.exp (-(s * lam k)) : ℂ) • v k := fun s hs k ↦ by
    change (Real.exp (s * ‖S‖) : ℂ) • U s (v k) = _
    rw [hUv s hs, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  have hUW : ∀ s, U s = (Real.exp (-(s * ‖S‖)) : ℂ) • W s := fun s ↦ by
    rw [hWdef]
    dsimp only
    rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one, one_smul]
  have hUg : ∀ s, 0 ≤ s → ∀ g f, U s (gaugeRep hb Λ g f) = gaugeRep hb Λ g (U s f) :=
    fun s hs g f ↦ by
      rcases hs.eq_or_lt with h0 | h0
      · have h1 : U s = 1 := by
          refine ContinuousLinearMap.ext fun f ↦ v.repr.injective (lp.ext (funext fun l ↦ ?_))
          rw [hU' s hs, expOp, repr_specOp, ← h0]
          simp
        rw [h1]
        rfl
      · rw [hUW, gaugeRep_apply, gaugeRep_apply]
        change (Real.exp (-(s * ‖S‖)) : ℂ) • W s (linksGaugeL2 b Λ g f) =
          linksGaugeL2 b Λ g ((Real.exp (-(s * ‖S‖)) : ℂ) • W s f)
        rw [hb.semigroup_linksGaugeL2 hT hinj ha heig h0 (hW s hs), map_smul]
  have hpos : ∀ s, 0 ≤ s → OpDominated J (U s) (U s) := fun s hs ↦ by
    refine .of_posCone fun f hf ↦ ?_
    rcases hs.eq_or_lt with h0 | h0
    · have h1 : U s f = f := by
        refine v.repr.injective (lp.ext (funext fun l ↦ ?_))
        rw [hU' s hs, expOp, repr_specOp, ← h0]
        simp
      rwa [h1]
    · rw [hU' s hs]
      exact ((hb.hasModulus hJ β plaq hT fun e ↦ (ha e).le).add_const (norm_nonneg S)).exp_mem
        isClosed_posCone (h.thermal.add_smul_one ‖S‖) hu
        (hSs.add (.smul (Complex.conj_ofReal _) (.one _))) hv hlam h0 hf
  -- the averages
  have hρ := isUnitaryRep_gaugeRep hb Λ
  set A : C(V → G, ℂ) → ConfigL2 E κ →L[ℂ] ConfigL2 E κ := CompactGroup.averageOp π hρ with hA
  have hAU : ∀ c s, 0 ≤ s → A c * U s = U s * A c := fun c s hs ↦
    ContinuousLinearMap.ext fun f ↦
      CompactGroup.averageOp_apply_of_intertwine π hρ hρ (U s) (hUg s hs) c f
  have hA1 : A 1 * A 1 = A 1 := CompactGroup.averageOp_mul π hρ fun g ↦ by simp
  have hsl := OpDominated.slices (J := J) hUadd hpos (P := fun i j ↦ A (pairElement hD x y i j))
    (P₀ := A 1) (CompactGroup.sum_averageOp_mul π hρ (pairElement_mul x y)) hA1
    (fun i j s hs ↦ hAU _ s hs) (fun s hs ↦ hAU _ s hs) hβ₁.le hε (fun i j ↦ by
      have h1 := (hshort hv (hW β₁ hβ₁.le) i j).smul (c := (Real.exp (-(β₁ * ‖S‖)) : ℂ))
        (r := Real.exp (-(β₁ * ‖S‖))) (by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])
      rw [smul_comm _ (ε : ℂ), ← smul_mul_assoc, ← smul_mul_assoc, ← hUW] at h1
      exact h1) m hm
  -- the traces
  have htr : ∀ i, ‖twistedPartition β₀ ψ lam (A (pairElement hD x y i i))‖ ≤
      (Fintype.card (n × n) : ℝ) ^ m * ε ^ (m + 1) * (twistedPartition β₀ ψ lam (A 1)).re :=
    fun i ↦ by
      have h1 := hsl i i
      rw [hU' β₀ hβ₀.le] at h1
      exact h.thermal.norm_twistedPartition_le_of_opDominated hv hβ₀.le hlam h1
  have htw : ∀ c : C(V → G, ℂ), twistedPartition β₀ ψ lam (A c) =
      ∫ g, c g * loopPartition b Λ β₀ ψ lam g ∂π := fun c ↦ h.twistedPartition_averageOp c
  have hone : twistedPartition β₀ ψ lam (A 1) = ∫ g, loopPartition b Λ β₀ ψ lam g ∂π := by
    rw [htw]
    exact integral_congr_ae (.of_forall fun g ↦ one_mul _)
  have hsum : staticPartition μ b Λ β₀ ψ lam x y =
      ∑ i, twistedPartition β₀ ψ lam (A (pairElement hD x y i i)) := by
    have hint : ∀ i ∈ (Finset.univ : Finset (n × n)), Integrable (fun g ↦
        pairElement hD x y i i g * loopPartition b Λ β₀ ψ lam g) π := fun i _ ↦
      ((pairElement hD x y i i).continuous.mul
        h.continuous_loopPartition).integrable_of_hasCompactSupport (.of_compactSpace _)
    simp only [htw]
    rw [staticPartition, ← integral_finsetSum _ hint]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    beta_reduce
    rw [← Finset.sum_mul]
    congr 1
    change (∑ i, D (g x) i i) * star (∑ i, D (g y) i i) =
      ∑ i : n × n, D (g x) i.1 i.1 * star (D (g y) i.2 i.2)
    rw [star_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
  rw [hsum, ← hone]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ htr i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod]
  push_cast
  ring

end Theorem

end YangMills

end LGT

end
