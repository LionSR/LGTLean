/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MagneticDeconfinement
import LGTLean.Examples.MagneticKernels
import LGTLean.Examples.MagneticStringTension
import LGTLean.Examples.ThermalWilsonLoops
import LGTLean.Net.ProductSum
import LGTLean.Reduction.CellKernels
import LGTLean.Reduction.ChargedPathKernels
import LGTLean.Reduction.InvariantTraceObservable
import LGTLean.Reduction.KernelTraces

/-!
# The area law of the spatial Wilson loops at positive temperature, for a compact gauge group

The pure gauge theory of a compact group `G` of unitary `N × N` matrices on a finite lattice,

`H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + h.c.)`, `a_e > 0`, couplings of any phases,

without a cutoff of the links. Let a central element of `G` be `ζ 1` with a primitive root of unity
`ζ` of the order `m`, and let `W_C` be the Wilson loop of a closed path `C` whose area modulo `m` is
at least `A` (`LGT.HasAreaAtLeast`). For `0 < q ≤ 1` there is `ε₀ > 0`, which depends on `q`, `N`,
`m` and on the numbers of plaquettes at a link and of links of a plaquette only, such that

`|⟨W_C⟩_T| ≤ N 2^{|C|} q^A` for `|β_p| / T ≤ ε₀` and **every** `a_e / T > 0`

in the Gibbs state on the gauge-invariant states
(`LGT.YangMills.exists_norm_thermal_wilsonLoop_le`). For a finite group see
`LGTLean/Examples/ThermalWilsonLoops.lean`.

*Proof.* For every gauge transformation `g` the trace `Tr (e^{-H/T} Γ(g) W_C)` is compared with
`Tr (e^{-H/T} Γ(g))` (`LGT.YangMills.IsPureThermal.norm_twistedPartition_loop_le`), and the mean
over `g` gives the gauge-invariant states (`LGTLean/Reduction/InvariantTraceObservable.lean`). A
factor `e^{-ε H_E}` is inserted into the trace, and `e^{-H/T}` is replaced by the products of the
product formula. The trace is then a double integral of two bounded kernels
(`LGTLean/Reduction/KernelTraces.lean`), and an integral over closed paths of the links with
positive weights. The magnetic factors of the plaquettes are close to one, for any number of steps,
and the expansion of `LGTLean/Reduction/ChargedPathKernels.lean` applies. At the end `ε → 0`.

**Scope.** `|β_p| / T` is small. For `|β_p| / a_e` small and every temperature see
`LGTLean/Examples/SpatialAreaLawAllTemperatures.lean`. There is no statement on the continuum limit.
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions Filter Topology LGT.FluxTail
open scoped InnerProductSpace lp TensorProduct ComplexOrder

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

namespace YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Λ : Lattice V E} {P : Type*} [Fintype P]

/-! ### The magnetic factors with a rotated coupling -/

section Weights

variable {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

include hU in
omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P] in
theorem plaquetteValue_eq (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x) (p : P) (u : E → G) :
    plaquetteValue D β plaq p u = 2 * (β p * (D ((plaq p).2.holonomy u)).trace).re := by
  have h1 : ∀ g : G, (D g⁻¹).trace = star (D g).trace := fun g ↦ by
    have h2 : D g⁻¹ = star (D g) := by
      have h3 : D g * D g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      calc D g⁻¹ = star (D g) * D g * D g⁻¹ := by
            rw [Matrix.mem_unitaryGroup_iff'.1 (hU g), Matrix.one_mul]
        _ = star (D g) := by rw [Matrix.mul_assoc, h3, Matrix.mul_one]
    rw [h2, star_eq_conjTranspose, trace_conjTranspose]
  rw [plaquetteValue, Lattice.Path.holonomy_reverse, h1, ← star_mul', Complex.add_re]
  change _ + (starRingEnd ℂ _).re = _
  rw [Complex.conj_re]
  ring

variable [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]

include hU in
omit [Fintype V] [DecidableEq V] in
/-- **The magnetic factors have charges under the centre.** -/
theorem isChargedWeight_plaquettes (hD : Continuous D) {z₀ : G} (hz₀ : D z₀ = ζ • 1) (β : P → ℂ)
    (plaq : P → Σ x : V, Λ.Path x x) {h : ℝ} (hh : 0 ≤ h) :
    IsChargedWeight (z₀ * ·) (fun p ↦ (plaq p).2.links)
      (fun p e ↦ ((plaq p).2.flow e : ZMod m)) (fun p ↦ h * (2 * ‖β p‖ * Fintype.card n))
      fun p j u ↦ Real.exp (-(h * plaquetteValue D
        (fun p ↦ AddChar.zmodChar m hζ.pow_eq_one j * β p) plaq p u)) where
  measurable p j := Real.measurable_exp.comp
    ((measurable_plaquetteValue (hD := hD) _ plaq p).const_mul h).neg
  local_eq p j x y hxy := by rw [plaquetteValue_congr _ plaq p hxy]
  twist p j e x := by
    have h1 : twistAt (z₀ * ·) e x = Function.update x e (z₀ * x e) := rfl
    rw [plaquetteValue_eq hU, plaquetteValue_eq hU, h1,
      GroupElement.map_holonomy_update hζ.pow_eq_one hz₀, trace_smul, smul_eq_mul,
      AddChar.map_add_eq_mul]
    congr 5
    ring
  mem p j u := by
    have h1 := abs_plaquetteValue_le (hU := hU)
      (fun p ↦ AddChar.zmodChar m hζ.pow_eq_one j * β p) plaq p u
    rw [norm_mul, IsChargedWeight.norm_zmodChar_eq_one hζ, one_mul] at h1
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    constructor <;> refine Real.exp_le_exp.2 ?_ <;> nlinarith

end Weights

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)}
  {ev : κ → ℝ} {o : κ} {c₀ : ℝ}

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [DecidableEq ι] in
/-- **The Wilson loop multiplies the functions in `L²(G^E)`.** -/
theorem IsLinkBasis.coeFn_loopOperator (hb : IsLinkBasis μ hD hU T b ev o c₀)
    {J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
    (hJ : ∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ hD ψ) {x : V} (C : Λ.Path x x)
    (φ : ConfigL2 E κ) : J (hb.loopOperator C.steps φ) =ᵐ[Measure.pi fun _ : E ↦ μ]
      fun u ↦ (D (C.holonomy u)).trace * J φ u := by
  have h1 : ∀ β : ℂ, J (hb.magneticOperator β C.steps φ) =ᵐ[Measure.pi fun _ : E ↦ μ] fun u ↦
      (β * (D (C.holonomy u)).trace + star β * (D (C.reverse.holonomy u)).trace) * J φ u :=
    fun β ↦ by
      have h2 := hb.coeFn_magneticOperator hJ (P := Unit) (fun _ ↦ β)
        (fun _ ↦ (⟨x, C⟩ : Σ x : V, Λ.Path x x)) φ
      simpa only [Fintype.sum_unique, magneticValue] using h2
  have h2 : hb.loopOperator C.steps φ = (1 / 2 : ℂ) • hb.magneticOperator 1 C.steps φ +
      (-(Complex.I / 2)) • hb.magneticOperator Complex.I C.steps φ := by
    rw [IsLinkBasis.magneticOperator, IsLinkBasis.magneticOperator]
    simp only [_root_.add_apply, _root_.smul_apply, smul_add, smul_smul]
    have h3 : -(Complex.I / 2) * Complex.I = 1 / 2 := by
      rw [neg_mul, div_mul_eq_mul_div, Complex.I_mul_I]; norm_num
    have h4 : -(Complex.I / 2) * star Complex.I = -(1 / 2) := by
      rw [Complex.star_def, Complex.conj_I, mul_neg, neg_mul, neg_neg, div_mul_eq_mul_div,
        Complex.I_mul_I]; norm_num
    rw [h3, h4, star_one, mul_one, neg_smul, add_add_add_comm, add_neg_cancel, add_zero,
      ← add_smul]
    norm_num
  rw [h2, map_add, map_smul, map_smul]
  filter_upwards [h1 1, h1 Complex.I,
    Lp.coeFn_add ((1 / 2 : ℂ) • J (hb.magneticOperator 1 C.steps φ))
      ((-(Complex.I / 2)) • J (hb.magneticOperator Complex.I C.steps φ)),
    Lp.coeFn_smul (1 / 2 : ℂ) (J (hb.magneticOperator 1 C.steps φ)),
    Lp.coeFn_smul (-(Complex.I / 2)) (J (hb.magneticOperator Complex.I C.steps φ))]
    with u h3 h4 h5 h6 h7
  rw [h5, Pi.add_apply, h6, h7, Pi.smul_apply, Pi.smul_apply, h3, h4, smul_eq_mul, smul_eq_mul,
    star_one, Complex.star_def, Complex.conj_I]
  linear_combination ((D (C.reverse.holonomy u)).trace - (D (C.holonomy u)).trace) * J φ u / 2 *
    Complex.I_sq

omit [CompactSpace G] in
/-- The powers of the central element. -/
theorem centre_iterate (hinj : Function.Injective D) {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    {z₀ : G} (hz₀ : D z₀ = ζ • 1) : (z₀ * ·)^[m] = id := by
  have h1 : z₀ ^ m = 1 := hinj (by
    rw [map_pow, hz₀, smul_pow, one_pow, hζ.pow_eq_one, one_smul, map_one])
  rw [mul_left_iterate, h1]
  funext x
  exact one_mul x

/-- A compact group of matrices is a standard Borel space. -/
theorem standardBorelSpace_of_injective (hD : Continuous D) (hinj : Function.Injective D) :
    StandardBorelSpace G := by
  have := secondCountableTopology hD hinj
  have : T2Space G := .of_injective_continuous hinj hD
  let _ := TopologicalSpace.metrizableSpaceMetric G
  infer_instance

section Trace

variable (hb : IsLinkBasis μ hD hU T b ev o c₀) (hT : IsColourBasis T)
  (hinj : Function.Injective D) {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ}

/-- The kernel of `e^{-r H_E}` for the link `e`. -/
def linkHeat (hb : IsLinkBasis μ hD hU T b ev o c₀) (a : E → ℝ) (r : ℝ) (e : E) (x y : G) : ℝ :=
  heatDensity b hb.finite (r * a e) (x⁻¹ * y)

include hT hinj

theorem IsLinkBasis.measurable_linkHeat (ha : ∀ e, 0 < a e) {r : ℝ} (hr : 0 < r) (e : E) :
    Measurable (Function.uncurry (linkHeat hb a r e)) := by
  classical
  have := secondCountableTopology hD hinj
  obtain ⟨m', T', hTh, hT'⟩ := exists_isColourBasis hU
  have hcas : ∀ k, casimir T' (b k) = (ev k : ℂ) • b k := fun k ↦ by
    rw [casimir_eq_casimir hT hT']; exact hb.casimir_eq k
  exact (continuous_heatDensity hb.haarInner_eq hcas hT' hb.finite
    (fun s hs ↦ summable_exp_ev hb hT hs) (mul_pos hr (ha e))).measurable.comp
      (measurable_fst.inv.mul measurable_snd)

theorem IsLinkBasis.linkHeat_nonneg (ha : ∀ e, 0 < a e) {r : ℝ} (hr : 0 < r) (e : E) (x y : G) :
    0 ≤ linkHeat hb a r e x y := hb.heatDensity_nonneg' hT hinj (mul_pos hr (ha e)) _

theorem IsLinkBasis.exists_linkHeat_le (ha : ∀ e, 0 < a e) {r : ℝ} (hr : 0 < r) :
    ∃ C, ∀ e x y, linkHeat hb a r e x y ≤ C := by
  classical
  obtain ⟨m', T', hTh, hT'⟩ := exists_isColourBasis hU
  have hcas : ∀ k, casimir T' (b k) = (ev k : ℂ) • b k := fun k ↦ by
    rw [casimir_eq_casimir hT hT']; exact hb.casimir_eq k
  exact ⟨∑ e, heatDensity b hb.finite (r * a e) 1, fun e x y ↦
    (heatDensity_le_one hb.haarInner_eq hcas hT' hb.finite (fun s hs ↦ summable_exp_ev hb hT hs)
      (mul_pos hr (ha e)) _).trans
        (Finset.single_le_sum (f := fun e ↦ heatDensity b hb.finite (r * a e) 1)
          (fun e _ ↦ hb.heatDensity_nonneg' hT hinj (mul_pos hr (ha e)) _) (Finset.mem_univ e))⟩

omit hT hinj in
theorem linkHeat_mul_left (r : ℝ) (e : E) (z x y : G) :
    linkHeat hb a r e (z * x) (z * y) = linkHeat hb a r e x y := by
  simp only [linkHeat]
  congr 1
  group

theorem IsLinkBasis.integral_linkHeat (ha : ∀ e, 0 < a e) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (e : E) (x y : G) :
    ∫ u, linkHeat hb a r e x u * linkHeat hb a r' e u y ∂μ = linkHeat hb a (r + r') e x y := by
  simp only [linkHeat]
  rw [add_mul, hb.heatDensity_add_translate hT hinj (mul_pos hr (ha e)) (mul_pos hr' (ha e))]

theorem IsLinkBasis.hasKernel_electricStep
    {J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
    (hJ : ∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ hD ψ) (ha : ∀ e, 0 < a e) {r : ℝ}
    (hr : 0 < r) : HasKernel J (electricStep ev a r) fun x y ↦ ∏ e, linkHeat hb a r e (x e) (y e) :=
  hb.hasKernel_heat hT hinj hJ (s := fun e ↦ r * a e) (fun e ↦ mul_pos hr (ha e)) fun f k ↦ by
    rw [electricStep_apply (hb.ev_nonneg_of_isColourBasis hT) (fun e ↦ (ha e).le) hr.le,
      Finset.mul_sum]
    simp only [mul_assoc]

/-- **The regularized trace as an integral**: for an operator `R` with the kernel `K` and the
multiplication `Y` by `Φ`. -/
theorem IsLinkBasis.tsum_regularized_eq_integral
    {J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
    (hJ : ∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ hD ψ) (ha : ∀ e, 0 < a e) {s : ℝ}
    (hs : 0 < s) {R : ConfigL2 E κ →L[ℂ] ConfigL2 E κ} {K : (E → G) → (E → G) → ℝ}
    (hK : HasKernel J R K) (g : V → G) (Y : ConfigL2 E κ →L[ℂ] ConfigL2 E κ) {Φ : (E → G) → ℂ}
    (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ u, ‖Φ u‖ ≤ M)
    (hY : ∀ f, J (Y f) =ᵐ[Measure.pi fun _ : E ↦ μ] fun u ↦ Φ u * J f u) :
    ∑' y : E → κ, (Real.exp (-(s * ∑ e, a e * ev (y e))) : ℂ) *
        ⟪ketL2 y, R ((linksGaugeL2 b Λ g * Y) (ketL2 y))⟫_ℂ =
      ∫ x, ∫ y, ((∏ e, linkHeat hb a s e (x e) (y e)) *
        K y fun e ↦ g (Λ.src e) * x e * (g (Λ.dst e))⁻¹) •
          Φ x ∂Measure.pi (fun _ : E ↦ μ) ∂Measure.pi (fun _ : E ↦ μ) := by
  classical
  have := secondCountableTopology hD hinj
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  have hev := hb.ev_nonneg_of_isColourBasis hT
  have hcountκ : Countable κ := by
    have h1 := (summable_exp_ev hb hT one_pos).countable_support
    have h2 : (Function.support fun k ↦ Real.exp (-(1 * ev k))) = Set.univ :=
      Set.eq_univ_of_forall fun k ↦ (Real.exp_pos _).ne'
    rw [h2] at h1
    exact Set.countable_univ_iff.1 h1
  have hcount : Countable (E → κ) := inferInstance
  have hAs := hb.hasKernel_electricStep hT hinj (V := V) hJ ha hs
  obtain ⟨CK, hCK⟩ := hK.bounded
  have hact : Measurable fun u : E → G ↦ GroupElement.gaugeAct (Λ := Λ) g u := by
    refine Measurable.of_eval fun e ↦ ?_
    have h3 : Measurable fun u : E → G ↦ g (Λ.src e) * u e * (g (Λ.dst e))⁻¹ := by fun_prop
    exact h3
  let w : HilbertBasis (E → κ) ℂ (ConfigL2 E κ) := ⟨LinearIsometryEquiv.refl ℂ _⟩
  have hwk : ∀ y, w y = ketL2 y := fun y ↦ rfl
  have hstepk : ∀ (y : E → κ) (f : ConfigL2 E κ), ⟪ketL2 y, electricStep ev a s f⟫_ℂ =
      (Real.exp (-(s * ∑ e, a e * ev (y e))) : ℂ) * ⟪ketL2 y, f⟫_ℂ := fun y f ↦ by
    rw [inner_ketL2, inner_ketL2, electricStep_apply hev (fun e ↦ (ha e).le) hs.le]
  have hm2 : Measurable (Function.uncurry fun (y x : E → G) ↦
      (K y (GroupElement.gaugeAct (Λ := Λ) g x) : ℂ) * Φ x) :=
    (Complex.measurable_ofReal.comp (hK.measurable.comp
      (measurable_fst.prodMk (hact.comp measurable_snd)))).mul (hΦ.comp measurable_snd)
  have hbd2 : ∀ y x, ‖(K y (GroupElement.gaugeAct (Λ := Λ) g x) : ℂ) * Φ x‖ ≤ CK * M :=
    fun y x ↦ by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (hCK _ _) (hM _) (norm_nonneg _) ((abs_nonneg _).trans (hCK y y))
  have hZ : ∀ f, J ((R * (linksGaugeL2 b Λ g * Y)) f) =ᵐ[Measure.pi fun _ : E ↦ μ] fun y ↦
      ∫ x, (K y (GroupElement.gaugeAct (Λ := Λ) g x) : ℂ) * Φ x * J f x
        ∂Measure.pi fun _ : E ↦ μ := fun f ↦ by
    have hgp := CompactGroup.measurePreserving_gaugeAct μ Λ g
    have h3 : (fun x ↦ J ((linksGaugeL2 b Λ g * Y) f) (GroupElement.gaugeAct (Λ := Λ) g x))
        =ᵐ[Measure.pi fun _ : E ↦ μ] fun x ↦ Φ x * J f x := by
      filter_upwards [hgp.quasiMeasurePreserving.ae (CompactGroup.coeFn_gaugeL2 μ Λ g (J (Y f))),
        hY f] with u h4 h5
      change J (linksGaugeL2 b Λ g (Y f)) _ = _
      rw [linksGaugeL2, hb.waveIso_gauge hJ, h4, ← h5]
      congr 1
      funext e
      rw [GroupElement.gaugeAct]
      group
    filter_upwards [hK.apply ((linksGaugeL2 b Λ g * Y) f)] with y h4
    change J (R ((linksGaugeL2 b Λ g * Y) f)) y = _
    have h6 : AEStronglyMeasurable (fun u ↦ (K y u : ℂ) * J ((linksGaugeL2 b Λ g * Y) f) u)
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
    rw [h8, mul_assoc]
  have h1 := hasSum_inner_mul_kernel hAs hm2 hbd2 hZ w
  simp only [hwk, hstepk] at h1
  have h2 := h1.tsum_eq
  have h9 : ∀ y : E → κ, (R * (linksGaugeL2 b Λ g * Y)) (ketL2 y) =
      R ((linksGaugeL2 b Λ g * Y) (ketL2 y)) := fun y ↦ rfl
  simp only [h9] at h2
  rw [h2]
  obtain ⟨CQ, hCQ⟩ := hAs.bounded
  rw [integral_integral_swap]
  · refine integral_congr_ae (.of_forall fun x ↦ integral_congr_ae (.of_forall fun y ↦ ?_))
    beta_reduce
    rw [Complex.real_smul]
    push_cast
    rw [mul_assoc]
    rfl
  · refine Integrable.of_bound (C := CQ * (CK * M)) (Measurable.aestronglyMeasurable ?_)
      (.of_forall fun r ↦ ?_)
    · exact (Complex.measurable_ofReal.comp (hAs.measurable.comp
        (measurable_snd.prodMk measurable_fst))).mul hm2
    · simp only [Function.uncurry]
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (hCQ _ _) (hbd2 _ _) (norm_nonneg _) ((abs_nonneg _).trans (hCQ r.2 r.1))

/-- **The area law for finitely many steps**, with an electric step `e^{-s H_E}` inserted. -/
theorem IsLinkBasis.norm_regularized_loop_le [DecidableEq P]
    {J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
    (hJ : ∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ hD ψ) (ha : ∀ e, 0 < a e)
    {t h s : ℝ} {j : ℕ} (hh0 : 0 < h) (hht : ((j + 1 : ℕ) : ℝ) * h = t) (hs : 0 < s)
    {B : ConfigL2 E κ →L[ℂ] ConfigL2 E κ} (hB : ∀ f, J (B f) =ᵐ[Measure.pi fun _ : E ↦ μ] fun u ↦
      ((Real.exp (-(h * ∑ p, plaquetteValue D β plaq p u)) : ℝ) : ℂ) * J f u)
    {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {z₀ : G} (hz : ∀ u, z₀ * u = u * z₀)
    (hz₀ : D z₀ = ζ • 1) {b₀ : ℝ} (hb₀ : 0 ≤ b₀)
    (hβ : ∀ p, t * (2 * ‖β p‖ * Fintype.card n) ≤ b₀) (g : V → G) {x : V} (C : Λ.Path x x) {A : ℕ}
    (hA : HasAreaAtLeast plaq C m A) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {k l : ℕ}
    (hk : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ k)
    (hl : ∀ p, (plaq p).2.links.card ≤ l)
    (hcond : (Real.exp b₀ * (1 + m * ((Real.exp b₀ - 1) * 2 ^ l / q))) ^ k ≤ 2) :
    ‖∑' y : E → κ, (Real.exp (-(s * ∑ e, a e * ev (y e))) : ℂ) * ⟪ketL2 y,
        ((electricStep ev a h * B) ^ j * electricStep ev a h)
          ((linksGaugeL2 b Λ g * hb.loopOperator C.steps) (ketL2 y))⟫_ℂ‖ ≤
      Fintype.card n * (q ^ A * 2 ^ C.links.card) *
        (∑' y : E → κ, (Real.exp (-(s * ∑ e, a e * ev (y e))) : ℂ) * ⟪ketL2 y,
          ((electricStep ev a h * B) ^ j * electricStep ev a h)
            (linksGaugeL2 b Λ g (ketL2 y))⟫_ℂ).re := by
  classical
  have := secondCountableTopology hD hinj
  have := standardBorelSpace_of_injective hD hinj
  have hzm : MeasurePreserving (z₀ * ·) μ μ := measurePreserving_mul_left μ z₀
  have hcentre := centre_iterate hinj hζ hz₀
  -- the kernel of the product
  have hw := isChargedWeight_plaquettes hζ hU hD hz₀ β plaq hh0.le
  have hs' : ∀ i : ℕ, 0 < s + (i + 1 : ℕ) * h := fun i ↦ by positivity
  have hh' : ∀ i : ℕ, 0 < (i + 1 : ℕ) * h := fun i ↦ by positivity
  obtain ⟨C₁, hC₁⟩ := (hb.hasKernel_electricStep hT hinj (V := V) hJ ha hs).bounded
  obtain ⟨K, hK, hKp, -⟩ := (hb.hasKernel_electricStep hT hinj (V := V) hJ ha
    hh0).exists_isChargedPathKernel (B := B) hcentre hzm (hb.measurable_linkHeat hT hinj ha hh0)
    (hb.linkHeat_nonneg hT hinj ha hh0) (hb.exists_linkHeat_le hT hinj ha hh0)
    (fun e ↦ linkHeat_mul_left hb h e z₀) hw (fun f ↦ by
      filter_upwards [hB f] with u h3
      rw [h3, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
      simp only [AddChar.map_zero_eq_one, one_mul])
    (Q := fun i ↦ linkHeat hb a ((i + 1 : ℕ) * h))
    (Q' := fun i ↦ linkHeat hb a (s + (i + 1 : ℕ) * h)) (by simp)
    (fun i e x y ↦ by
      rw [hb.integral_linkHeat hT hinj ha (hh' i) hh0]
      congr 1
      push_cast
      ring) (q₁ := linkHeat hb a s) (hb.measurable_linkHeat hT hinj ha hs) hC₁
    (fun e x y ↦ by rw [hb.integral_linkHeat hT hinj ha hs hh0]; simp)
    (fun i e x y ↦ by
      rw [hb.integral_linkHeat hT hinj ha (hs' i) hh0]
      congr 1
      push_cast
      ring) (hb.measurable_linkHeat hT hinj ha (hs' 0)) (hb.linkHeat_nonneg hT hinj ha (hs' 0))
    (hb.exists_linkHeat_le hT hinj ha (hs' 0)) (fun e ↦ linkHeat_mul_left hb _ e z₀) j
  -- the area law
  have hΦ : Measurable fun u : E → G ↦ (D (C.holonomy u)).trace :=
    Finset.measurable_fun_sum _ fun i _ ↦ CompactGroup.measurable_holonomy_apply hD C i i
  have hΦN : ∀ u : E → G, ‖(D (C.holonomy u)).trace‖ ≤ Fintype.card n := fun u ↦ by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
      entry_norm_bound_of_unitary (hU _) i i).trans ?_)
    simp
  have h1 := hb.tsum_regularized_eq_integral (Λ := Λ) hT hinj hJ ha hs hK g
    (hb.loopOperator C.steps) hΦ hΦN
    (hb.coeFn_loopOperator hJ C)
  have h2 := hb.tsum_regularized_eq_integral (Λ := Λ) hT hinj hJ ha hs hK g 1 (Φ := fun _ ↦ 1)
    measurable_const
    (M := 1) (fun _ ↦ by simp) fun f ↦ .of_forall fun u ↦ by simp
  rw [mul_one] at h2
  rw [h1, h2]
  have key := hKp.norm_integral_le hζ hzm hb₀ (fun p ↦ by
      rw [Pi.smul_apply, nsmul_eq_mul, ← mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (hβ p)
      rw [← hht]
      push_cast
      nlinarith)
    (fun p e he ↦ by rw [Lattice.Path.flow_eq_zero_of_notMem_links _ he, Int.cast_zero])
    (hb.measurable_linkHeat hT hinj ha hs) (hb.linkHeat_nonneg hT hinj ha hs)
    (hb.exists_linkHeat_le hT hinj ha hs) (fun e ↦ linkHeat_mul_left hb s e z₀)
    (a := fun e x ↦ g (Λ.src e) * x * (g (Λ.dst e))⁻¹) (fun e ↦ by fun_prop)
    (fun e x ↦ by rw [← mul_assoc, ← hz (g (Λ.src e))]; group) hΦ hΦN
    (d := fun e ↦ (C.flow e : ZMod m)) (fun e x ↦ by
      have h3 : twistAt (z₀ * ·) e x = Function.update x e (z₀ * x e) := rfl
      rw [h3, GroupElement.map_holonomy_update hζ.pow_eq_one hz₀, trace_smul, smul_eq_mul])
    (S := C.links) (fun e he ↦ by
      rw [Lattice.Path.flow_eq_zero_of_notMem_links _ he, Int.cast_zero]) hA hq0 hq1 hk hl hcond
  refine key.trans (le_of_eq ?_)
  congr 1
  have h3 : ∀ x y : E → G, ((∏ e, linkHeat hb a s e (x e) (y e)) *
      K y fun e ↦ g (Λ.src e) * x e * (g (Λ.dst e))⁻¹) • (1 : ℂ) =
        (((∏ e, linkHeat hb a s e (x e) (y e)) * K y fun e ↦
          g (Λ.src e) * x e * (g (Λ.dst e))⁻¹ : ℝ) : ℂ) :=
    fun x y ↦ by rw [Complex.real_smul, mul_one]
  simp only [h3, integral_complex_ofReal]
  rw [Complex.ofReal_re]

/-- **The area law for many time slabs**, with an electric step `e^{-s H_E}` inserted. A slab
consists of `i + 1` steps of the length `h`. The magnetic factors of a slab and the heat kernels of
the links for times that are not shorter than a slab are between `e^{-b₀}` and `e^{b₀}`. The number
`N + 1` of the slabs does not enter the constants. -/
theorem IsLinkBasis.norm_regularized_loop_slabs_le [DecidableEq P]
    {J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
    (hJ : ∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ hD ψ) (ha : ∀ e, 0 < a e)
    {h s : ℝ} {N i : ℕ} (hh0 : 0 < h) (hs : 0 < s)
    {B : ConfigL2 E κ →L[ℂ] ConfigL2 E κ} (hB : ∀ f, J (B f) =ᵐ[Measure.pi fun _ : E ↦ μ] fun u ↦
      ((Real.exp (-(h * ∑ p, plaquetteValue D β plaq p u)) : ℝ) : ℂ) * J f u)
    {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {z₀ : G} (hz : ∀ u, z₀ * u = u * z₀)
    (hz₀ : D z₀ = ζ • 1) {b₀ : ℝ} (hb₀ : 0 ≤ b₀)
    (hβ : ∀ p, (i + 1) * h * (2 * ‖β p‖ * Fintype.card n) ≤ b₀)
    (hheat : ∀ r, (i + 1) * h ≤ r → ∀ e x y,
      Real.exp (-b₀) ≤ linkHeat hb a r e x y ∧ linkHeat hb a r e x y ≤ Real.exp b₀)
    (g : V → G) {x : V} (C : Λ.Path x x) {A : ℕ}
    (hA : HasAreaAtLeast plaq C m A) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {k l : ℕ}
    (hk : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ k)
    (hl : ∀ p, (plaq p).2.links.card ≤ l)
    (hcond : (Real.exp b₀ * (1 + m * ((Real.exp b₀ - 1) * 2 ^ (3 * l + 2) / q))) ^
      (3 * k + 2) ≤ 2) :
    ‖∑' y : E → κ, (Real.exp (-(s * ∑ e, a e * ev (y e))) : ℂ) * ⟪ketL2 y,
        ((electricStep ev a h * B) ^ (N * (i + 1) + i) * electricStep ev a h)
          ((linksGaugeL2 b Λ g * hb.loopOperator C.steps) (ketL2 y))⟫_ℂ‖ ≤
      Fintype.card n * (q ^ A * 2 ^ C.links.card) *
        (∑' y : E → κ, (Real.exp (-(s * ∑ e, a e * ev (y e))) : ℂ) * ⟪ketL2 y,
          ((electricStep ev a h * B) ^ (N * (i + 1) + i) * electricStep ev a h)
            (linksGaugeL2 b Λ g (ketL2 y))⟫_ℂ).re := by
  classical
  have := secondCountableTopology hD hinj
  have := standardBorelSpace_of_injective hD hinj
  have hzm : MeasurePreserving (z₀ * ·) μ μ := measurePreserving_mul_left μ z₀
  have hcentre := centre_iterate hinj hζ hz₀
  have hw := isChargedWeight_plaquettes hζ hU hD hz₀ β plaq hh0.le
  have hs' : ∀ j : ℕ, 0 < s + (j + 1 : ℕ) * h := fun j ↦ by positivity
  have hh' : ∀ j : ℕ, 0 < (j + 1 : ℕ) * h := fun j ↦ by positivity
  obtain ⟨C₁, hC₁⟩ := (hb.hasKernel_electricStep hT hinj (V := V) hJ ha hs).bounded
  obtain ⟨K, hK, hKm, hKc⟩ := (hb.hasKernel_electricStep hT hinj (V := V) hJ ha
    hh0).exists_isCellKernel (B := B) hcentre hzm (hb.measurable_linkHeat hT hinj ha hh0)
    (hb.linkHeat_nonneg hT hinj ha hh0) (hb.exists_linkHeat_le hT hinj ha hh0)
    (fun e ↦ linkHeat_mul_left hb h e z₀) hw (fun f ↦ by
      filter_upwards [hB f] with u h3
      rw [h3, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
      simp only [AddChar.map_zero_eq_one, one_mul])
    (Q := fun j ↦ linkHeat hb a ((j + 1 : ℕ) * h))
    (Q' := fun j ↦ linkHeat hb a (s + (j + 1 : ℕ) * h)) (by simp)
    (fun j e x y ↦ by
      rw [hb.integral_linkHeat hT hinj ha (hh' j) hh0]
      congr 1
      push_cast
      ring) (q₁ := linkHeat hb a s) (hb.measurable_linkHeat hT hinj ha hs) hC₁
    (fun e x y ↦ by rw [hb.integral_linkHeat hT hinj ha hs hh0]; simp)
    (fun j e x y ↦ by
      rw [hb.integral_linkHeat hT hinj ha (hs' j) hh0]
      congr 1
      push_cast
      ring) (fun j ↦ hb.measurable_linkHeat hT hinj ha (hh' j))
    (fun j ↦ hb.measurable_linkHeat hT hinj ha (hs' j)) (hb.linkHeat_nonneg hT hinj ha (hs' 0))
    (hb.exists_linkHeat_le hT hinj ha (hs' 0)) (fun e ↦ linkHeat_mul_left hb _ e z₀) (n := i)
    (c₀ := b₀) (fun p ↦ by rw [← mul_assoc]; exact hβ p) (fun p ↦ by positivity)
    (fun e x y ↦ hheat _ (by push_cast; rfl) e x y)
    (fun e x y ↦ hheat _ (by push_cast; linarith) e x y) hk hl N
  -- the area law
  have hΦ : Measurable fun u : E → G ↦ (D (C.holonomy u)).trace :=
    Finset.measurable_fun_sum _ fun i _ ↦ CompactGroup.measurable_holonomy_apply hD C i i
  have hΦN : ∀ u : E → G, ‖(D (C.holonomy u)).trace‖ ≤ Fintype.card n := fun u ↦ by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
      entry_norm_bound_of_unitary (hU _) i i).trans ?_)
    simp
  have h1 := hb.tsum_regularized_eq_integral (Λ := Λ) hT hinj hJ ha hs hK g
    (hb.loopOperator C.steps) hΦ hΦN (hb.coeFn_loopOperator hJ C)
  have h2 := hb.tsum_regularized_eq_integral (Λ := Λ) hT hinj hJ ha hs hK g 1 (Φ := fun _ ↦ 1)
    measurable_const (M := 1) (fun _ ↦ by simp) fun f ↦ .of_forall fun u ↦ by simp
  rw [mul_one] at h2
  simp only [integral_smul_const] at h1 h2
  rw [h1, h2]
  have key := hKc.norm_integral_le (μ := μ) (z := (z₀ * ·)) hζ
    (hzm.prod measurePreserving_seedShift) measurePreserving_fst (fun x ↦ rfl) hKm hb₀
    (a := fun e x ↦ (g (Λ.src e) * x.1 * (g (Λ.dst e))⁻¹, x.2)) (fun e ↦ by fun_prop)
    (fun e x ↦ by
      refine Prod.ext ?_ rfl
      change g (Λ.src e) * (z₀ * x.1) * (g (Λ.dst e))⁻¹ =
        z₀ * (g (Λ.src e) * x.1 * (g (Λ.dst e))⁻¹)
      rw [← mul_assoc, ← hz (g (Λ.src e))]
      group)
    (b := fun e x ↦ g (Λ.src e) * x * (g (Λ.dst e))⁻¹) (fun e ↦ by fun_prop) (fun e x ↦ rfl) hΦ hΦN
    (d := fun e ↦ (C.flow e : ZMod m)) (fun e x ↦ by
      have h3 : twistAt (z₀ * ·) e x = Function.update x e (z₀ * x e) := rfl
      rw [h3, GroupElement.map_holonomy_update hζ.pow_eq_one hz₀, trace_smul, smul_eq_mul])
    (S := C.links) (fun u u' h3 ↦ by
      rw [Lattice.Path.holonomy_congr C fun e he ↦ h3 e (by
        rw [Lattice.Path.links_eq_toFinset_linkList]
        exact List.mem_toFinset.2 he)]) hA hq0 hq1 (by omega) hcond
  refine key.trans (le_of_eq ?_)
  congr 1
  simp only [Complex.real_smul, mul_one, integral_complex_ofReal]
  rw [Complex.ofReal_re]

end Trace

section Limit

variable {hb : IsLinkBasis μ hD hU T b ev o c₀} {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x}
  {a : E → ℝ} {η : Type*} {ψ : η → ConfigL2 E κ} {lam p : η → ℝ} {z : ℝ} {β₀ : ℝ}

/-- **Bounds of a trace from the product formula**: a bound that holds for the products of `N_j + 1`
steps, `N_j → ∞`, with an electric step inserted, holds for `Tr (e^{-β₀ H} Γ(g) W_C)`. -/
theorem IsPureThermal.norm_twistedPartition_le_of_steps
    (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z)
    (hT : IsColourBasis T) (hinj : Function.Injective D) (ha : ∀ e, 0 < a e) (hβ₀ : 0 < β₀)
    (g : V → G) {x : V} (C : Λ.Path x x) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {M₀ : ℝ}
    (H : ∀ {J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)},
      (∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ hD ψ) → ∀ {s : ℝ}, 0 < s → ∀ (j : ℕ)
      {B : ConfigL2 E κ →L[ℂ] ConfigL2 E κ}, (∀ f, J (B f) =ᵐ[Measure.pi fun _ : E ↦ μ] fun u ↦
        ((Real.exp (-(β₀ / (N j + 1 : ℕ) * ∑ p, plaquetteValue D β plaq p u)) : ℝ) : ℂ) * J f u) →
      ‖∑' y : E → κ, (Real.exp (-(s * ∑ e, a e * ev (y e))) : ℂ) * ⟪ketL2 y,
          ((electricStep ev a (β₀ / (N j + 1 : ℕ)) * B) ^ N j *
            electricStep ev a (β₀ / (N j + 1 : ℕ)))
              ((linksGaugeL2 b Λ g * hb.loopOperator C.steps) (ketL2 y))⟫_ℂ‖ ≤
        M₀ * (∑' y : E → κ, (Real.exp (-(s * ∑ e, a e * ev (y e))) : ℂ) * ⟪ketL2 y,
          ((electricStep ev a (β₀ / (N j + 1 : ℕ)) * B) ^ N j *
            electricStep ev a (β₀ / (N j + 1 : ℕ)))
              (linksGaugeL2 b Λ g (ketL2 y))⟫_ℂ).re) :
    ‖twistedPartition β₀ ψ lam (linksGaugeL2 b Λ g * hb.loopOperator C.steps)‖ ≤
      M₀ * (loopPartition b Λ β₀ ψ lam g).re := by
  classical
  have hev := hb.ev_nonneg_of_isColourBasis hT
  have hu : ∀ k : E → κ, 0 ≤ ∑ e, a e * ev (k e) := fun k ↦
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e).le (hev _)
  obtain ⟨J, hJ⟩ := hb.exists_waveIso (V := V) (E := E) hinj Λ
  obtain ⟨v, hv⟩ := h.thermal.exists_hilbertBasis h.complete
  have heig : ∀ k x, ((∑ e, a e * ev (x e) : ℝ) : ℂ) * v k x +
      (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (v k) x = lam k * v k x := fun k x ↦ by
    rw [hv]
    exact h.thermal.eigen k x
  -- the operator `e^{-β₀ H}`
  set S := ∑ p, hb.magneticOperator (β p) (plaq p).2.steps with hS
  have hlam : ∀ k, 0 ≤ lam k + ‖S‖ := fun k ↦ by linarith [h.thermal.neg_le_eigenvalue hu k]
  have hW : ∀ k, ((Real.exp (β₀ * ‖S‖) : ℂ) • expOp v hlam hβ₀.le) (v k) =
      (Real.exp (-(β₀ * lam k)) : ℂ) • v k := fun k ↦ by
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
  -- the product formula
  obtain ⟨B, M, hM0, hB, hB1, hB2⟩ := hb.exists_magneticStep (β := β) (plaq := plaq) hJ
  have hstep : ∀ r, 0 < r → ∀ (f : ConfigL2 E κ) (k : E → κ),
      electricStep ev a r f k = Real.exp (-(r * ∑ e, a e * ev (k e))) * f k := fun r hr ↦
    electricStep_apply hev (fun e ↦ (ha e).le) hr.le
  have hlim := tendsto_product_formula hu heig hstep hB1 (by positivity : 0 < (M + 1)⁻¹) hB2 hM0
    hβ₀ hW
  have hlim' := fun f ↦ (hlim f).comp hN
  -- the electric steps
  set s : ℕ → ℝ := fun i ↦ 1 / ((i : ℝ) + 1) with hs
  have hs0 : ∀ i, 0 < s i := fun i ↦ by positivity
  let w : HilbertBasis (E → κ) ℂ (ConfigL2 E κ) := ⟨LinearIsometryEquiv.refl ℂ _⟩
  have hwk : ∀ y, w y = ketL2 y := fun y ↦ rfl
  have key := norm_tsum_le_of_regularized v w (fun k ↦ (Real.exp_pos (-(β₀ * lam k))).le)
    h.thermal.summable_exp hW hlim' (q := fun i y ↦ Real.exp (-(s i * ∑ e, a e * ev (y e))))
    (A := fun i ↦ electricStep ev a (s i)) (fun i y ↦ (Real.exp_pos _).le)
    (fun i ↦ (isPureThermal_ketL2 (hb := hb) (Λ := Λ) (plaq := plaq) hT ha
      (hs0 i)).thermal.summable_exp)
    (fun i y ↦ by
      refine lp.ext (funext fun x ↦ ?_)
      rw [hstep _ (hs0 i), hwk]
      change _ = (Real.exp (-(s i * ∑ e, a e * ev (y e))) : ℂ) * ketL2 y x
      by_cases hxy : x = y
      · rw [hxy]
      · rw [ketL2_apply, ite_eq_right hxy, mul_zero, mul_zero])
    (tendsto_diagonal hu hstep hs0 tendsto_one_div_add_atTop_nhds_zero_nat)
    (Y := linksGaugeL2 b Λ g * hb.loopOperator C.steps) (Y' := linksGaugeL2 b Λ g)
    (c := M₀) fun i j ↦
      H hJ (hs0 i) j (hB _)
  rw [hv] at key
  exact key

/-- **The area law for a fixed gauge transformation** `g`:
`|Tr (e^{-β₀ H} Γ(g) W_C)| ≤ N 2^{|C|} q^A Tr (e^{-β₀ H} Γ(g))`. -/
theorem IsPureThermal.norm_twistedPartition_loop_le (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z)
    (hT : IsColourBasis T) (hinj : Function.Injective D) (ha : ∀ e, 0 < a e) (hβ₀ : 0 < β₀)
    {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {z₀ : G} (hz : ∀ u, z₀ * u = u * z₀)
    (hz₀ : D z₀ = ζ • 1) {b₀ : ℝ} (hb₀ : 0 ≤ b₀)
    (hβ : ∀ p, β₀ * (2 * ‖β p‖ * Fintype.card n) ≤ b₀) (g : V → G) {x : V} (C : Λ.Path x x) {A : ℕ}
    (hA : HasAreaAtLeast plaq C m A) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {k l : ℕ}
    (hk : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ k)
    (hl : ∀ p, (plaq p).2.links.card ≤ l)
    (hcond : (Real.exp b₀ * (1 + m * ((Real.exp b₀ - 1) * 2 ^ l / q))) ^ k ≤ 2) :
    ‖twistedPartition β₀ ψ lam (linksGaugeL2 b Λ g * hb.loopOperator C.steps)‖ ≤
      Fintype.card n * (q ^ A * 2 ^ C.links.card) * (loopPartition b Λ β₀ ψ lam g).re := by
  classical
  exact h.norm_twistedPartition_le_of_steps hT hinj ha hβ₀ g C tendsto_id fun hJ _ hs j _ hB ↦
    hb.norm_regularized_loop_le hT hinj hJ ha (t := β₀) (j := j) (div_pos hβ₀ (by positivity))
      (mul_div_cancel₀ β₀ (by positivity)) hs hB hζ hz hz₀ hb₀ hβ g C hA hq0 hq1 hk hl hcond

/-- **The area law for a fixed gauge transformation at low temperature.** The time `β₀` is cut into
`N + 1` slabs, so short that the magnetic factors of a slab, and so long that the heat kernels of
the links, are between `e^{-b₀}` and `e^{b₀}`. -/
theorem IsPureThermal.norm_twistedPartition_loop_slabs_le
    (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z)
    (hT : IsColourBasis T) (hinj : Function.Injective D) (ha : ∀ e, 0 < a e) (hβ₀ : 0 < β₀)
    {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {z₀ : G} (hz : ∀ u, z₀ * u = u * z₀)
    (hz₀ : D z₀ = ζ • 1) {b₀ : ℝ} (hb₀ : 0 ≤ b₀) (N : ℕ)
    (hβ : ∀ p, β₀ / (N + 1 : ℕ) * (2 * ‖β p‖ * Fintype.card n) ≤ b₀)
    (hheat : ∀ r, β₀ / (N + 1 : ℕ) ≤ r → ∀ e x y,
      Real.exp (-b₀) ≤ linkHeat hb a r e x y ∧ linkHeat hb a r e x y ≤ Real.exp b₀)
    (g : V → G) {x : V} (C : Λ.Path x x) {A : ℕ}
    (hA : HasAreaAtLeast plaq C m A) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {k l : ℕ}
    (hk : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ k)
    (hl : ∀ p, (plaq p).2.links.card ≤ l)
    (hcond : (Real.exp b₀ * (1 + m * ((Real.exp b₀ - 1) * 2 ^ (3 * l + 2) / q))) ^
      (3 * k + 2) ≤ 2) :
    ‖twistedPartition β₀ ψ lam (linksGaugeL2 b Λ g * hb.loopOperator C.steps)‖ ≤
      Fintype.card n * (q ^ A * 2 ^ C.links.card) * (loopPartition b Λ β₀ ψ lam g).re := by
  classical
  have h1 : ∀ i : ℕ, ((i : ℝ) + 1) * (β₀ / (N * (i + 1) + i + 1 : ℕ)) =
      β₀ / (N + 1 : ℕ) := fun i ↦ by
    push_cast
    field_simp
    ring
  refine h.norm_twistedPartition_le_of_steps hT hinj ha hβ₀ g C (N := fun i ↦ N * (i + 1) + i)
    (tendsto_atTop_mono (fun i ↦ Nat.le_add_left _ _) tendsto_id) fun hJ _ hs i _ hB ↦
      hb.norm_regularized_loop_slabs_le hT hinj hJ ha (div_pos hβ₀ (by positivity)) hs hB hζ hz hz₀
        hb₀ (fun p ↦ by rw [h1]; exact hβ p) (fun r hr ↦ hheat r (by rwa [h1] at hr)) g C hA hq0 hq1
          hk hl hcond

/-- The states without matter: the matrix elements of a gauge transformation. -/
theorem inner_spectator_gauge (hb : IsLinkBasis μ hD hU T b ev o c₀) (g : V → G) (y : V → Unit)
    (f f' : ConfigL2 E κ) :
    ⟪spectator y f, chargedGaugeL2 (noMatterBasis V) b Λ (noMatter V D) g (spectator y f')⟫_ℂ =
      ⟪f, linksGaugeL2 b Λ g f'⟫_ℂ := by
  have h1 : chargeMatrix (noMatterBasis V) (noMatter V D) g y y = 1 := by
    rw [chargeMatrix, of_apply]
    refine Finset.prod_eq_one fun v _ ↦ ?_
    change (noMatterBasis V v).repr (noMatterBasis V v (y v)) (y v) = 1
    rw [Module.Basis.repr_self, Finsupp.single_eq_same]
  rw [inner_spectator, slice_chargedGaugeL2 hb, Fintype.sum_unique, Subsingleton.elim default y,
    sliceL2_spectator_self, h1, one_smul]

/-- **The Wilson loop as an operator on the states without matter.** -/
def loopObservable (hb : IsLinkBasis μ hD hU T b ev o c₀) {x : V} (C : Λ.Path x x) :
    ℓ²((V → Unit) × (E → κ), ℂ) →L[ℂ] ℓ²((V → Unit) × (E → κ), ℂ) :=
  ampliation (Equiv.refl _) (hb.loopOperator C.steps)

/-- **From a bound for every gauge transformation to the Gibbs state on the gauge-invariant
states.** -/
theorem IsPureThermal.norm_tsum_loop_le (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z)
    (hT : IsColourBasis T) (hinj : Function.Injective D) (ha : ∀ e, 0 < a e) (hβ₀ : 0 < β₀)
    {x : V} (C : Λ.Path x x) {M₀ : ℝ}
    (H : ∀ g : V → G, ‖twistedPartition β₀ ψ lam (linksGaugeL2 b Λ g * hb.loopOperator C.steps)‖ ≤
      M₀ * (loopPartition b Λ β₀ ψ lam g).re)
    {I : Type*} {φ : I → ℓ²((V → Unit) × (E → κ), ℂ)} {ω : I → ℝ}
    (hφ : IsInvariantEigenbasis (noMatterBasis V) b Λ (noMatter V D) ev plaq a β φ ω) :
    (Summable fun i ↦ Real.exp (-(β₀ * ω i))) ∧
      (Summable fun i ↦ (Real.exp (-(β₀ * ω i)) : ℂ) * ⟪φ i, loopObservable hb C (φ i)⟫_ℂ) ∧
      ‖∑' i, (Real.exp (-(β₀ * ω i)) : ℂ) * ⟪φ i, loopObservable hb C (φ i)⟫_ℂ‖ ≤
        M₀ * ∑' i, Real.exp (-(β₀ * ω i)) := by
  classical
  have := secondCountableTopology hD hinj
  set π := Measure.pi fun _ : V ↦ μ with hπ
  have hsa : IsSelfAdjoint (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) :=
    isSelfAdjoint_sum _ fun _ _ ↦ hb.isSelfAdjoint_magneticOperator _ _
  have h1 : ∀ (v : V) (g : G) (i j : Unit), (noMatterBasis V v).repr
      (((noMatter V D v).charge g : Module.End ℂ ℂ) (noMatterBasis V v i)) j = 1 :=
    fun v g i j ↦ by
      change (noMatterBasis V v).repr (noMatterBasis V v i) j = 1
      rw [Module.Basis.repr_self, Subsingleton.elim i j, Finsupp.single_eq_same]
  have hsp := h.thermal.spectator (Y := V → Unit)
  obtain ⟨v, hv⟩ := hsp.exists_hilbertBasis (hasSum_inner_spectator h.complete)
  have h2 := hsp.hasSum_exp_inner_fixed (ν := π) (A := chargedGaugeL2 (noMatterBasis V) b Λ
      (noMatter V D)) (φ := φ) (ω := ω) (hsa.map (ampliation _)) hv
    (norm_chargedGaugeL2 hb fun _ _ _ _ ↦ rfl) (chargedGaugeL2_mul hb)
    (continuous_inner_chargedGaugeL2 hb (fun _ _ _ _ ↦ rfl) fun v i j ↦
      (continuous_const (y := (1 : ℂ))).congr fun g ↦ (h1 v g i j).symm) hφ.orthonormal
    (fun j q ↦ by
      rw [← chargedMagnetic_eq hb (bM := noMatterBasis V) (matter := noMatter V D)]
      exact hφ.eigen j q) hφ.invariant hφ.complete (loopObservable hb C)
  have h3 : ∀ g : V → G, twistedPartition β₀ (fun q : (V → Unit) × η ↦ spectator q.1 (ψ q.2))
      (fun q ↦ lam q.2) (chargedGaugeL2 (noMatterBasis V) b Λ (noMatter V D) g *
        loopObservable hb C) = twistedPartition β₀ ψ lam
          (linksGaugeL2 b Λ g * hb.loopOperator C.steps) := fun g ↦ by
    rw [h.thermal.twistedPartition_spectator (r := fun _ ↦ 1)
      (Γ := linksGaugeL2 b Λ g * hb.loopOperator C.steps) fun y f ↦ ?_]
    · simp
    · change ⟪spectator y f, chargedGaugeL2 (noMatterBasis V) b Λ (noMatter V D) g
        (loopObservable hb C (spectator y f))⟫_ℂ = _
      rw [loopObservable, ampliation_spectator, inner_spectator_gauge hb, one_mul]
      rfl
  simp only [h3] at h2
  have h4 := h.hasSum_exp_gaugeInvariant hφ
  have hre : ∫ g, loopPartition b Λ β₀ ψ lam g ∂π =
      ((∫ g, (loopPartition b Λ β₀ ψ lam g).re ∂π : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    have h5 := h.loopPartition_nonneg hinj hT (fun e ↦ (ha e).le) hβ₀ g
    exact Complex.ext rfl (Complex.nonneg_iff.1 h5).2.symm
  rw [hre] at h4
  have h5 := Complex.hasSum_ofReal.1 h4
  refine ⟨h5.summable, h2.summable, ?_⟩
  rw [h2.tsum_eq, h5.tsum_eq, ← integral_const_mul]
  have hint : Integrable (fun g ↦ (loopPartition b Λ β₀ ψ lam g).re) π :=
    (Complex.continuous_re.comp h.continuous_loopPartition).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  exact norm_integral_le_of_norm_le (hint.const_mul _) (.of_forall H)

end Limit

/-- **The area law of the spatial Wilson loops at positive temperature.** Let `G` be a compact group
of unitary `N × N` matrices (in the faithful representation `D`) with a central element `ζ 1`, `ζ` a
primitive root of unity of the order `m`. Let `0 < q ≤ 1`, and let `k`, `l` be numbers. There is
`ε₀ > 0` such that for `H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + h.c.)`, `a_e > 0`, on every finite
lattice with at most `k` plaquettes at a link and at most `l` links in a plaquette, at the inverse
temperature `β₀ > 0` with `β₀ |β_p| ≤ ε₀`, for every closed path `C` whose area modulo `m` is at
least `A`:

`|Σ_i e^{-β₀ ω_i} ⟨φ_i, W_C φ_i⟩| ≤ N 2^{|C|} q^A Σ_i e^{-β₀ ω_i}`,

with an orthonormal basis `φ_i` of the gauge-invariant states, of eigenvectors of `H` with the
eigenvalues `ω_i`. Both sums converge. There is no condition on the ratio of `a_e` to the
temperature, and no cutoff of the links. -/
theorem exists_norm_thermal_wilsonLoop_le (hb : IsLinkBasis μ hD hU T b ev o c₀)
    (hT : IsColourBasis T) (hinj : Function.Injective D) {m : ℕ} (hm : m ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) {z₀ : G} (hz₀ : D z₀ = ζ • 1) (k l : ℕ) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      [Fintype P] {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x},
      (∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ k) →
      (∀ p, (plaq p).2.links.card ≤ l) →
      ∀ {a : E → ℝ} {β : P → ℂ} {β₀ : ℝ}, (∀ e, 0 < a e) → 0 < β₀ → (∀ p, β₀ * ‖β p‖ ≤ ε₀) →
      ∀ {I : Type*} {φ : I → ℓ²((V → Unit) × (E → κ), ℂ)} {ω : I → ℝ},
        IsInvariantEigenbasis (noMatterBasis V) b Λ (noMatter V D) ev plaq a β φ ω →
        ∀ {x : V} (C : Λ.Path x x) {A : ℕ}, HasAreaAtLeast plaq C m A →
          (Summable fun i ↦ Real.exp (-(β₀ * ω i))) ∧
          (Summable fun i ↦ (Real.exp (-(β₀ * ω i)) : ℂ) * ⟪φ i, loopObservable hb C (φ i)⟫_ℂ) ∧
          ‖∑' i, (Real.exp (-(β₀ * ω i)) : ℂ) * ⟪φ i, loopObservable hb C (φ i)⟫_ℂ‖ ≤
            Fintype.card n * 2 ^ C.links.card * q ^ A * ∑' i, Real.exp (-(β₀ * ω i)) := by
  have : NeZero m := ⟨hm⟩
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hcont : Continuous fun b : ℝ ↦
      (Real.exp b * (1 + m * ((Real.exp b - 1) * 2 ^ l / q))) ^ k := by fun_prop
  have h0 := hcont.tendsto 0
  simp only [Real.exp_zero, sub_self, zero_mul, zero_div, mul_zero, add_zero, mul_one, one_pow]
    at h0
  obtain ⟨δ, hδ, hδ2⟩ := Metric.eventually_nhds_iff.1
    (h0.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  refine ⟨δ / 2 / (2 * N + 1), by positivity, fun {V E P} _ _ _ _ _ {Λ plaq} hk hl {a β β₀} ha hβ₀
    hβ {I φ ω} hφ {x} C {A} hA ↦ ?_⟩
  obtain ⟨η, ψ, lam, p, z, hth⟩ := hb.exists_isPureThermal hT Λ plaq ha β hβ₀
  have hcond := (hδ2 (y := δ / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)).le
  obtain ⟨h1, h2, h3⟩ := hth.norm_tsum_loop_le hT hinj ha hβ₀ C (fun g ↦
    hth.norm_twistedPartition_loop_le hT hinj ha hβ₀ hζ (z₀ := z₀) (fun u ↦ hinj (by
      rw [map_mul, map_mul, hz₀, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one])) hz₀
    (half_pos hδ).le (fun p ↦ by
      have h4 := hβ p
      rw [le_div_iff₀ (by positivity)] at h4
      have h5 : 0 ≤ β₀ * ‖β p‖ := by positivity
      calc _ = β₀ * ‖β p‖ * (2 * N) := by ring
        _ ≤ β₀ * ‖β p‖ * (2 * N + 1) := mul_le_mul_of_nonneg_left (by linarith) h5
        _ ≤ _ := h4) g C hA hq0 hq1 hk hl hcond) hφ
  refine ⟨h1, h2, h3.trans (le_of_eq ?_)⟩
  ring

end YangMills

end LGT

end
