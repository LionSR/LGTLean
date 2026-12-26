/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MagneticKernels
import LGTLean.Examples.MagneticStringTension
import LGTLean.Examples.ThermalWilsonLoops
import LGTLean.Net.ProductSum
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
`Tr (e^{-H/T} Γ(g))` (`LGT.YangMills.IsPureThermal.norm_twistedPartition_loop_le`), and the mean over
`g` gives the gauge-invariant states (`LGTLean/Reduction/InvariantTraceObservable.lean`). A factor
`e^{-ε H_E}` is inserted into the trace, and `e^{-H/T}` is replaced by the products of the product
formula. The trace is then a double integral of two bounded kernels
(`LGTLean/Reduction/KernelTraces.lean`), and an integral over closed paths of the links with
positive weights. The magnetic factors of the plaquettes are close to one, for any number of steps,
and the expansion of `LGTLean/Reduction/ChargedPathKernels.lean` applies. At the end `ε → 0`.

**Scope.** `|β_p| / T` is small. There is no statement on the continuum limit.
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

section Trace

variable (hb : IsLinkBasis μ hD hU T b ev o c₀) (hT : IsColourBasis T)
  (hinj : Function.Injective D) {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ}

include hT hinj in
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
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  obtain ⟨m', T', hTh, hT'⟩ := exists_isColourBasis hU
  have hcas : ∀ k, casimir T' (b k) = (ev k : ℂ) • b k := fun k ↦ by
    rw [casimir_eq_casimir hT hT']; exact hb.casimir_eq k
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
  have hzm : MeasurePreserving (z₀ * ·) μ μ := measurePreserving_mul_left μ z₀
  -- the heat kernels
  have hstep : ∀ r, 0 < r → ∀ (f : ConfigL2 E κ) (k : E → κ),
      electricStep ev a r f k = Real.exp (-(r * ∑ e, a e * ev (k e))) * f k := fun r hr ↦
    electricStep_apply hev (fun e ↦ (ha e).le) hr.le
  set Q : ℝ → E → G → G → ℝ := fun r e x y ↦ heatDensity b hb.finite (r * a e) (x⁻¹ * y) with hQ
  have hpos : ∀ r, 0 < r → ∀ e, 0 < r * a e := fun r hr e ↦ mul_pos hr (ha e)
  have hQm : ∀ r, 0 < r → ∀ e, Measurable (Function.uncurry (Q r e)) := fun r hr e ↦
    (continuous_heatDensity hb.haarInner_eq hcas hT' hb.finite hs1 (hpos r hr e)).measurable.comp
      (measurable_fst.inv.mul measurable_snd)
  have hQ0 : ∀ r, 0 < r → ∀ e x y, 0 ≤ Q r e x y := fun r hr e x y ↦
    hb.heatDensity_nonneg' hT hinj (hpos r hr e) _
  have hQC : ∀ r, 0 < r → ∃ C, ∀ e x y, Q r e x y ≤ C := fun r hr ↦
    ⟨∑ e, heatDensity b hb.finite (r * a e) 1, fun e x y ↦
      (heatDensity_le_one hb.haarInner_eq hcas hT' hb.finite hs1 (hpos r hr e) _).trans
        (Finset.single_le_sum (f := fun e ↦ heatDensity b hb.finite (r * a e) 1)
          (fun e _ ↦ hb.heatDensity_nonneg' hT hinj (hpos r hr e) _) (Finset.mem_univ e))⟩
  have hQz : ∀ r e x y, Q r e (z₀ * x) (z₀ * y) = Q r e x y := fun r e x y ↦ by
    simp only [hQ]
    congr 1
    group
  have hAk : ∀ r, 0 < r → HasKernel J (electricStep ev a r) fun x y ↦ ∏ e, Q r e (x e) (y e) :=
    fun r hr ↦ hb.hasKernel_heat hT hinj hJ (s := fun e ↦ r * a e) (hpos r hr) fun f k ↦ by
      rw [hstep r hr, Finset.mul_sum]
      simp only [mul_assoc]
  -- the kernel of the product
  have hw := isChargedWeight_plaquettes hζ hU hD hz₀ β plaq hh0.le
  obtain ⟨K, hK, hKp⟩ := (hAk h hh0).exists_isChargedPathKernel (B := B) hzm (hQm h hh0)
    (hQ0 h hh0) (hQC h hh0) (hQz h) hw (fun f ↦ by
      filter_upwards [hB f] with u h3
      rw [h3, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
      simp only [AddChar.map_zero_eq_one, one_mul]) j
  set R := (electricStep ev a h * B) ^ j * electricStep ev a h with hR
  obtain ⟨CK, hCK⟩ := hK.bounded
  have hact : Measurable fun u : E → G ↦ GroupElement.gaugeAct (Λ := Λ) g u := by
    refine Measurable.of_eval fun e ↦ ?_
    have h3 : Measurable fun u : E → G ↦ g (Λ.src e) * u e * (g (Λ.dst e))⁻¹ := by fun_prop
    exact h3
  -- the traces as double integrals
  let w : HilbertBasis (E → κ) ℂ (ConfigL2 E κ) := ⟨LinearIsometryEquiv.refl ℂ _⟩
  have hwk : ∀ y, w y = ketL2 y := fun y ↦ rfl
  have hstepk : ∀ (y : E → κ) (f : ConfigL2 E κ), ⟪ketL2 y, electricStep ev a s f⟫_ℂ =
      (Real.exp (-(s * ∑ e, a e * ev (y e))) : ℂ) * ⟪ketL2 y, f⟫_ℂ := fun y f ↦ by
    rw [inner_ketL2, inner_ketL2, hstep s hs]
  have htr : ∀ (Y : ConfigL2 E κ →L[ℂ] ConfigL2 E κ) (Φ : (E → G) → ℂ), Measurable Φ →
      ∀ M : ℝ, (∀ u, ‖Φ u‖ ≤ M) → (∀ f, J (Y f) =ᵐ[Measure.pi fun _ : E ↦ μ] fun u ↦
        Φ u * J f u) →
      ∑' y : E → κ, (Real.exp (-(s * ∑ e, a e * ev (y e))) : ℂ) *
        ⟪ketL2 y, R ((linksGaugeL2 b Λ g * Y) (ketL2 y))⟫_ℂ =
        ∫ x, ∫ y, ((∏ e, Q s e (x e) (y e)) * K y fun e ↦ g (Λ.src e) * x e * (g (Λ.dst e))⁻¹) •
          Φ x ∂Measure.pi (fun _ : E ↦ μ) ∂Measure.pi (fun _ : E ↦ μ) := fun Y Φ hΦ M hM hY ↦ by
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
    have h1 := hasSum_inner_mul_kernel (hAk s hs) hm2 hbd2 hZ w
    simp only [hwk, hstepk] at h1
    have h2 := h1.tsum_eq
    have h9 : ∀ y : E → κ, (R * (linksGaugeL2 b Λ g * Y)) (ketL2 y) =
        R ((linksGaugeL2 b Λ g * Y) (ketL2 y)) := fun y ↦ rfl
    simp only [h9] at h2
    rw [h2]
    obtain ⟨CQ, hCQ⟩ := (hAk s hs).bounded
    rw [integral_integral_swap]
    · refine integral_congr_ae (.of_forall fun x ↦ integral_congr_ae (.of_forall fun y ↦ ?_))
      beta_reduce
      rw [Complex.real_smul]
      push_cast
      rw [mul_assoc]
      rfl
    · refine Integrable.of_bound (C := CQ * (CK * M)) (Measurable.aestronglyMeasurable ?_)
        (.of_forall fun r ↦ ?_)
      · exact (Complex.measurable_ofReal.comp ((hAk s hs).measurable.comp
          (measurable_snd.prodMk measurable_fst))).mul hm2
      · simp only [Function.uncurry]
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (hCQ _ _) (hbd2 _ _) (norm_nonneg _) ((abs_nonneg _).trans (hCQ r.2 r.1))
  -- the area law
  have hΦ : Measurable fun u : E → G ↦ (D (C.holonomy u)).trace :=
    Finset.measurable_fun_sum _ fun i _ ↦ CompactGroup.measurable_holonomy_apply hD C i i
  have hΦN : ∀ u : E → G, ‖(D (C.holonomy u)).trace‖ ≤ Fintype.card n := fun u ↦ by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
      entry_norm_bound_of_unitary (hU _) i i).trans ?_)
    simp
  have h1 := htr (hb.loopOperator C.steps) _ hΦ _ hΦN (hb.coeFn_loopOperator hJ C)
  have h2 := htr 1 (fun _ ↦ 1) measurable_const 1 (fun _ ↦ by simp)
    fun f ↦ .of_forall fun u ↦ by simp
  rw [mul_one] at h2
  rw [h1, h2]
  have key := hKp.norm_integral_le hζ hzm hb₀ (fun p ↦ by
      rw [Pi.smul_apply, nsmul_eq_mul, ← mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (hβ p)
      rw [← hht]
      push_cast
      nlinarith)
    (fun p e he ↦ by rw [Lattice.Path.flow_eq_zero_of_notMem_links _ he, Int.cast_zero])
    (hQm s hs) (hQ0 s hs) (hQC s hs) (hQz s)
    (a := fun e x ↦ g (Λ.src e) * x * (g (Λ.dst e))⁻¹) (fun e ↦ by fun_prop)
    (fun e x ↦ by rw [← mul_assoc, ← hz (g (Λ.src e))]; group) hΦ hΦN
    (d := fun e ↦ (C.flow e : ZMod m)) (fun e x ↦ by
      have h3 : twistAt (z₀ * ·) e x = Function.update x e (z₀ * x e) := rfl
      rw [h3, GroupElement.map_holonomy_update hζ.pow_eq_one hz₀, trace_smul, smul_eq_mul])
    (S := C.links) (fun e he ↦ by
      rw [Lattice.Path.flow_eq_zero_of_notMem_links _ he, Int.cast_zero]) hA hq0 hq1 hk hl hcond
  refine key.trans (le_of_eq ?_)
  congr 1
  have h3 : ∀ x y : E → G, ((∏ e, Q s e (x e) (y e)) *
      K y fun e ↦ g (Λ.src e) * x e * (g (Λ.dst e))⁻¹) • (1 : ℂ) =
        (((∏ e, Q s e (x e) (y e)) * K y fun e ↦ g (Λ.src e) * x e * (g (Λ.dst e))⁻¹ : ℝ) : ℂ) :=
    fun x y ↦ by rw [Complex.real_smul, mul_one]
  simp only [h3, integral_complex_ofReal]
  rw [Complex.ofReal_re]

end Trace

end YangMills

end LGT

end
