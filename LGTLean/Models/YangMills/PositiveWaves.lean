/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.Diamagnetic
import LGTLean.Models.YangMills.GaugeInvariantVectors
import LGTLean.Models.YangMills.LoopLaw
import LGTLean.Net.TracePositivity
import LGTLean.Realization.CompactLatticeL2
import LGTLean.Reduction.PositiveTrace

/-!
# Positive wave functions, and the comparison with the electric energy

For the pure gauge theory of a compact group `G` of `N × N` matrices, `D : G → U(N)` faithful, on
any finite lattice, without a cutoff, let

`H_E = Σ_e a_e E_e²`, `H = H_E + V`, `V = Σ_p (β_p tr U_p + h.c.)`, `M = Σ_p 2 |β_p| N`,

with `a_e ≥ 0`. For every gauge transformation `Γ(g)`, `g : V → G`, and every temperature `1/β₀`

`0 ≤ Z(g)`, `e^{-β₀ M} Z_E(g) ≤ Z(g) ≤ e^{β₀ M} Z_E(g)`,

where `Z(g) = Tr (e^{-β₀ H} Γ(g))` and `Z_E(g) = Tr (e^{-β₀ H_E} Γ(g))`
(`LGT.YangMills.IsPureThermal.loopPartition_nonneg`,
`LGT.YangMills.IsPureThermal.re_loopPartition_mem_Icc`), for couplings `β_p` of any phases, so for
either sign of real couplings. More generally the couplings `β` and `β'` are compared
with `M = Σ_p 2 |β'_p - β_p| N` (`LGT.YangMills.IsPureThermal.exp_mul_loopPartition_le`). `M` is an
upper bound of `|V|`, and the constants are not optimal; `M` grows with the number of plaquettes.

*Proof.* For a faithful representation the states are the functions in `L²(G^E)`
(`LGT.YangMills.IsLinkBasis.exists_waveIso`). There `V` is the multiplication by a real function
between `-M` and `M` (`LGT.YangMills.IsLinkBasis.coeFn_magneticOperator`) and `Γ(g)` a translation
(`LGT.YangMills.IsLinkBasis.waveIso_gauge`), so `V + M`, `M - V` and `Γ(g)` preserve the functions
that are not negative. By the diamagnetic inequality the modulus of a function has no larger energy
(`LGT.YangMills.IsLinkBasis.hasModulus`), which is the criterion of
`LGT.IsThermalFamily.exp_mul_twistedPartition_le`. No kernel of the semigroup is used, and no
product formula.
-/

open Matrix ManyBody MeasureTheory LGT.FluxTail LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct ComplexOrder

noncomputable section

namespace LGT

namespace YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)}
  {ev : κ → ℝ} {o : κ} {c : ℝ}

/-! ### The wave functions in `L²` -/

section Isometry

variable (V E) in
/-- **The wave function of a state in `L²(G^E)`.** -/
def waveLp (μ : Measure G) [IsProbabilityMeasure μ] (hD : Continuous D) :
    (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D) →ₗ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) where
  toFun ψ := (memLp_wave μ hD ψ 2).toLp
  map_add' ψ φ := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun u ↦ map_add _ _ _)
  map_smul' r ψ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun u ↦ map_smul _ _ _)

omit [DecidableEq V] [DecidableEq E] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
theorem coeFn_waveLp (hD : Continuous D) (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    waveLp V E μ hD ψ =ᵐ[Measure.pi fun _ : E ↦ μ] wave ψ := (memLp_wave μ hD ψ 2).coeFn_toLp

variable (hb : IsLinkBasis μ hD hU T b ev o c)

include hb

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [DecidableEq V] [DecidableEq E] in
theorem IsLinkBasis.inner_waveLp (ψ φ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ⟪waveLp V E μ hD ψ, waveLp V E μ hD φ⟫_ℂ = basisInner (configBasis b V E) ψ φ := by
  classical
  rw [basisInner_configBasis, pureBasis, ← latticeInner_eq_basisInner (noMatterBasis V) μ hD hU
    hb.haarInner_eq, latticeInner_eq_wave, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_waveLp hD ψ, coeFn_waveLp hD φ] with u h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]
  rfl

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [DecidableEq V] [DecidableEq E] in
/-- **The wave functions of the basis states are a basis of `L²(G^E)`**, for a faithful
representation: the isometry from the square-summable functions of the labels. -/
theorem IsLinkBasis.exists_waveIso (hinj : Function.Injective D) (Λ : Lattice V E) :
    ∃ J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ),
      ∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ hD ψ := by
  classical
  have := metrizableSpace hD hinj
  have := secondCountableTopology hD hinj
  set v : (E → κ) → Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) := fun k ↦
    waveLp V E μ hD (configBasis b V E k) with hv
  have horth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro k l
    rw [hv]
    dsimp only
    rw [hb.inner_waveLp, basisInner_basis_left, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [eq_comm]
  have hspan : ∀ ψ, waveLp V E μ hD ψ ∈ Submodule.span ℂ (Set.range v) := fun ψ ↦ by
    rw [← (configBasis b V E).linearCombination_repr ψ, Finsupp.linearCombination_apply,
      map_finsuppSum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    dsimp only
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hdense : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    have h1 : DenseRange fun l : ⨂[ℂ] _ : E, Space D ↦
        ContinuousMap.toLp 2 (Measure.pi fun _ : E ↦ μ) ℂ (linkContinuousMap hD l) :=
      (ContinuousMap.toLp_denseRange ℂ (Measure.pi fun _ : E ↦ μ) ℂ (p := 2)
        ENNReal.ofNat_ne_top).comp (denseRange_linkContinuousMap hD hU hinj)
          (ContinuousMap.toLp 2 _ ℂ).continuous
    refine fun x _ ↦ (closure_mono ?_) (h1 x)
    rintro _ ⟨l, rfl⟩
    obtain ⟨f, hf, -⟩ := exists_wave_eq (V := V) Λ
      ((mem_range_linkContinuousMap_iff hD (linkContinuousMap hD l)).1 ⟨l, rfl⟩)
    have h2 : ContinuousMap.toLp 2 (Measure.pi fun _ : E ↦ μ) ℂ (linkContinuousMap hD l) =
        waveLp V E μ hD f := Lp.ext <| by
      filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (Measure.pi fun _ : E ↦ μ)
        (linkContinuousMap hD l), coeFn_waveLp (μ := μ) hD f] with u h3 h4
      rw [h3, h4, hf]
    dsimp only
    rw [h2]
    exact hspan f
  set B := HilbertBasis.mk horth hdense with hB
  refine ⟨B.repr.symm, fun ψ ↦ ?_⟩
  have h1 : (B.repr.symm.toLinearEquiv.toLinearMap ∘ₗ toL2 (configBasis b V E)) =
      waveLp V E μ hD := (configBasis b V E).ext fun k ↦ by
    change B.repr.symm (toL2 (configBasis b V E) (configBasis b V E k)) = _
    rw [toL2_basis_eq_ketL2, ketL2]
    have h2 := B.repr_symm_single k
    rw [hB, HilbertBasis.coe_mk] at h2
    convert h2
  exact LinearMap.congr_fun h1 ψ

end Isometry

/-! ### The gauge transformations -/

section Gauge

variable {Λ : Lattice V E}

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- **The gauge transformations translate the wave functions.** -/
theorem wave_gauge (g : V → G) (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) (u : E → G) :
    wave (((system Λ (noMatter V D)).gauge g : Module.End ℂ _) ψ) u =
      wave ψ fun e ↦ (g (Λ.src e))⁻¹ * u e * g (Λ.dst e) := by
  rw [wave_eq, wave_eq, value_gauge, coe_gauge_matterSystem]
  congr 1
  exact LinearMap.congr_fun (PiTensorProduct.map_id (R := ℂ) (s := fun _ : V ↦ ℂ)) _

omit [μ.IsOpenPosMeasure] in
theorem waveLp_gauge [μ.IsMulRightInvariant] (g : V → G)
    (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    waveLp V E μ hD (((system Λ (noMatter V D)).gauge g : Module.End ℂ _) ψ) =
      CompactGroup.gaugeL2 μ Λ g (waveLp V E μ hD ψ) := by
  refine Lp.ext ?_
  have h2 := (CompactGroup.measurePreserving_gaugeAct μ Λ g⁻¹).quasiMeasurePreserving.ae
    (coeFn_waveLp (μ := μ) hD ψ)
  filter_upwards [CompactGroup.coeFn_gaugeL2 μ Λ g (waveLp V E μ hD ψ), h2,
    coeFn_waveLp (μ := μ) hD (((system Λ (noMatter V D)).gauge g : Module.End ℂ _) ψ)]
    with u h1 h2 h3
  have h4 : GroupElement.gaugeAct (Λ := Λ) g⁻¹ u =
      fun e ↦ (g (Λ.src e))⁻¹ * u e * g (Λ.dst e) := by
    funext e
    rw [GroupElement.gaugeAct, Pi.inv_apply, Pi.inv_apply, inv_inv]
  rw [h4] at h2
  rw [h1, h2, h3, wave_gauge]

omit [Fintype V] [DecidableEq V] [DecidableEq E] [CompactSpace G] [μ.IsOpenPosMeasure] in
/-- The gauge transformations of `L²(G^E)` preserve the functions that are not negative. -/
theorem ae_nonneg_gaugeL2 [μ.IsMulRightInvariant] (g : V → G)
    {f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)} (hf : ∀ᵐ u ∂Measure.pi fun _ : E ↦ μ, 0 ≤ f u) :
    ∀ᵐ u ∂Measure.pi fun _ : E ↦ μ, 0 ≤ CompactGroup.gaugeL2 μ Λ g f u := by
  have h2 := (CompactGroup.measurePreserving_gaugeAct μ Λ g⁻¹).quasiMeasurePreserving.ae hf
  filter_upwards [CompactGroup.coeFn_gaugeL2 μ Λ g f, h2] with u h1 h2
  rw [h1]
  convert h2 using 3
  rw [GroupElement.gaugeAct, Pi.inv_apply, Pi.inv_apply, inv_inv]

end Gauge

/-! ### The magnetic term and the gauge transformations -/

section Operators

variable {J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
  (hJ : ∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ hD ψ) {Λ : Lattice V E}
  {P : Type*} [Fintype P] (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x)

variable (D) in
/-- The bound `∑_p 2 |β_p| N` of the magnetic term. -/
def magneticBound (β : P → ℂ) : ℝ := ∑ p, 2 * ‖β p‖ * (Fintype.card n : ℝ)

omit [DecidableEq n] in
theorem magneticBound_nonneg : 0 ≤ magneticBound (n := n) β :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
include hU in
/-- The magnetic term is a real function between two bounds. -/
theorem magneticValue_mem (u : E → G) :
    0 ≤ (magneticBound (n := n) β : ℂ) + magneticValue D β plaq u ∧
    0 ≤ (magneticBound (n := n) β : ℂ) - magneticValue D β plaq u := by
  have h1 : (magneticValue D β plaq u).im = 0 := by
    have h2 : ∀ p, (D ((plaq p).2.reverse.holonomy u)).trace =
        star (D ((plaq p).2.holonomy u)).trace := fun p ↦ by
      rw [Lattice.Path.holonomy_reverse, ← Matrix.trace_conjTranspose]
      congr 1
      have h3 := Matrix.mem_unitaryGroup_iff'.1 (hU ((plaq p).2.holonomy u))
      have h4 : D ((plaq p).2.holonomy u) * D ((plaq p).2.holonomy u)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel, map_one]
      calc D ((plaq p).2.holonomy u)⁻¹ = (star (D ((plaq p).2.holonomy u)) *
            D ((plaq p).2.holonomy u)) * D ((plaq p).2.holonomy u)⁻¹ := by rw [h3, one_mul]
        _ = _ := by rw [mul_assoc, h4, mul_one, star_eq_conjTranspose]
    rw [magneticValue, Complex.im_sum]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [h2, ← star_mul', Complex.star_def, Complex.add_im, Complex.conj_im, add_neg_cancel]
  have h2 := norm_magneticValue_le β plaq hU u
  have h3 := abs_le.1 ((Complex.abs_re_le_norm _).trans h2)
  constructor <;> refine Complex.le_def.2 ⟨?_, ?_⟩ <;>
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.sub_re, Complex.add_im,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, h1, add_zero, sub_zero]
  · change 0 ≤ ∑ p, 2 * ‖β p‖ * (Fintype.card n : ℝ) + _
    linarith [h3.1]
  · change 0 ≤ ∑ p, 2 * ‖β p‖ * (Fintype.card n : ℝ) - _
    linarith [h3.2]

include hJ

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [DecidableEq V] [DecidableEq E] in
/-- **The magnetic term multiplies the functions in `L²(G^E)`.** -/
theorem IsLinkBasis.coeFn_magneticOperator (hb : IsLinkBasis μ hD hU T b ev o c)
    (φ : ConfigL2 E κ) :
    J ((∑ p, hb.magneticOperator (β p) (plaq p).2.steps) φ) =ᵐ[Measure.pi fun _ : E ↦ μ]
      fun u ↦ magneticValue D β plaq u * J φ u := by
  classical
  have hwave : wave (magnetic Λ (noMatter V D) β plaq (pureVacuum D V E)) =
      magneticValue D β plaq := funext fun u ↦ by rw [wave_magnetic, wave_pureVacuum, mul_one]
  have hm : MemLp (magneticValue D β plaq) ⊤ (Measure.pi fun _ : E ↦ μ) :=
    hwave ▸ memLp_wave μ hD _ ⊤
  set v : Lp ℂ ⊤ (Measure.pi fun _ : E ↦ μ) := hm.toLp with hv
  set B : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) :=
    (ContinuousLinearMap.mul ℂ ℂ).holderL (Measure.pi fun _ : E ↦ μ) ⊤ 2 2 v with hB
  have hBc : ∀ f, B f =ᵐ[Measure.pi fun _ : E ↦ μ] fun u ↦ magneticValue D β plaq u * f u :=
    fun f ↦ by
      filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) v f, hm.coeFn_toLp]
        with u h1 h2
      rw [← h2]
      exact h1
  have key : J ((∑ p, hb.magneticOperator (β p) (plaq p).2.steps) φ) = B (J φ) :=
    (denseRange_toL2 (configBasis b V E)).induction_on (p := fun φ ↦
      J ((∑ p, hb.magneticOperator (β p) (plaq p).2.steps) φ) = B (J φ)) φ
      (isClosed_eq (J.continuous.comp (ContinuousLinearMap.continuous _))
        (B.continuous.comp J.continuous)) fun x ↦ by
        rw [hb.sum_magneticOperator_toL2 Λ plaq β, hJ, hJ]
        refine Lp.ext ?_
        filter_upwards [hBc (waveLp V E μ hD x), coeFn_waveLp (μ := μ) hD x,
          coeFn_waveLp (μ := μ) hD ((∑ p, loopTerm (noMatter V D) β plaq p) x)] with u h1 h2 h3
        rw [h1, h2, h3]
        exact wave_magnetic β plaq x u
  rw [key]
  exact hBc _

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [DecidableEq V] [DecidableEq E] in
/-- **The Wilson loop multiplies the functions in `L²(G^E)`.** -/
theorem IsLinkBasis.coeFn_loopOperator (hb : IsLinkBasis μ hD hU T b ev o c)
    {Λ : Lattice V E} {x : V} (C : Λ.Path x x) (φ : ConfigL2 E κ) :
    J (hb.loopOperator C.steps φ) =ᵐ[Measure.pi fun _ : E ↦ μ]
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

omit [μ.IsOpenPosMeasure] in
/-- **The gauge transformations translate the functions in `L²(G^E)`.** -/
theorem IsLinkBasis.waveIso_gauge [μ.IsMulRightInvariant] (hb : IsLinkBasis μ hD hU T b ev o c)
    (g : V → G) (φ : ConfigL2 E κ) :
    J (extendL2 (configBasis b V E) ((system Λ (noMatter V D)).gauge g : Module.End ℂ _) φ) =
      CompactGroup.gaugeL2 μ Λ g (J φ) := by
  have hbd : IsL2Bounded (configBasis b V E)
      ((system Λ (noMatter V D)).gauge g : Module.End ℂ _) 1 := fun x ↦ by
    have h1 : ∀ y, ‖toL2 (configBasis b V E) y‖ = ‖toL2 (pureBasis b V E) y‖ := fun y ↦
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
        rw [norm_sq_toL2, norm_sq_toL2, basisInner_configBasis])
    rw [h1, h1, one_mul, hb.norm_toL2_gauge]
  refine (denseRange_toL2 (configBasis b V E)).induction_on (p := fun φ ↦
      J (extendL2 (configBasis b V E) ((system Λ (noMatter V D)).gauge g : Module.End ℂ _) φ) =
        CompactGroup.gaugeL2 μ Λ g (J φ)) φ
      (isClosed_eq (J.continuous.comp (ContinuousLinearMap.continuous _))
        ((CompactGroup.gaugeL2 μ Λ g).continuous.comp J.continuous)) fun x ↦ ?_
  rw [extendL2_toL2 hbd, hJ, hJ, waveLp_gauge]

/-- The gauge transformations preserve the functions that are not negative. -/
theorem IsLinkBasis.gauge_mem_posCone (hb : IsLinkBasis μ hD hU T b ev o c) (g : V → G)
    {φ : ConfigL2 E κ} (hφ : φ ∈ posCone J) :
    extendL2 (configBasis b V E) ((system Λ (noMatter V D)).gauge g : Module.End ℂ _) φ ∈
      posCone J := by
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  rw [mem_posCone_iff, hb.waveIso_gauge hJ]
  exact ae_nonneg_gaugeL2 g (mem_posCone_iff.1 hφ)

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [DecidableEq V] [DecidableEq E] in
/-- The difference of two magnetic terms and a constant preserve the functions that are not
negative. -/
theorem IsLinkBasis.magnetic_mem_posCone (hb : IsLinkBasis μ hD hU T b ev o c) (β' : P → ℂ)
    {φ : ConfigL2 E κ} (hφ : φ ∈ posCone J) :
    (∑ p, hb.magneticOperator (β' p) (plaq p).2.steps -
        ∑ p, hb.magneticOperator (β p) (plaq p).2.steps) φ +
      (magneticBound (n := n) (β' - β) : ℂ) • φ ∈ posCone J := by
  rw [mem_posCone_iff]
  have h0 : ∀ ψ χ : ConfigL2 E κ, ∀ r : ℂ, J ((ψ - χ) + r • φ) = (J ψ - J χ) + r • J φ :=
    fun ψ χ r ↦ by rw [map_add, map_sub, map_smul]
  change ∀ᵐ u ∂_, 0 ≤ J ((((∑ p, hb.magneticOperator (β' p) (plaq p).2.steps) φ) -
    (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) φ) +
      (magneticBound (n := n) (β' - β) : ℂ) • φ) u
  rw [h0]
  filter_upwards [hb.coeFn_magneticOperator hJ β plaq φ, hb.coeFn_magneticOperator hJ β' plaq φ,
    mem_posCone_iff.1 hφ, Lp.coeFn_add (J ((∑ p, hb.magneticOperator (β' p) (plaq p).2.steps) φ) -
      J ((∑ p, hb.magneticOperator (β p) (plaq p).2.steps) φ))
      ((magneticBound (n := n) (β' - β) : ℂ) • J φ),
    Lp.coeFn_sub (J ((∑ p, hb.magneticOperator (β' p) (plaq p).2.steps) φ))
      (J ((∑ p, hb.magneticOperator (β p) (plaq p).2.steps) φ)),
    Lp.coeFn_smul (magneticBound (n := n) (β' - β) : ℂ) (J φ)] with u h1 h2 h3 h4 h5 h6
  rw [h4, Pi.add_apply, h5, Pi.sub_apply, h6, Pi.smul_apply, h1, h2, smul_eq_mul]
  have h7 : magneticValue D (β' - β) plaq u =
      magneticValue D β' plaq u - magneticValue D β plaq u := by
    simp only [magneticValue, Pi.sub_apply, star_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have h8 := mul_nonneg (magneticValue_mem (hU := hU) (β' - β) plaq u).1 h3
  rw [h7] at h8
  convert h8 using 1
  ring

omit [DecidableEq V] [DecidableEq E] in
/-- **The modulus of a function has no larger energy**, in the form of `LGT.HasModulus`, from the
diamagnetic inequality. -/
theorem IsLinkBasis.hasModulus [DecidableEq ι] (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) :
    HasModulus (posCone J) (fun k ↦ ∑ e, a e * ev (k e))
      (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) := fun φ hφ ε hε ↦ by
  classical
  obtain ⟨x, rfl⟩ := exists_toL2_eq (J := configBasis b V E) hφ
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hHT : couplingHamiltonian Λ (noMatter V D) T a β plaq =
      couplingHamiltonian Λ (noMatter V D) T' a β plaq := by
    rw [couplingHamiltonian, couplingHamiltonian, casimir_eq_casimir hT hT']
  obtain ⟨f, hf, -, hf1, hf2⟩ := exists_diamagnetic (Λ := Λ) μ hU T' hTh β plaq hD ha x hε
  rw [← hHT] at hf2
  have hin : ∀ y y', latticeInner (noMatterBasis V) μ y y' =
      basisInner (configBasis b V E) y y' := fun y y' ↦ by
      rw [basisInner_configBasis, pureBasis,
        ← latticeInner_eq_basisInner (noMatterBasis V) μ hD hU hb.haarInner_eq]
  have hw0 : ∀ᵐ u ∂(Measure.pi fun _ : E ↦ μ), ∃ r : ℝ, ‖J (toL2 (configBasis b V E) x) u‖ ≤ r ∧
      J (toL2 (configBasis b V E) f) u = r := by
    rw [hJ, hJ]
    filter_upwards [coeFn_waveLp (μ := μ) hD x, coeFn_waveLp (μ := μ) hD f] with u h1 h2
    rw [h1, h2]
    exact hf u
  have hfin : (Function.support (toL2 (configBasis b V E) f)).Finite :=
    ((configBasis b V E).repr f).support.finite_toSet.subset fun k hk ↦ by
      simpa [toL2_apply] using hk
  refine ⟨toL2 (configBasis b V E) f, mem_posCone_iff.2 ?_, _,
    (LocalCutoff.summable_diag hfin _).hasSum, ?_, ?_, fun g hg ↦ ?_⟩
  · filter_upwards [hw0] with u ⟨r, h1, h2⟩
    rw [h2]
    exact_mod_cast (norm_nonneg _).trans h1
  · rw [norm_sq_toL2, norm_sq_toL2, ← hin, ← hin]
    exact hf1
  · have h1 := hb.energyForm_toL2_coupling Λ a β plaq
    simp only [LocalCutoff.energyForm] at h1
    rw [h1, h1, ← basisInner_configBasis, ← hin, ← hin]
    exact hf2
  · rw [← J.inner_map_map, ← J.inner_map_map g, L2.inner_def, L2.inner_def]
    have h1 : ∀ y : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ), Integrable (fun u ↦ ⟪J g u, y u⟫_ℂ)
      (Measure.pi fun _ : E ↦ μ) := fun y ↦ L2.integrable_inner (𝕜 := ℂ) (J g) y
    have h2 : ∀ y : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ),
        (∫ u, ⟪J g u, y u⟫_ℂ ∂(Measure.pi fun _ : E ↦ μ)).re =
          ∫ u, (⟪J g u, y u⟫_ℂ).re ∂(Measure.pi fun _ : E ↦ μ) := fun y ↦
      (integral_re (h1 y)).symm
    rw [h2, h2]
    refine integral_mono_ae (h1 _).re (h1 _).re ?_
    filter_upwards [hw0, mem_posCone_iff.1 hg] with u ⟨r, h3, h4⟩ h5
    obtain ⟨h6, h7⟩ := Complex.le_def.1 h5
    rw [Complex.zero_re] at h6
    rw [Complex.zero_im] at h7
    change (⟪J g u, _⟫_ℂ).re ≤ (⟪J g u, _⟫_ℂ).re
    rw [h4, RCLike.inner_apply, RCLike.inner_apply, Complex.mul_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, ← h7, Complex.ofReal_re]
    simp only [neg_zero, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (((Complex.re_le_norm _)).trans h3) h6

end Operators

/-! ### The comparison -/

omit [μ.IsOpenPosMeasure] in
/-- The electric energies of a link are not negative. -/
theorem IsLinkBasis.ev_nonneg_of_isColourBasis [DecidableEq ι] (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (k : κ) : 0 ≤ ev k := by
  classical
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have h1 := haarInner_casimir_nonneg μ hD hU hTh (b k)
  rw [casimir_eq_casimir hT hT', hb.haarInner_eq, hb.casimir_eq, map_smul, basisInner_basis] at h1
  simpa using h1

/-- **`Z(g)` is not negative**: `Z(g) = Tr (e^{-β₀ H} Γ(g)) ≥ 0`,
`H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + h.c.)`, for every gauge transformation `g`; in particular it
is real. -/
theorem IsPureThermal.loopPartition_nonneg [DecidableEq ι] {hb : IsLinkBasis μ hD hU T b ev o c}
    (hinj : Function.Injective D) (hT : IsColourBasis T) {Λ : Lattice V E} {P : Type*} [Fintype P]
    {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) {β : P → ℂ} {β₀ : ℝ}
    (hβ₀ : 0 < β₀) {η : Type*} {ψ : η → ConfigL2 E κ} {lam p : η → ℝ} {z : ℝ}
    (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z) (g : V → G) :
    0 ≤ loopPartition b Λ β₀ ψ lam g := by
  obtain ⟨J, hJ⟩ := hb.exists_waveIso (V := V) (E := E) hinj Λ
  exact h.thermal.twistedPartition_nonneg (hb.hasModulus hJ β plaq hT ha) h.complete
    (fun k ↦ Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e) (hb.ev_nonneg_of_isColourBasis hT _))
    (isSelfAdjoint_sum _ fun _ _ ↦ hb.isSelfAdjoint_magneticOperator _ _) hβ₀
    fun x hx ↦ hb.gauge_mem_posCone hJ g hx

/-- **Comparison of `Z(g)` at two magnetic couplings.** For every gauge transformation `g`, with
`H_β = Σ_e a_e E_e² + Σ_p (β_p tr U_p + h.c.)`, `Z_β(g) = Tr (e^{-β₀ H_β} Γ(g))` and
`M = Σ_p 2 |β'_p - β_p| N`,

`e^{-β₀ M} Z_{β'}(g) ≤ Z_β(g)`

for all `β`, `β'` of any phases. -/
theorem IsPureThermal.exp_mul_loopPartition_le [DecidableEq ι]
    {hb : IsLinkBasis μ hD hU T b ev o c}
    (hinj : Function.Injective D) (hT : IsColourBasis T) {Λ : Lattice V E} {P : Type*} [Fintype P]
    {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) {β β' : P → ℂ} {β₀ : ℝ}
    (hβ₀ : 0 < β₀) {η η' : Type*} {ψ : η → ConfigL2 E κ} {ψ' : η' → ConfigL2 E κ}
    {lam p : η → ℝ} {lam' p' : η' → ℝ} {z z' : ℝ}
    (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z)
    (h' : IsPureThermal hb Λ plaq a β' β₀ ψ' lam' p' z') (g : V → G) :
    (Real.exp (-(β₀ * magneticBound (n := n) (β' - β))) : ℂ) * loopPartition b Λ β₀ ψ' lam' g ≤
      loopPartition b Λ β₀ ψ lam g := by
  obtain ⟨J, hJ⟩ := hb.exists_waveIso (V := V) (E := E) hinj Λ
  exact h.thermal.exp_mul_twistedPartition_le (hb.hasModulus hJ β plaq hT ha)
    (hb.hasModulus hJ β' plaq hT ha) (fun x hx ↦ hb.magnetic_mem_posCone hJ β plaq β' hx)
    h'.thermal h.complete h'.complete
    (fun k ↦ Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e) (hb.ev_nonneg_of_isColourBasis hT _))
    (isSelfAdjoint_sum _ fun _ _ ↦ hb.isSelfAdjoint_magneticOperator _ _)
    (isSelfAdjoint_sum _ fun _ _ ↦ hb.isSelfAdjoint_magneticOperator _ _) hβ₀
    fun x hx ↦ hb.gauge_mem_posCone hJ g hx

/-- **Comparison of `Z(g)` with that of the electric energy**: with `H_E = Σ_e a_e E_e²`,
`Z_E(g) = Tr (e^{-β₀ H_E} Γ(g))`, `H = H_E + Σ_p (β_p tr U_p + h.c.)` and `M = Σ_p 2 |β_p| N`,

`e^{-β₀ M} Z_E(g) ≤ Z(g) ≤ e^{β₀ M} Z_E(g)`

for every gauge transformation `g`, couplings `β_p` of any phases and every temperature `1/β₀`. All
numbers are real by `LGT.YangMills.IsPureThermal.loopPartition_nonneg`. -/
theorem IsPureThermal.re_loopPartition_mem_Icc [DecidableEq ι]
    {hb : IsLinkBasis μ hD hU T b ev o c}
    (hinj : Function.Injective D) (hT : IsColourBasis T) {Λ : Lattice V E} {P : Type*} [Fintype P]
    {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) {β : P → ℂ} {β₀ : ℝ}
    (hβ₀ : 0 < β₀) {η η' : Type*} {ψ : η → ConfigL2 E κ} {ψ' : η' → ConfigL2 E κ}
    {lam p : η → ℝ} {lam' p' : η' → ℝ} {z z' : ℝ}
    (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z)
    (h' : IsPureThermal hb Λ plaq a 0 β₀ ψ' lam' p' z') (g : V → G) :
    (loopPartition b Λ β₀ ψ lam g).re ∈
      Set.Icc (Real.exp (-(β₀ * magneticBound (n := n) β)) * (loopPartition b Λ β₀ ψ' lam' g).re)
        (Real.exp (β₀ * magneticBound (n := n) β) * (loopPartition b Λ β₀ ψ' lam' g).re) := by
  have hM : magneticBound (n := n) (0 - β) = magneticBound (n := n) β := by
    simp [magneticBound]
  constructor
  · have h1 := (Complex.le_def.1 (h.exp_mul_loopPartition_le hinj hT ha hβ₀ h' g)).1
    rwa [hM, Complex.re_ofReal_mul] at h1
  · have h1 := (Complex.le_def.1 (h'.exp_mul_loopPartition_le hinj hT ha hβ₀ h g)).1
    rw [sub_zero, Complex.re_ofReal_mul] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (β₀ * magneticBound (n := n) β)).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h3

end YangMills

end LGT

end
