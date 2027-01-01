/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PhysicalHamiltonian
import LGTLean.Models.YangMills.PositiveWaves
import LGTLean.Net.PositiveGroundState
import LGTLean.Realization.CompactLinkGap

/-!
# The vacuum of a Yang–Mills theory at every coupling

On a finite lattice the ground state of the pure Yang–Mills Hamiltonian

  `H = Σ_e a_e E_e² + V` on `L²(G^E)`, `a_e > 0`,

is unique, a strictly positive function and gauge invariant, at every coupling
(`LGT.YangMills.exists_isPositiveVacuum`). Here `G` is a compact group with a faithful unitary
representation and a gap of the electric energy of a link (`LGT.RepFunctions.HasLinkGap`), for
example a compact connected group, and `V` is the magnetic term or the multiplication by any other
real function of the configuration that is given by an algebraic operator
(`LGT.YangMills.IsPotential`): every real polynomial in the matrix entries of the link variables and
of their conjugates (`LGT.YangMills.exists_isPotential`), so also other lattice actions than
Wilson's.

* If a space `L` of states is preserved by both terms and contains the constant function, then `H`
  has on `L` the same ground state, the same least energy `E₀` and at least the same gap
  (`LGT.YangMills.IsPositiveVacuum.isGappedOperator`). This applies to the gauge-invariant states if
  `V` is gauge invariant.
* `Ω` is invariant under every symmetry of `H` that preserves positivity
  (`LGT.YangMills.IsPositiveVacuum.apply_eq_self`), in particular under the gauge transformations
  (`LGT.YangMills.IsPositiveVacuum.gauge`).
* For the magnetic term these statements are collected in
  `LGT.YangMills.exists_isPositiveVacuum_couplingHamiltonian`, and for a compact connected group in
  `LGT.YangMills.exists_isPositiveVacuum_of_connected`.
* For the Kogut–Susskind Hamiltonian, `LGT.YangMills.exists_hasMassGap` puts this in the form of
  `LGT.YangMills.HasMassGap`, for every `g² > 0`, with a `Δ` that depends on the lattice.

*Proof.* The diamagnetic inequality `LGT.YangMills.exists_diamagnetic` for the electric energy, and
the theorem of Perron and Frobenius in the form of
`ManyBody.IsCompactResolvent.exists_pos_ground`. Only the constants are orthogonal to the range of
the electric energy, because of the link gap.

**What is not proved.** The gap `Δ > 0` between `E₀` and the rest of the spectrum is that of an
operator with a compact resolvent. It depends on the lattice and on the couplings, no lower bound is
given, and it is not uniform in the volume. **This is not a proof of the mass gap**, neither of the
infinite lattice nor of the continuum. For gaps that are uniform in the lattice at strong coupling
see `LGTLean/Models/YangMills/MassGapSpectrum.lean`.

**Where the argument stops.** With static charges, other matter or fermions the states have several
components, gauge transformations and hopping terms need not preserve positivity, and the ground
state can be degenerate. For a group with several components the electric energy can vanish on
functions that are not constant; then there is no link gap, and with `V = 0` the ground state is not
unique. A continuous function that is not given by an algebraic operator is not covered.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct InnerProductSpace ComplexOrder

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [Fintype E]

/-! ### Potentials -/

/-- **The operator `W` multiplies the wave functions by the real function `v`** of the
configuration. -/
def IsPotential (W : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)))
    (v : (E → G) → ℝ) : Prop :=
  ∀ ψ u, wave (W ψ) u = v u * wave ψ u

theorem IsPotential.wave_pureVacuum
    {W : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))} {v : (E → G) → ℝ}
    (hW : IsPotential W v) (u : E → G) : wave (W (pureVacuum D V E)) u = v u := by
  rw [hW, YangMills.wave_pureVacuum, mul_one]

section Magnetic

variable [DecidableEq V] [DecidableEq E] {Λ : Lattice V E} {P : Type*} [Fintype P] (β : P → ℂ)
  (plaq : P → Σ x : V, Λ.Path x x)

/-- **The magnetic term is a potential**, for arbitrary coefficients. -/
theorem isPotential_magnetic (hU : ∀ g, D g ∈ unitaryGroup n ℂ) :
    IsPotential (magnetic Λ (noMatter V D) β plaq) fun u ↦ (magneticValue D β plaq u).re :=
  fun ψ u ↦ by
    rw [wave_magnetic]
    congr 1
    have h := (Complex.le_def.1 (magneticValue_mem (hU := hU) β plaq u).1).2
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.zero_im] at h
    exact Complex.ext (Complex.ofReal_re _).symm (h.symm.trans (Complex.ofReal_im _).symm)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The magnetic term is a gauge-invariant function. -/
theorem magneticValue_gauge (h : V → G) (u : E → G) :
    magneticValue D β plaq (fun e ↦ (h (Λ.src e))⁻¹ * u e * h (Λ.dst e)) =
      magneticValue D β plaq u := by
  have h1 : (fun e ↦ (h (Λ.src e))⁻¹ * u e * h (Λ.dst e)) =
      GroupElement.gaugeAct (Λ := Λ) h⁻¹ u := by
    funext e
    rw [GroupElement.gaugeAct, Pi.inv_apply, Pi.inv_apply, inv_inv]
  have h2 : ∀ {x : V} (p : Λ.Path x x),
      (D (p.holonomy (GroupElement.gaugeAct (Λ := Λ) h⁻¹ u))).trace = (D (p.holonomy u)).trace :=
    fun p ↦ by
      rw [GroupElement.holonomy_gaugeAct, map_mul, trace_mul_comm, ← map_mul, ← mul_assoc,
        inv_mul_cancel, one_mul]
  rw [h1]
  simp only [magneticValue, h2]

end Magnetic

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

section Algebraic

variable (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

include hD hU in
/-- A state is determined by its wave function. -/
theorem wave_injective : Function.Injective
    (wave : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D) → (E → G) → ℂ) := fun ψ φ h ↦ by
  classical
  let _ : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haarMeasure ⊤
  have h1 : ∀ u, wave (ψ - φ) u = 0 := fun u ↦ by
    rw [wave, map_sub, sub_eq_zero]
    exact congrFun h u
  refine sub_eq_zero.1 ((latticeInner_self_eq_zero (noMatterBasis V) μ hD hU).1 ?_)
  rw [latticeInner_eq_wave]
  simp [h1]

variable (Λ : Lattice V E)

include hD hU Λ in
/-- **Every real polynomial in the matrix entries of the link variables and of their conjugates is a
potential.** -/
theorem exists_isPotential {v : (E → G) → ℝ} (hv : IsRegular D fun u ↦ (v u : ℂ)) :
    ∃ W : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)), IsPotential W v := by
  classical
  have h1 : ∀ ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D),
      ∃ φ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D), ∀ u, wave φ u = v u * wave ψ u :=
    fun ψ ↦ by
      obtain ⟨x, hx⟩ := (IsRegular.of_value ψ).bilin hv
        ((LinearMap.mul ℂ ℂ).comp (scalar V))
      obtain ⟨f, hf, -⟩ := exists_wave_eq (V := V) Λ (F := fun u ↦ v u * wave ψ u)
        ⟨x, fun u ↦ (hx u).trans (by simp [wave_eq, mul_comm])⟩
      exact ⟨f, hf⟩
  choose W hW using h1
  have hinj := wave_injective (V := V) (E := E) hD hU
  refine ⟨
    { toFun := W
      map_add' := fun ψ φ ↦ hinj (funext fun u ↦ ?_)
      map_smul' := fun c ψ ↦ hinj (funext fun u ↦ ?_) }, hW⟩
  · have h2 : ∀ ψ φ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D),
        wave (ψ + φ) u = wave ψ u + wave φ u := fun _ _ ↦ map_add _ _ _
    rw [hW, h2, h2, hW, hW, mul_add]
  · have h2 : ∀ ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D),
        wave (c • ψ) u = c * wave ψ u := fun _ ↦ map_smul _ _ _
    rw [hW, h2, RingHom.id_apply, h2, hW, mul_left_comm]

end Algebraic

variable {W : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))} {v : (E → G) → ℝ}

/-- A potential is a bounded function. -/
theorem IsPotential.exists_bound (hD : Continuous D) (hW : IsPotential W v) :
    ∃ K, ∀ u, |v u| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_wave hD (W (pureVacuum D V E))).continuousOn
  refine ⟨K, fun u ↦ ?_⟩
  have h := hK u (Set.mem_univ u)
  rwa [hW.wave_pureVacuum, Complex.norm_real] at h

/-- A gauge-invariant potential preserves the gauge-invariant states. -/
theorem IsPotential.mem_physical [DecidableEq V] [DecidableEq E] {Λ : Lattice V E}
    (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hW : IsPotential W v)
    (hv : ∀ (h : V → G) u, v (fun e ↦ (h (Λ.src e))⁻¹ * u e * h (Λ.dst e)) = v u)
    {ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hψ : ψ ∈ (system Λ (noMatter V D)).physical) : W ψ ∈ (system Λ (noMatter V D)).physical := by
  rw [GaugeSystem.mem_physical_iff] at hψ ⊢
  refine fun g ↦ wave_injective (V := V) (E := E) hD hU (funext fun u ↦ ?_)
  rw [wave_gauge, hW, hW, ← wave_gauge, hψ, hv]

/-! ### The wave functions -/

variable [MeasurableSpace G] [BorelSpace G]

section Waves

variable {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}

/-- The inner product of two wave functions. -/
theorem inner_waveLp_eq_latticeInner [DecidableEq V]
    (ψ φ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ⟪waveLp V E μ hD ψ, waveLp V E μ hD φ⟫_ℂ = latticeInner (noMatterBasis V) μ ψ φ := by
  rw [latticeInner_eq_wave, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_waveLp hD ψ, coeFn_waveLp hD φ] with u h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]
  rfl

theorem waveLp_pureVacuum :
    waveLp V E μ hD (pureVacuum D V E) =ᵐ[Measure.pi fun _ : E ↦ μ] fun _ ↦ 1 := by
  filter_upwards [coeFn_waveLp hD (pureVacuum D V E)] with u h
  rw [h, wave_pureVacuum]

theorem IsPotential.coeFn_waveLp (hW : IsPotential W v)
    (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ∀ᵐ u ∂Measure.pi fun _ : E ↦ μ,
      waveLp V E μ hD (W ψ) u = v u * waveLp V E μ hD ψ u := by
  filter_upwards [YangMills.coeFn_waveLp hD ψ, YangMills.coeFn_waveLp hD (W ψ)] with u h1 h2
  rw [h1, h2, hW]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [IsProbabilityMeasure μ] in
/-- A potential is symmetric. -/
theorem IsPotential.latticeInner_comm [DecidableEq V] (hW : IsPotential W v)
    (ψ φ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    latticeInner (noMatterBasis V) μ (W ψ) φ = latticeInner (noMatterBasis V) μ ψ (W φ) := by
  rw [latticeInner_eq_wave, latticeInner_eq_wave]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only [hW ψ u, hW φ u, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

theorem norm_waveLp_le {K : ℝ} (hW : IsPotential W v) (hK : ∀ u, |v u| ≤ K)
    (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ‖waveLp V E μ hD (W ψ)‖ ≤ K * ‖waveLp V E μ hD ψ‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hW.coeFn_waveLp (hD := hD) ψ] with u h
  rw [h, norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hK u) (norm_nonneg _)

/-- The components of a square-integrable function with values in the states without matter. -/
private def scalarIsometry [DecidableEq V] : EuclideanSpace ℂ (V → Unit) →ₗᵢ[ℂ] ℂ where
  toLinearMap := (EuclideanSpace.proj fun _ ↦ () : EuclideanSpace ℂ (V → Unit) →L[ℂ] ℂ)
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, Fintype.sum_unique, Real.sqrt_sq (norm_nonneg _)]
    rfl

/-- The functions with values in the states without matter as scalar functions. -/
private def scalarL2 [DecidableEq V] (μ : Measure G) [IsProbabilityMeasure μ] :
    L2State E (fun _ : V ↦ Unit) μ →ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) where
  toLinearMap := ((scalarIsometry (V := V)).toContinuousLinearMap.compLpL 2
    (Measure.pi fun _ : E ↦ μ)).toLinearMap
  norm_map' f := by
    have h := ContinuousLinearMap.coeFn_compLpL (p := 2)
      (scalarIsometry (V := V)).toContinuousLinearMap f
    refine le_antisymm (Lp.norm_le_norm_of_ae_le ?_) (Lp.norm_le_norm_of_ae_le ?_)
    · filter_upwards [h] with u hu
      exact (congrArg norm hu).trans_le ((scalarIsometry (V := V)).norm_map _).le
    · filter_upwards [h] with u hu
      exact ((scalarIsometry (V := V)).norm_map _).ge.trans_eq (congrArg norm hu).symm

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
private theorem coeFn_scalarL2 [DecidableEq V] (f : L2State E (fun _ : V ↦ Unit) μ) :
    scalarL2 μ f =ᵐ[Measure.pi fun _ : E ↦ μ] fun u ↦ f u fun _ ↦ () :=
  ContinuousLinearMap.coeFn_compLpL (p := 2) (scalarIsometry (V := V)).toContinuousLinearMap f

private theorem scalarL2_stateL2 [DecidableEq V]
    (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    scalarL2 μ (stateL2 (noMatterBasis V) μ hD ψ) = waveLp V E μ hD ψ := Lp.ext <| by
  filter_upwards [coeFn_scalarL2 (stateL2 (noMatterBasis V) μ hD ψ),
    stateL2_ae (noMatterBasis V) μ hD ψ, coeFn_waveLp hD ψ] with u h1 h2 h3
  rw [h1, h2, h3, wave_eq]
  rfl

/-- The wave functions of the algebraic states are dense in `L²(G^E)`, for a faithful
representation. -/
theorem IsLinkBasis.denseRange_waveLp {hU : ∀ g, D g ∈ unitaryGroup n ℂ} {ι : Type*} [Fintype ι]
    {T : ι → lieAlgebra D} {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hinj : Function.Injective D) (Λ : Lattice V E) :
    DenseRange (waveLp V E μ hD) := by
  obtain ⟨J, hJ⟩ := hb.exists_waveIso hinj Λ
  have h1 := J.surjective.denseRange.comp (denseRange_toL2 (configBasis b V E)) J.continuous
  rwa [show J ∘ toL2 (configBasis b V E) = waveLp V E μ hD from funext hJ] at h1

end Waves

/-! ### The Hamiltonian with a potential -/

variable [DecidableEq V] [DecidableEq E] {Λ : Lattice V E} {ι : Type*} [Fintype ι]
  {T : ι → lieAlgebra D} {a : E → ℝ}

/-- **The Hamiltonian `Σ_e a_e E_e² + V` of the pure theory with a potential.** For the magnetic
term it is `LGT.YangMills.couplingHamiltonian`. -/
abbrev potentialHamiltonian (Λ : Lattice V E) (T : ι → lieAlgebra D) (a : E → ℝ)
    (W : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) :
    Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  (system Λ (noMatter V D)).electric (fun e ↦ (a e : ℂ) • casimir T) + W

omit [Fintype V] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
/-- The constant function has no electric energy. -/
theorem electric_pureVacuum (a : E → ℝ) :
    (system Λ (noMatter V D)).electric (fun e ↦ (a e : ℂ) • casimir T) (pureVacuum D V E) = 0 := by
  have h1 : casimir T (1 : Space D) = 0 := by simpa using casimir_algebraMap T (1 : ℂ)
  have he : ∀ e, (system Λ (noMatter V D)).linkEmb e ((a e : ℂ) • casimir T) (pureVacuum D V E) =
      (0 : ℂ) • pureVacuum D V E := fun e ↦
    GaugeSystem.tensor_linkEmb_tprod_of_eq_smul _ _ _ e _ _ _
      (by rw [LinearMap.smul_apply, h1, smul_zero, zero_smul])
  simp only [GaugeSystem.electric, LinearMap.sum_apply, he, zero_smul, Finset.sum_const_zero]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
/-- The electric energy commutes with the gauge transformations. -/
theorem electric_gauge [DecidableEq ι] (hT : IsColourBasis T) (a : E → ℝ) (g : V → G)
    (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    (system Λ (noMatter V D)).electric (fun e ↦ (a e : ℂ) • casimir T)
        (((system Λ (noMatter V D)).gauge g : Module.End ℂ _) ψ) =
      ((system Λ (noMatter V D)).gauge g : Module.End ℂ _)
        ((system Λ (noMatter V D)).electric (fun e ↦ (a e : ℂ) • casimir T) ψ) := by
  rw [GaugeSystem.electric, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h := (system Λ (noMatter V D)).conj_gauge_linkEmb_of_mem_invariants g e
    (Subalgebra.smul_mem _ (casimir_mem_invariants hT) (a e : ℂ))
  rw [conjAlgEquiv_apply, Units.mul_inv_eq_iff_eq_mul] at h
  exact (LinearMap.congr_fun h ψ).symm

variable (μ : Measure G) [IsProbabilityMeasure μ] (hD : Continuous D)

/-- **`Ω` is the ground state of `H`, unique and a strictly positive function**, with the energy
`E₀`, and the rest of the spectrum is in `[E₀ + Δ, ∞)`, `Δ > 0`. The operator is the self-adjoint
closure of `H` in `L²(G^E)`. Nothing is said about the size of `Δ`. -/
structure IsPositiveVacuum (H : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)))
    (E₀ Δ : ℝ) (Ω : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) : Prop where
  isGappedOperator_waveLp : IsGappedOperator (operatorOn (waveLp V E μ hD) H).closure E₀ Δ
  norm_eq_one : ‖Ω‖ = 1
  pos : ∀ᵐ u ∂Measure.pi fun _ : E ↦ μ, 0 < Ω u
  mem_graph_iff : ∀ x, (x, (E₀ : ℂ) • x) ∈ (operatorOn (waveLp V E μ hD) H).closure.graph ↔
    x ∈ Submodule.span ℂ {Ω}

variable {μ} [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [DecidableEq ι] {hD}
  (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hinj : Function.Injective D) (hT : IsColourBasis T) {c : ℝ}
  (hc : HasLinkGap T c) (ha : ∀ e, 0 < a e) (hW : IsPotential W v)

include hU hT hc ha hW

/-- The Hamiltonian has a compact resolvent on a space of states that is preserved by both terms. -/
theorem exists_isCompactResolvent_potentialHamiltonian
    {L : Submodule ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hEL : ∀ ψ ∈ L, (system Λ (noMatter V D)).electric (fun e ↦ (a e : ℂ) • casimir T) ψ ∈ L)
    (hWL : ∀ ψ ∈ L, W ψ ∈ L) :
    ∃ s R, IsCompactResolvent (M := L) (toStateSpace (noMatterBasis V) μ hD L)
      ((potentialHamiltonian Λ T a W).restrict fun ψ hψ ↦ L.add_mem (hEL ψ hψ) (hWL ψ hψ)) s R := by
  obtain ⟨κ, b, ev, o, hb⟩ := exists_isLinkBasis μ hD hU hT hc
  obtain ⟨K, hK⟩ := hW.exists_bound hD
  have hn : ∀ x, ‖waveLp V E μ hD x‖ = ‖stateL2 (noMatterBasis V) μ hD x‖ := fun x ↦ by
    rw [← scalarL2_stateL2, LinearIsometry.norm_map]
  have hbound : ∀ x, ‖stateL2 (noMatterBasis V) μ hD (W x)‖ ≤
      K * ‖stateL2 (noMatterBasis V) μ hD x‖ := fun x ↦ by
    rw [← hn, ← hn]
    exact norm_waveLp_le hW hK x
  exact exists_isCompactResolvent_restrict (b := productBasis (noMatterBasis V) fun _ : E ↦ b)
    (fun x y ↦ by
      rw [inner_toStateSpace, latticeInner_eq_basisInner (noMatterBasis V) μ hD hU hb.haarInner_eq])
    (denseRange_toStateSpace (noMatterBasis V) μ hD L)
    (electric_link_productBasis (noMatterBasis V) Λ (noMatter V D) hb.casimir_eq a)
    (finite_sum_mul_le (hb.ev_nonneg_of_isColourBasis hT) hb.finite ha)
    (fun x y ↦ by
      rw [← latticeInner_eq_basisInner (noMatterBasis V) μ hD hU hb.haarInner_eq,
        ← latticeInner_eq_basisInner (noMatterBasis V) μ hD hU hb.haarInner_eq,
        hW.latticeInner_comm])
    hEL hWL (C := K) fun x ↦ hbound x

include hinj

/-- The Hamiltonian has a compact resolvent on `L²(G^E)`. -/
theorem exists_isCompactResolvent_waveLp :
    ∃ s R, IsCompactResolvent (waveLp V E μ hD) (potentialHamiltonian Λ T a W) s R := by
  classical
  obtain ⟨κ, b, ev, o, hb⟩ := exists_isLinkBasis μ hD hU hT hc
  obtain ⟨K, hK⟩ := hW.exists_bound hD
  have hdense := hb.denseRange_waveLp hinj Λ
  refine exists_isCompactResolvent (productBasis (noMatterBasis V) fun _ : E ↦ b) ?_ hdense
    (electric_link_productBasis (noMatterBasis V) Λ (noMatter V D) hb.casimir_eq a)
    (finite_sum_mul_le (hb.ev_nonneg_of_isColourBasis hT) hb.finite ha)
    (fun x y ↦ by
      rw [inner_waveLp_eq_latticeInner, inner_waveLp_eq_latticeInner, hW.latticeInner_comm])
    (norm_waveLp_le hW hK)
  rw [orthonormal_iff_ite]
  intro k l
  rw [Function.comp_apply, Function.comp_apply, inner_waveLp_eq_latticeInner,
    latticeInner_eq_basisInner (noMatterBasis V) μ hD hU hb.haarInner_eq, basisInner_basis_left,
    Module.Basis.repr_self, Finsupp.single_apply]
  simp only [eq_comm]

omit hW in
/-- **Among the indicator functions only the constants are orthogonal to the range of the electric
energy**, because of the link gap. -/
private theorem measure_eq_zero_or_of_inner_electric {S : Set (E → G)} (hS : MeasurableSet S)
    (h : ∀ ψ, ⟪indicatorL2 (Measure.pi fun _ : E ↦ μ) hS, waveLp V E μ hD
      ((system Λ (noMatter V D)).electric (fun e ↦ (a e : ℂ) • casimir T) ψ)⟫_ℂ = 0) :
    (Measure.pi fun _ : E ↦ μ) S = 0 ∨ (Measure.pi fun _ : E ↦ μ) Sᶜ = 0 := by
  classical
  obtain ⟨κ, b, ev, o, hb⟩ := exists_isLinkBasis μ hD hU hT hc
  have hdense := hb.denseRange_waveLp hinj Λ
  set A := (system Λ (noMatter V D)).electric (fun e ↦ (a e : ℂ) • casimir T) with hA
  set ρ := Measure.pi fun _ : E ↦ μ with hρ
  set χ := indicatorL2 ρ hS with hχ
  set e₀ := waveLp V E μ hD (pureVacuum D V E) with he₀
  set m : ℂ := star ⟪χ, e₀⟫_ℂ with hm
  have hev0 : ∀ k, ev k = 0 → ∃ r, b k = algebraMap ℂ _ r := fun k hk ↦ by
    have h1 : k = o := by
      by_contra h1
      linarith [hb.le_ev k h1, hc.pos]
    exact h1 ▸ hb.vacuum
  have hev1 := hb.ev_nonneg_of_isColourBasis hT
  have hee : ⟪e₀, e₀⟫_ℂ = 1 := by
    rw [L2.inner_def]
    refine (integral_congr_ae (g := fun _ ↦ (1 : ℂ)) ?_).trans (by simp)
    filter_upwards [waveLp_pureVacuum (V := V) (μ := μ) (hD := hD)] with u h1
    rw [h1]
    simp
  have hAB := electric_link_productBasis (noMatterBasis V) Λ (noMatter V D) hb.casimir_eq a
  have hAsymm := isAdjoint_of_eigenbasis _ hAB
  have hA0 : A (pureVacuum D V E) = 0 := electric_pureVacuum a
  -- `1_S - m` is orthogonal to all states
  have key : ∀ ψ, ⟪χ - m • e₀, waveLp V E μ hD ψ⟫_ℂ = 0 := fun ψ ↦ by
    suffices h1 : (innerSL ℂ (χ - m • e₀)).toLinearMap ∘ₗ waveLp V E μ hD = 0 from
      LinearMap.congr_fun h1 ψ
    refine (productBasis (noMatterBasis V) fun _ : E ↦ b).ext fun p ↦ ?_
    change ⟪χ - m • e₀, waveLp V E μ hD _⟫_ℂ = 0
    have hmc : (starRingEnd ℂ) m = ⟪χ, e₀⟫_ℂ := star_star _
    by_cases hp : ∑ e, a e * ev (p.2 e) = 0
    · have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
        mul_nonneg (ha e).le (hev1 _)).1 hp
      obtain ⟨r, hr⟩ := exists_productBasis_eq_smul_pureVacuum (D := D) (V := V) hev0 (p := p)
        fun e ↦ (mul_eq_zero.1 (h1 e (Finset.mem_univ e))).resolve_left (ha e).ne'
      rw [hr, map_smul, inner_smul_right, inner_sub_left, inner_smul_left, hee, hmc, mul_one,
        sub_self, mul_zero]
    · have h1 := h (productBasis (noMatterBasis V) (fun _ : E ↦ b) p)
      have h2 : ⟪e₀, waveLp V E μ hD (A (productBasis (noMatterBasis V) (fun _ : E ↦ b) p))⟫_ℂ =
          0 := by
        rw [he₀, inner_waveLp_eq_latticeInner,
          latticeInner_eq_basisInner (noMatterBasis V) μ hD hU hb.haarInner_eq, ← hAsymm, hA0,
          map_zero, LinearMap.zero_apply]
      have hp' : ((∑ e, a e * ev (p.2 e) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp
      rw [hAB, map_smul, inner_smul_right] at h1 h2
      rw [inner_sub_left, inner_smul_left, (mul_eq_zero.1 h1).resolve_left hp',
        (mul_eq_zero.1 h2).resolve_left hp', mul_zero, sub_zero]
  have hzero : χ = m • e₀ := sub_eq_zero.1 <| by
    refine hdense.eq_zero_of_inner_left ℂ fun ψ ↦ ?_
    exact key ψ
  have hconst : ∀ᵐ u ∂ρ, S.indicator (fun _ ↦ (1 : ℂ)) u = m := by
    have h1 : χ =ᵐ[ρ] S.indicator fun _ ↦ (1 : ℂ) := indicatorConstLp_coeFn
    filter_upwards [h1, waveLp_pureVacuum (V := V) (μ := μ) (hD := hD), Lp.coeFn_smul m e₀]
      with u h2 h3 h4
    rw [← h2, hzero, h4, Pi.smul_apply, he₀, h3, smul_eq_mul, mul_one]
  by_cases hm0 : m = 0
  · refine .inl (measure_mono_null ?_ (ae_iff.1 hconst))
    intro u hu h1
    rw [Set.indicator_of_mem hu, hm0] at h1
    exact one_ne_zero h1
  · refine .inr (measure_mono_null ?_ (ae_iff.1 hconst))
    intro u hu h1
    rw [Set.indicator_of_notMem hu] at h1
    exact hm0 h1.symm

/-- **The vacuum of a Yang–Mills theory at every coupling.** On a finite lattice let
`H = Σ_e a_e E_e² + V` with `a_e > 0` and a real potential `V`, for a compact group with a faithful
unitary representation and a link gap. Then the self-adjoint operator `H` on `L²(G^E)` has a unique
ground state, which is a strictly positive function, and a gap `Δ > 0` above it. The gap depends on
the lattice and on `H`; no lower bound is given. -/
theorem exists_isPositiveVacuum :
    ∃ E₀ Δ Ω, IsPositiveVacuum μ hD (potentialHamiltonian Λ T a W) E₀ Δ Ω := by
  classical
  obtain ⟨s, R, h⟩ := exists_isCompactResolvent_waveLp (Λ := Λ) (μ := μ) (hD := hD) hU hinj hT hc ha
    hW
  obtain ⟨K, hK⟩ := hW.exists_bound hD
  set A := (system Λ (noMatter V D)).electric (fun e ↦ (a e : ℂ) • casimir T) with hA
  have hdia : IsDiamagnetic (.refl ℂ _) (waveLp V E μ hD) A := fun ψ ε hε ↦ by
    obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
    obtain ⟨f, hf, -, hf2, hf3⟩ := exists_diamagnetic (Λ := Λ) μ hU T' hTh (P := Empty)
      (fun p ↦ p.elim) (fun p ↦ p.elim) hD (fun e ↦ (ha e).le) ψ hε
    have h1 : couplingHamiltonian Λ (noMatter V D) T' a (fun p : Empty ↦ p.elim)
        (fun p ↦ p.elim) = A := by
      rw [couplingHamiltonian, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        casimir_eq_casimir hT hT']
    have hn : ∀ x, ‖waveLp V E μ hD x‖ ^ 2 = (latticeInner (noMatterBasis V) μ x x).re :=
      fun x ↦ by
        rw [← inner_waveLp_eq_latticeInner (hD := hD)]
        exact (inner_self_eq_norm_sq (𝕜 := ℂ) (waveLp V E μ hD x)).symm
    rw [h1] at hf3
    refine ⟨f, dominated_iff.2 ⟨?_, mem_posCone_iff.2 ?_⟩, by rw [hn, hn]; exact hf2, by
      rw [inner_waveLp_eq_latticeInner, inner_waveLp_eq_latticeInner]; exact hf3⟩
    · filter_upwards [coeFn_waveLp hD ψ, coeFn_waveLp hD f] with u h2 h3
      obtain ⟨r, hr, hr'⟩ := hf u
      change ‖waveLp V E μ hD ψ u‖ ≤ (waveLp V E μ hD f u).re
      rwa [h2, h3, hr', Complex.ofReal_re]
    · filter_upwards [coeFn_waveLp hD f] with u h3
      obtain ⟨r, hr, hr'⟩ := hf u
      change 0 ≤ waveLp V E μ hD f u
      rw [h3, hr']
      exact Complex.zero_le_real.2 ((norm_nonneg _).trans hr)
  have hpot := fun ψ ↦ hW.coeFn_waveLp (μ := μ) (hD := hD) ψ
  have hA0 : A (pureVacuum D V E) = 0 := electric_pureVacuum a
  obtain ⟨E₀, Δ, Ω, h1, h2, h3, h4⟩ := h.exists_pos_ground (I := .refl ℂ _) (A := A) (v := v)
    (K := K) (x₀ := pureVacuum D V E) (hdia.add hpot hK) hK (fun ψ ↦ by
      have h1 : waveLp V E μ hD (potentialHamiltonian Λ T a W ψ) =
        waveLp V E μ hD (A ψ) + waveLp V E μ hD (W ψ) := map_add _ _ _
      filter_upwards [hpot ψ, Lp.coeFn_add (waveLp V E μ hD (A ψ)) (waveLp V E μ hD (W ψ))]
        with u h2 h3
      change waveLp V E μ hD (potentialHamiltonian Λ T a W ψ) u =
        waveLp V E μ hD (A ψ) u + v u * waveLp V E μ hD ψ u
      rw [h1, h3, Pi.add_apply, h2])
    (waveLp_pureVacuum (hD := hD)) hA0 fun S hS h1 ↦
      measure_eq_zero_or_of_inner_electric (Λ := Λ) hU hinj hT hc ha hS h1
  exact ⟨E₀, Δ, Ω, h1, h2, h3, h4⟩

namespace IsPositiveVacuum

variable {E₀ Δ : ℝ} {Ω : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
  (hΩ : IsPositiveVacuum μ hD (potentialHamiltonian Λ T a W) E₀ Δ Ω)

include hΩ

/-- **The ground state on an invariant space of states.** Let both terms of the Hamiltonian preserve
a space `L` of states that contains the constant function. Then the self-adjoint Hamiltonian on the
closure of `L` has the simple lowest eigenvalue `E₀` of `H` on all states, with at least the same
gap, and `Ω` is its ground state. -/
theorem isGappedOperator {L : Submodule ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hEL : ∀ ψ ∈ L, (system Λ (noMatter V D)).electric (fun e ↦ (a e : ℂ) • casimir T) ψ ∈ L)
    (hWL : ∀ ψ ∈ L, W ψ ∈ L) (hvac : pureVacuum D V E ∈ L) :
    IsGappedOperator (closedOperator (noMatterBasis V) μ hD (potentialHamiltonian Λ T a W)
      fun ψ hψ ↦ L.add_mem (hEL ψ hψ) (hWL ψ hψ)) E₀ Δ ∧
    ∃ ω : StateSpace (noMatterBasis V) μ hD L,
      (∀ᵐ u ∂Measure.pi fun _ : E ↦ μ, (ω : L2State E (fun _ : V ↦ Unit) μ) u (fun _ ↦ ()) = Ω u) ∧
      ∀ x, (x, (E₀ : ℂ) • x) ∈ (closedOperator (noMatterBasis V) μ hD
        (potentialHamiltonian Λ T a W) fun ψ hψ ↦ L.add_mem (hEL ψ hψ) (hWL ψ hψ)).graph ↔
          x ∈ Submodule.span ℂ {ω} := by
  obtain ⟨s, R, h⟩ := exists_isCompactResolvent_waveLp (Λ := Λ) (μ := μ) (hD := hD) hU hinj hT hc ha
    hW
  obtain ⟨s', R', h'⟩ := exists_isCompactResolvent_potentialHamiltonian (Λ := Λ) (μ := μ) (hD := hD)
    hU hT hc ha hW hEL hWL
  obtain ⟨h1, ω, h2, h3⟩ := h.isGappedOperator_of_mem hΩ.isGappedOperator_waveLp hΩ.norm_eq_one
    hΩ.mem_graph_iff (fun ψ hψ ↦ L.add_mem (hEL ψ hψ) (hWL ψ hψ)) hvac (fun h0 ↦ by
      have h1 : (0 : ℝ) < ∫ u, (Ω u).re ∂Measure.pi fun _ : E ↦ μ := by
        have hint : Integrable (fun u ↦ (Ω u).re) (Measure.pi fun _ : E ↦ μ) :=
          ((Lp.memLp Ω).integrable one_le_two).re
        have hpos : ∀ᵐ u ∂Measure.pi fun _ : E ↦ μ, 0 < (Ω u).re :=
          hΩ.pos.mono fun u hu ↦ (Complex.pos_iff.1 hu).1
        refine (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun u hu ↦ hu.le) hint).2 ?_
        rw [pos_iff_ne_zero]
        intro h2
        obtain ⟨u, h3, h4⟩ := (hpos.and (measure_eq_zero_iff_ae_notMem.1 h2)).exists
        exact h4 h3.ne'
      have h2 : ⟪waveLp V E μ hD (pureVacuum D V E), Ω⟫_ℂ =
          ∫ u, Ω u ∂Measure.pi fun _ : E ↦ μ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [waveLp_pureVacuum (V := V) (μ := μ) (hD := hD)] with u h3
        rw [h3]
        simp
      rw [h2] at h0
      have h3 : ∫ u, (Ω u).re ∂(Measure.pi fun _ : E ↦ μ) =
          (∫ u, Ω u ∂Measure.pi fun _ : E ↦ μ).re :=
        integral_re ((Lp.memLp Ω).integrable one_le_two)
      rw [h3, h0, Complex.zero_re] at h1
      exact lt_irrefl _ h1)
    (W := (scalarL2 μ).comp (Submodule.subtypeₗᵢ _)) (fun ψ ↦ scalarL2_stateL2 ψ.val) h'
  refine ⟨h1, ω, ?_, h3⟩
  rw [← h2]
  exact (coeFn_scalarL2 (ω : L2State E (fun _ : V ↦ Unit) μ)).symm

/-- **The least energy and the next one.** On every space `L` of states that both terms preserve and
that contains the constant function, the infimum of the energies is `E₀`, and the second min–max
value, if there is any, is at least `E₀ + Δ`. -/
theorem minMaxValue_eq {L : Submodule ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hEL : ∀ ψ ∈ L, (system Λ (noMatter V D)).electric (fun e ↦ (a e : ℂ) • casimir T) ψ ∈ L)
    (hWL : ∀ ψ ∈ L, W ψ ∈ L) (hvac : pureVacuum D V E ∈ L) :
    minMaxValue (noMatterBasis V) μ (potentialHamiltonian Λ T a W) L 0 = E₀ ∧
      ((rayleighBounds (noMatterBasis V) μ (potentialHamiltonian Λ T a W) L 1).Nonempty →
        E₀ + Δ ≤ minMaxValue (noMatterBasis V) μ (potentialHamiltonian Λ T a W) L 1) := by
  obtain ⟨s', R', h'⟩ := exists_isCompactResolvent_potentialHamiltonian (Λ := Λ) (μ := μ) (hD := hD)
    hU hT hc ha hW hEL hWL
  have h1 := h'.ritzValue_of_isGappedOperator (injective_toStateSpace (noMatterBasis V) μ hU)
    (hΩ.isGappedOperator hU hinj hT hc ha hW hEL hWL hvac).1
  rwa [ritzValue_toStateSpace, ritzValue_toStateSpace, ritzBounds_toStateSpace] at h1

/-- **The vacuum has every symmetry of the Hamiltonian that preserves positivity**: if an isometry
`U` of `L²(G^E)` acts on the algebraic states as an operator `Γ` that commutes with the
Hamiltonian, and `U Ω` is not negative, then `U Ω = Ω`. -/
theorem apply_eq_self
    {U : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) →ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
    {Γ : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hU' : ∀ ψ, U (waveLp V E μ hD ψ) = waveLp V E μ hD (Γ ψ))
    (hΓ : ∀ ψ, potentialHamiltonian Λ T a W (Γ ψ) = Γ (potentialHamiltonian Λ T a W ψ))
    (hpos : ∀ᵐ u ∂Measure.pi fun _ : E ↦ μ, 0 ≤ U Ω u) : U Ω = Ω := by
  obtain ⟨s, R, h⟩ := exists_isCompactResolvent_waveLp (Λ := Λ) (μ := μ) (hD := hD) hU hinj hT hc ha
    hW
  exact h.apply_eq_self_of_commute (I := .refl ℂ _) hΩ.pos hΩ.mem_graph_iff hU' hΓ
    (mem_posCone_iff.2 hpos)

/-- **The vacuum is gauge invariant**, `Ω(h_{src e}⁻¹ u_e h_{dst e}) = Ω(u)` for almost every
configuration `u`, if the potential is gauge invariant. -/
theorem gauge [μ.IsMulRightInvariant]
    (hv : ∀ (h : V → G) u, v (fun e ↦ (h (Λ.src e))⁻¹ * u e * h (Λ.dst e)) = v u) (g : V → G) :
    CompactGroup.gaugeL2 μ Λ g Ω = Ω :=
  hΩ.apply_eq_self hU hinj hT hc ha hW (U := (CompactGroup.gaugeL2 μ Λ g).toLinearIsometry)
    (fun ψ ↦ (waveLp_gauge g ψ).symm) (fun ψ ↦ by
      rw [LinearMap.add_apply, LinearMap.add_apply, map_add]
      congr 1
      · exact electric_gauge hT a g ψ
      · refine wave_injective (V := V) (E := E) hD hU (funext fun u ↦ ?_)
        rw [hW, wave_gauge, wave_gauge, hW, hv])
    (ae_nonneg_gaugeL2 g (hΩ.pos.mono fun u hu ↦ hu.le))

end IsPositiveVacuum

/-! ### The Kogut–Susskind Hamiltonian -/

section KogutSusskind

variable {P : Type*} [Fintype P] (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x)

omit hW in
/-- **The vacuum of the Yang–Mills Hamiltonian** `Σ_e a_e E_e² + Σ_p (β_p Tr U_p + β̄_p Tr U_p†)`,
`a_e > 0`, **is unique, strictly positive and gauge invariant at every coupling**, for a compact
group with a faithful unitary representation and a link gap. The Hamiltonian on the gauge-invariant
states has the same least energy `E₀`, and a gap of at least the same `Δ`. The number `Δ > 0`
depends on the lattice and on the couplings, and no lower bound is given: this is not a mass gap
in the sense of large lattices. -/
theorem exists_isPositiveVacuum_couplingHamiltonian [μ.IsMulRightInvariant] :
    ∃ E₀ Δ Ω, IsPositiveVacuum μ hD (couplingHamiltonian Λ (noMatter V D) T a β plaq) E₀ Δ Ω ∧
      (∀ g, CompactGroup.gaugeL2 μ Λ g Ω = Ω) ∧
      IsGappedOperator (closedOperator (noMatterBasis V) μ hD
        (couplingHamiltonian Λ (noMatter V D) T a β plaq)
        (couplingHamiltonian_mem_physical (noMatter V D) hT a β plaq)) E₀ Δ := by
  have hW := isPotential_magnetic (V := V) (Λ := Λ) β plaq hU
  obtain ⟨E₀, Δ, Ω, hΩ⟩ := exists_isPositiveVacuum (Λ := Λ) (μ := μ) (hD := hD) hU hinj hT hc ha hW
  refine ⟨E₀, Δ, Ω, hΩ, hΩ.gauge hU hinj hT hc ha hW fun h u ↦ ?_,
    (hΩ.isGappedOperator hU hinj hT hc ha hW
      (fun ψ hψ ↦ electric_mem_physical (noMatter V D) hT a hψ)
      (fun ψ hψ ↦ magnetic_mem_physical (noMatter V D) β plaq hψ) (pureVacuum_mem_physical Λ)).1⟩
  exact congrArg Complex.re (magneticValue_gauge β plaq h u)

omit hc hW in
/-- **The vacuum of a compact connected group at every coupling**: the same statement without a
hypothesis on the link, since a compact connected group has a link gap
(`LGT.RepFunctions.exists_hasLinkGap`). -/
theorem exists_isPositiveVacuum_of_connected [ConnectedSpace G] [μ.IsMulRightInvariant] :
    ∃ E₀ Δ Ω, IsPositiveVacuum μ hD (couplingHamiltonian Λ (noMatter V D) T a β plaq) E₀ Δ Ω ∧
      (∀ g, CompactGroup.gaugeL2 μ Λ g Ω = Ω) ∧
      IsGappedOperator (closedOperator (noMatterBasis V) μ hD
        (couplingHamiltonian Λ (noMatter V D) T a β plaq)
        (couplingHamiltonian_mem_physical (noMatter V D) hT a β plaq)) E₀ Δ := by
  obtain ⟨c, hc⟩ := exists_hasLinkGap hD hU hT
  exact exists_isPositiveVacuum_couplingHamiltonian hU hinj hT hc ha β plaq

omit ha hW in
/-- **The Kogut–Susskind Hamiltonian of a finite lattice has a simple lowest energy and a gap for
every `g² > 0`**, in the sense of `LGT.YangMills.HasMassGap`, if some gauge-invariant state is not
constant. **The number `Δ` is that of the given finite lattice and coupling.** No lower bound is
given, and it is not uniform in the volume: this is not a proof of the mass gap. -/
theorem exists_hasMassGap {g2 : ℝ} (hg : 0 < g2)
    (hne : ¬ (system Λ (noMatter V D)).physical ≤ Submodule.span ℂ {pureVacuum D V E}) :
    ∃ Δ > 0, HasMassGap hD μ hT g2 plaq Δ := by
  have ha : ∀ _ : E, 0 < g2 / 2 := fun _ ↦ half_pos hg
  set β : P → ℂ := fun _ ↦ -(1 / (2 * (g2 : ℂ))) with hβ
  have hW := isPotential_magnetic (V := V) (Λ := Λ) β plaq hU
  obtain ⟨E₀, Δ, Ω, hΩ⟩ := exists_isPositiveVacuum (Λ := Λ) (μ := μ) (hD := hD) hU hinj hT hc ha hW
  have hH : potentialHamiltonian Λ T (fun _ ↦ g2 / 2) (magnetic Λ (noMatter V D) β plaq) =
      hamiltonian Λ hT g2 plaq := by
    rw [← staticHamiltonian_noMatter Λ hT, staticHamiltonian_eq_couplingHamiltonian]
    rfl
  have hEL := fun ψ (hψ : ψ ∈ (system Λ (noMatter V D)).physical) ↦
    electric_mem_physical (noMatter V D) hT (fun _ ↦ g2 / 2) hψ
  have hML := fun ψ (hψ : ψ ∈ (system Λ (noMatter V D)).physical) ↦
    magnetic_mem_physical (noMatter V D) β plaq hψ
  have h1 := hΩ.minMaxValue_eq hU hinj hT hc ha hW (L := ⊤) (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
    trivial
  have h2 := hΩ.minMaxValue_eq hU hinj hT hc ha hW hEL hML (pureVacuum_mem_physical Λ)
  have h3 := (hΩ.isGappedOperator hU hinj hT hc ha hW hEL hML (pureVacuum_mem_physical Λ)).1
  rw [hH] at h1 h2
  have h4 : vacuumGroundEnergy μ hT g2 plaq = E₀ :=
    (groundEnergy_eq_minMaxValue (noMatterBasis V) μ hD hU Λ (noMatter V D) _).trans h2.1
  obtain ⟨ψ, hψ, hψ'⟩ := Set.not_subset.1 hne
  have hlin : LinearIndependent ℂ ![pureVacuum D V E, ψ] :=
    (LinearIndependent.pair_iff' pureVacuum_ne_zero).2 fun c hc ↦
      hψ' (Submodule.mem_span_singleton.2 ⟨c, hc⟩)
  refine ⟨Δ, hΩ.isGappedOperator_waveLp.gap_pos, h1.1.trans h4.symm, h4 ▸ h2.2 ?_, h4 ▸ h3,
    fun hinj ↦ isGappedOperator_physicalOperatorL2 hU hinj (h4 ▸ h3)⟩
  refine rayleighBounds_nonempty (noMatterBasis V) μ hD hU _
    (W := Submodule.span ℂ (Set.range ![pureVacuum D V E, ψ])) ?_ (finrank_span_eq_card hlin)
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact pureVacuum_mem_physical Λ
  · exact hψ

end KogutSusskind

end YangMills

end LGT

end
