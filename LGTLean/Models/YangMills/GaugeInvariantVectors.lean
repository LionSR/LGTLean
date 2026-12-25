/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.MassGapSpectrum
import LGTLean.Models.YangMills.PhysicalSpace
import LGTLean.Models.YangMills.VacuumGaugeInvariance
import LGTLean.Net.GappedForm
import LGTLean.Net.InvariantSector

/-!
# The gauge-invariant vectors of a finite lattice and their gap

Let `Λ` be a finite lattice, `H` the Yang–Mills Hamiltonian without matter, and `ℓ²` the space of
the square-summable functions of the configurations of the links in an orthonormal eigenbasis of the
electric energy of a link. A gauge transformation `h` is an isometry `U_h` of `ℓ²`
(`LGT.YangMills.gaugeL2`) that commutes with `e^{-itH}` (`LGT.YangMills.IsLinkBasis.gaugeL2_flow`).
The vectors fixed by all `U_h` form a closed subspace (`LGT.YangMills.gaugeFixedL2`); it is the
physical Hilbert space of the lattice.

At strong coupling the ground vector `Ω` is fixed (`LGT.YangMills.IsLinkBasis.gaugeL2_groundVector`)
and the gap above it on the gauge-invariant vectors is the energy `δ` of an excited link times the
girth of the lattice (`LGT.YangMills.IsLinkBasis.physical_gap_le_inner`):

  `E₀ ‖x‖² + δ girth(Λ) (‖x‖² - |⟨Ω, x⟩|²) ≤ Re ⟨x, H x⟩`

for every gauge-invariant `x` in the domain of `H`. On all vectors the gap is only that of one
excited link.
-/

open Filter ManyBody MeasureTheory Topology
open scoped TensorProduct Matrix InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {a : E → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}
  {E₀ : ℝ} {Ω : ℓ²((V → Unit) × (E → κ), ℂ)}
  {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

/-! ### Gauge transformations of the square-summable functions -/

variable (b Λ) in
/-- **The gauge transformation `h`** on the square-summable functions of the configurations of the
links, the extension of its action on the algebraic states. -/
def gaugeL2 (h : V → G) :
    ℓ²((V → Unit) × (E → κ), ℂ) →L[ℂ] ℓ²((V → Unit) × (E → κ), ℂ) :=
  extendL2 (pureBasis b V E) ((system Λ (noMatter V D)).gauge h : Module.End ℂ _)

omit [DecidableEq ι] in
theorem IsLinkBasis.norm_toL2_gauge (hb : IsLinkBasis μ hD hU T b ev o c) (h : V → G)
    (x : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ‖toL2 (pureBasis b V E) (((system Λ (noMatter V D)).gauge h : Module.End ℂ _) x)‖ =
      ‖toL2 (pureBasis b V E) x‖ := by
  have hw : ∀ (e : E) f f', basisInner b
      (((gaugeLink D).leftRight (h (Λ.src e), h (Λ.dst e)) : Module.End ℂ (Space D)) f)
      (((gaugeLink D).leftRight (h (Λ.src e), h (Λ.dst e)) : Module.End ℂ (Space D)) f') =
        basisInner b f f' := fun e f f' ↦ by
    rw [← hb.haarInner_eq, ← hb.haarInner_eq, haarInner_leftRight μ hD hU,
      ← mul_apply_eq_comp, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
      one_apply_eq_self]
  have h1 := productIsometry_embedL2_toL2 (o := o) (η := Function.Embedding.refl E)
    (B := Finset.univ) hw (g := h) (fun _ ↦ rfl) (fun t _ ↦ .inl ⟨t, rfl⟩)
    (fun e he ↦ absurd (Finset.mem_univ _) he) x
  rw [← (embedL2 (placeLinks o V (Function.Embedding.refl E))).norm_map, ← h1,
    LinearIsometry.norm_map, LinearIsometry.norm_map]

omit [DecidableEq ι] in
theorem IsLinkBasis.gaugeL2_toL2 (hb : IsLinkBasis μ hD hU T b ev o c) (h : V → G)
    (x : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    gaugeL2 b Λ h (toL2 (pureBasis b V E) x) =
      toL2 (pureBasis b V E) (((system Λ (noMatter V D)).gauge h : Module.End ℂ _) x) :=
  extendL2_toL2 (C := 1) (fun x ↦ by rw [hb.norm_toL2_gauge, one_mul]) x

omit [DecidableEq ι] in
theorem IsLinkBasis.norm_gaugeL2 (hb : IsLinkBasis μ hD hU T b ev o c) (h : V → G)
    (f : ℓ²((V → Unit) × (E → κ), ℂ)) : ‖gaugeL2 b Λ h f‖ = ‖f‖ :=
  (denseRange_toL2 (pureBasis b V E)).induction_on (p := fun f ↦ ‖gaugeL2 b Λ h f‖ = ‖f‖) f
    (isClosed_eq (gaugeL2 b Λ h).continuous.norm continuous_norm) fun x ↦ by
      rw [hb.gaugeL2_toL2, hb.norm_toL2_gauge]

omit [DecidableEq ι] in
/-- **The product over the links of `B` acts on the vectors of the lattice as the gauge
transformation.** -/
theorem IsLinkBasis.productIsometry_embedL2 (hb : IsLinkBasis μ hD hU T b ev o c) {𝔼 : Type*}
    {η : E ↪ 𝔼} {w : 𝔼 → Module.End ℂ (Space D)}
    (hw : ∀ t f f', basisInner b (w t f) (w t f') = basisInner b f f') {B : Finset 𝔼} {g : V → G}
    (hwg : ∀ e, w (η e) =
      ((gaugeLink D).leftRight (g (Λ.src e), g (Λ.dst e)) : Module.End ℂ (Space D)))
    (hB : ∀ t ∈ B, t ∈ Set.range η ∨ w t (b o) = b o) (hB1 : ∀ e, η e ∉ B → w (η e) = 1)
    (f : ℓ²((V → Unit) × (E → κ), ℂ)) :
    productIsometry B hw (embedL2 (placeLinks o V η) f) =
      embedL2 (placeLinks o V η) (gaugeL2 b Λ g f) :=
  (denseRange_toL2 (pureBasis b V E)).induction_on
    (p := fun f ↦ productIsometry B hw (embedL2 (placeLinks o V η) f) =
      embedL2 (placeLinks o V η) (gaugeL2 b Λ g f)) f
    (isClosed_eq ((productIsometry B hw).continuous.comp (LinearIsometry.continuous _))
      ((LinearIsometry.continuous _).comp (gaugeL2 b Λ g).continuous)) fun x ↦ by
      rw [hb.gaugeL2_toL2, productIsometry_embedL2_toL2 hw hwg hB hB1]

/-- **The gauge transformations commute with the evolution**, for arbitrary couplings. -/
theorem IsLinkBasis.gaugeL2_flow (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    {U : UnitaryFlow ℓ²((V → Unit) × (E → κ), ℂ)}
    (hUH : IsGeneratedBy (pureBasis b V E) U (pureHamiltonian T Λ a plaq β)) (h : V → G) (t : ℝ)
    (f : ℓ²((V → Unit) × (E → κ), ℂ)) :
    gaugeL2 b Λ h (U t f) = U t (gaugeL2 b Λ h f) := by
  have hH := isDiagonalAddTerms_couplingHamiltonian (Λ := Λ) (noMatterBasis V) μ hD hU
    (noMatter V D) β plaq hb.haarInner_eq hb.casimir_eq a
  refine UnitaryFlow.apply_comm_of_mem_graph (fun x y hxy ↦ hUH.mem_generator_graph ?_) t f
  refine map_mem_closure (f := Prod.map (gaugeL2 b Λ h) (gaugeL2 b Λ h))
    ((gaugeL2 b Λ h).continuous.prodMap (gaugeL2 b Λ h).continuous)
    (hH.mem_closure_of_mem_generator hUH hxy) ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨((system Λ (noMatter V D)).gauge h : Module.End ℂ _) x, ?_⟩
  have h3 := LinearMap.congr_fun
    (commute_gauge_couplingHamiltonian (noMatter V D) hT a β plaq h).eq x
  rw [mul_apply_eq_comp, mul_apply_eq_comp] at h3
  exact Prod.ext (hb.gaugeL2_toL2 h x).symm
    ((congrArg (toL2 (pureBasis b V E)) h3.symm).trans (hb.gaugeL2_toL2 h _).symm)

variable (b Λ) in
/-- **The gauge-invariant vectors**: the square-summable functions fixed by every gauge
transformation of the lattice. -/
def gaugeFixedL2 : Submodule ℂ ℓ²((V → Unit) × (E → κ), ℂ) :=
  ⨅ h : V → G, LinearMap.eqLocus (gaugeL2 b Λ h : _ →ₗ[ℂ] _) LinearMap.id

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
theorem mem_gaugeFixedL2 {f : ℓ²((V → Unit) × (E → κ), ℂ)} :
    f ∈ gaugeFixedL2 b Λ ↔ ∀ h, gaugeL2 b Λ h f = f := by
  simp [gaugeFixedL2, Submodule.mem_iInf]

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
theorem isClosed_gaugeFixedL2 :
    IsClosed (gaugeFixedL2 b Λ : Set ℓ²((V → Unit) × (E → κ), ℂ)) := by
  have h : (gaugeFixedL2 b Λ : Set ℓ²((V → Unit) × (E → κ), ℂ)) =
      ⋂ h, {f | gaugeL2 b Λ h f = f} := by
    ext f
    simp only [SetLike.mem_coe, mem_gaugeFixedL2, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  exact isClosed_iInter fun h ↦ isClosed_eq (gaugeL2 b Λ h).continuous continuous_id

instance : CompleteSpace (gaugeFixedL2 b Λ) := isClosed_gaugeFixedL2.completeSpace_coe

omit [DecidableEq ι] in
/-- A vector `f` with `⟨U_h k, f⟩ = ⟨k, f⟩` for all `h` and `k` is gauge invariant. -/
theorem IsLinkBasis.mem_gaugeFixedL2_of_inner (hb : IsLinkBasis μ hD hU T b ev o c)
    {f : ℓ²((V → Unit) × (E → κ), ℂ)} (hf : ∀ h k, ⟪gaugeL2 b Λ h k, f⟫_ℂ = ⟪k, f⟫_ℂ) :
    f ∈ gaugeFixedL2 b Λ := mem_gaugeFixedL2.2 fun h ↦ by
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, @norm_sub_sq ℂ, hf, hb.norm_gaugeL2]
  have h1 : RCLike.re ⟪f, f⟫_ℂ = ‖f‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) f
  rw [h1]
  ring

/-! ### The ground vector -/

/-- **At strong coupling the ground vector is gauge invariant.** -/
theorem IsLinkBasis.gaugeL2_groundVector (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hc : 0 < c) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) {Δ v : ℝ} {k d : ℕ}
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq (fun p ↦ (ρ : ℂ)⁻¹ * β p) c Δ v k d)
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ a plaq β) E₀ Ω) :
    Ω ∈ gaugeFixedL2 b Λ := mem_gaugeFixedL2.2 fun h ↦ by
  have hw : ∀ (e : E) f f', basisInner b
      (((gaugeLink D).leftRight (h (Λ.src e), h (Λ.dst e)) : Module.End ℂ (Space D)) f)
      (((gaugeLink D).leftRight (h (Λ.src e), h (Λ.dst e)) : Module.End ℂ (Space D)) f') =
        basisInner b f f' := fun e f f' ↦ by
    rw [← hb.haarInner_eq, ← hb.haarInner_eq, haarInner_leftRight μ hD hU,
      ← mul_apply_eq_comp, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
      one_apply_eq_self]
  have h1 := hb.vacuumState_gauge_eq_one (η := Function.Embedding.refl E) (B := Finset.univ) hw
    (g := h) (fun _ ↦ rfl) (fun t _ ↦ .inl ⟨t, rfl⟩)
    (fun e he ↦ absurd (Finset.mem_univ _) he) hT hc hρ0 hρ hs hΩ
  rw [vacuumState, LinearIsometry.coe_toContinuousLinearMap,
    hb.productIsometry_embedL2 (η := Function.Embedding.refl E) hw (fun _ ↦ rfl)
      (fun t _ ↦ .inl ⟨t, rfl⟩) (fun e he ↦ absurd (Finset.mem_univ _) he),
    LinearIsometry.inner_map_map] at h1
  exact ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℂ) hΩ.norm_eq_one
    ((hb.norm_gaugeL2 h Ω).trans hΩ.norm_eq_one)).1 h1).symm

/-! ### The gap on the gauge-invariant vectors -/

section Gap

omit [μ.IsMulRightInvariant] [μ.IsMulLeftInvariant] [DecidableEq ι] [DecidableEq E] in
/-- The square-summable functions as square integrable functions of the configuration. -/
private theorem IsLinkBasis.exists_isometry (hb : IsLinkBasis μ hD hU T b ev o c) :
    ∃ I : ℓ²((V → Unit) × (E → κ), ℂ) →ₗᵢ[ℂ] L2State E (fun _ : V ↦ Unit) μ,
      ∀ x, I (toL2 (pureBasis b V E) x) = stateL2 (noMatterBasis V) μ hD x := by
  have h1 : ∀ x, ‖stateL2 (E := E) (noMatterBasis V) μ hD x‖ = ‖toL2 (pureBasis b V E) x‖ :=
    fun x ↦ by
      refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_stateL2,
        inner_toL2, latticeInner_eq_basisInner (noMatterBasis V) μ hD hU hb.haarInner_eq]
  have h2 := fun x ↦ LinearMap.extendOfNorm_eq (f := stateL2 (E := E) (noMatterBasis V) μ hD)
    (denseRange_toL2 (pureBasis b V E)) ⟨1, fun x ↦ ((h1 x).trans (one_mul _).symm).le⟩ x
  refine ⟨⟨((stateL2 (E := E) (noMatterBasis V) μ hD).extendOfNorm
    (toL2 (pureBasis b V E))).toLinearMap, fun f ↦ ?_⟩, h2⟩
  exact (denseRange_toL2 (pureBasis b V E)).induction_on
    (p := fun f ↦ ‖(stateL2 (E := E) (noMatterBasis V) μ hD).extendOfNorm
      (toL2 (pureBasis b V E)) f‖ = ‖f‖) f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ by rw [h2, h1]

variable [μ.IsOpenPosMeasure]

omit [DecidableEq ι] in
/-- A gauge-invariant vector belongs to the closure of the gauge-invariant algebraic states. -/
private theorem IsLinkBasis.isometry_mem (hb : IsLinkBasis μ hD hU T b ev o c)
    {I : ℓ²((V → Unit) × (E → κ), ℂ) →ₗᵢ[ℂ] L2State E (fun _ : V ↦ Unit) μ}
    (hI : ∀ x, I (toL2 (pureBasis b V E) x) = stateL2 (noMatterBasis V) μ hD x)
    {f : ℓ²((V → Unit) × (E → κ), ℂ)} (hf : f ∈ gaugeFixedL2 b Λ) :
    I f ∈ ((system Λ (noMatter V D)).physical.map
      (stateL2 (noMatterBasis V) μ hD)).topologicalClosure := by
  rw [topologicalClosure_map_physical_eq_inf _ μ _ hU]
  refine ⟨(mem_physicalStateL2_iff _ μ _).2 fun h ↦ ?_, ?_⟩
  · have key : ∀ f, gaugeStateL2 (noMatterBasis V) μ Λ (noMatter V D) h (I f) =
        I (gaugeL2 b Λ h f) := fun f ↦
      (denseRange_toL2 (pureBasis b V E)).induction_on
        (p := fun f ↦ gaugeStateL2 (noMatterBasis V) μ Λ (noMatter V D) h (I f) =
          I (gaugeL2 b Λ h f)) f
        (isClosed_eq ((gaugeStateL2 _ μ Λ (noMatter V D) h).continuous.comp I.continuous)
          (I.continuous.comp (gaugeL2 b Λ h).continuous)) fun x ↦ by
            rw [hI, gaugeStateL2_stateL2, hb.gaugeL2_toL2, hI]
    rw [key, mem_gaugeFixedL2.1 hf]
  · change I f ∈ closure _
    exact map_mem_closure (f := I) I.continuous ((denseRange_toL2 (pureBasis b V E)) f)
      (by rintro _ ⟨x, rfl⟩; exact ⟨x, (hI x).symm⟩)

variable {Δ v : ℝ} {k d : ℕ}

/-- **The gap above the vacuum on the gauge-invariant vectors** of a finite lattice at strong
coupling: `E₀ ‖x‖² + δ girth(Λ) (‖x‖² - |⟨Ω, x⟩|²) ≤ Re ⟨x, H x⟩` for every gauge-invariant `x` in
the domain of the closure of `H`. -/
theorem IsLinkBasis.physical_gap_le_inner (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hc : HasLinkGap T c)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d) (hg : Λ.girth ≠ 0)
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ a plaq β) E₀ Ω)
    (hΩ' : Ω ∈ gaugeFixedL2 b Λ) {x y : ℓ²((V → Unit) × (E → κ), ℂ)}
    (hx : x ∈ gaugeFixedL2 b Λ)
    (hxy : (x, y) ∈ closure (Set.range fun x ↦ (toL2 (pureBasis b V E) x,
      toL2 (pureBasis b V E) (pureHamiltonian T Λ a plaq β x)))) :
    E₀ * ‖x‖ ^ 2 + linkGap Δ v k d * Λ.girth * (‖x‖ ^ 2 - ‖⟪Ω, x⟫_ℂ‖ ^ 2) ≤ (⟪x, y⟫_ℂ).re := by
  have hEL := fun ψ hψ ↦ electric_mem_physical (Λ := Λ) (noMatter V D) hT a (ψ := ψ) hψ
  have hML := fun ψ hψ ↦ magnetic_mem_physical (Λ := Λ) (noMatter V D) β plaq (ψ := ψ) hψ
  obtain ⟨s, R, h⟩ := exists_isCompactResolvent_couplingHamiltonian (noMatterBasis V) μ (hD := hD)
    (noMatter V D) hU hT (hs.link_pos hc.pos) β plaq hEL hML
  obtain ⟨I, hI⟩ := hb.exists_isometry (V := V) (E := E)
  obtain ⟨U, hUH, -⟩ := (isDiagonalAddTerms_couplingHamiltonian (Λ := Λ) (noMatterBasis V) μ hD hU
    (noMatter V D) β plaq hb.haarInner_eq hb.casimir_eq a).existsUnique_isGeneratedBy
  refine h.gap_le_inner_of_symmetric (injective_toStateSpace _ μ hU)
    (massGap_spectrum (Λ := Λ) μ hD hU hT hc hs hg) (I := I) (fun p hp m ↦ ?_) (fun m ↦ ?_)
    hΩ.norm_eq_one hΩ.mem_closure (hb.isometry_mem hI hΩ') hxy (hb.isometry_mem hI hx)
  · refine closure_minimal (t := {q : ℓ²((V → Unit) × (E → κ), ℂ) × ℓ²((V → Unit) × (E → κ), ℂ) |
      ⟪stateL2 (noMatterBasis V) μ hD (pureHamiltonian T Λ a plaq β m.val), I q.1⟫_ℂ =
        ⟪stateL2 (noMatterBasis V) μ hD m.val, I q.2⟫_ℂ}) ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) hp
    rintro _ ⟨z, rfl⟩
    rw [Set.mem_ofPred_eq, ← hI, ← hI, I.inner_map_map, I.inner_map_map]
    exact UnitaryFlow.inner_comm_of_mem_graph
      (hUH.mem_generator_graph (subset_closure ⟨z, rfl⟩))
      (hUH.mem_generator_graph (subset_closure ⟨m.val, rfl⟩))
  · have h1 := hΩ.le m.val
    change E₀ * ‖stateL2 (noMatterBasis V) μ hD m.val‖ ^ 2 ≤
      (⟪stateL2 (noMatterBasis V) μ hD m.val, stateL2 (noMatterBasis V) μ hD
        (pureHamiltonian T Λ a plaq β m.val)⟫_ℂ).re
    rwa [← hI, ← hI, I.norm_map, I.inner_map_map, inner_toL2]

/-- **The gap of the evolution on the gauge-invariant vectors**, as the inequality for the
correlation functions of `ManyBody.UnitaryFlow.im_nonpos_of_gap`. -/
theorem IsLinkBasis.im_gapIntegral_nonpos (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hc : HasLinkGap T c)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d) (hg : Λ.girth ≠ 0)
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ a plaq β) E₀ Ω)
    (hΩ' : Ω ∈ gaugeFixedL2 b Λ) {U : UnitaryFlow ℓ²((V → Unit) × (E → κ), ℂ)}
    (hUH : IsGeneratedBy (pureBasis b V E) U (pureHamiltonian T Λ a plaq β))
    {x : ℓ²((V → Unit) × (E → κ), ℂ)} (hx : x ∈ gaugeFixedL2 b Λ) :
    ((U.rotate E₀).gapIntegral (linkGap Δ v k d * Λ.girth) (x - ⟪Ω, x⟫_ℂ • Ω)).im ≤ 0 := by
  have hH := isDiagonalAddTerms_couplingHamiltonian (Λ := Λ) (noMatterBasis V) μ hD hU
    (noMatter V D) β plaq hb.haarInner_eq hb.casimir_eq a
  have hK : (U.rotate E₀).Preserves (gaugeFixedL2 b Λ) := fun t x hx ↦
    mem_gaugeFixedL2.2 fun h ↦ by
      rw [UnitaryFlow.rotate_apply, map_smul, hb.gaugeL2_flow hT hUH, mem_gaugeFixedL2.1 hx]
  have h1 := UnitaryFlow.im_nonpos_of_gap (V := UnitaryFlow.restrict hK) (Ω := ⟨Ω, hΩ'⟩)
    (Δ := linkGap Δ v k d * Λ.girth) hΩ.norm_eq_one
    ((UnitaryFlow.mem_generator_graph_restrict hK).2 (hΩ.mem_generator_graph hUH))
    (fun z y hzy ↦ by
      have h2 := UnitaryFlow.mem_generator_graph_of_rotate E₀
        ((UnitaryFlow.mem_generator_graph_restrict hK).1 hzy)
      have h3 := hb.physical_gap_le_inner hT hc hs hg hΩ hΩ' z.property
        (hH.mem_closure_of_mem_generator hUH h2)
      have h4 : (⟪(z : ℓ²((V → Unit) × (E → κ), ℂ)),
          (E₀ : ℂ) • (z : ℓ²((V → Unit) × (E → κ), ℂ))⟫_ℂ).re =
          E₀ * ‖(z : ℓ²((V → Unit) × (E → κ), ℂ))‖ ^ 2 := by
        rw [inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
        norm_cast
      rw [inner_add_right, Complex.add_re, h4] at h3
      change _ * (‖(z : ℓ²((V → Unit) × (E → κ), ℂ))‖ ^ 2 -
        ‖⟪Ω, (z : ℓ²((V → Unit) × (E → κ), ℂ))⟫_ℂ‖ ^ 2) ≤
        (⟪(z : ℓ²((V → Unit) × (E → κ), ℂ)), (y : ℓ²((V → Unit) × (E → κ), ℂ))⟫_ℂ).re
      linarith) ⟨x, hx⟩
  rwa [UnitaryFlow.gapIntegral_restrict] at h1

end Gap

end YangMills

end LGT

end
