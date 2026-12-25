/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GaugeInvariantVectors
import LGTLean.Models.YangMills.PenaltyOperator

/-!
# The ground vector at strong coupling, with a gap that does not depend on the lattice

Let `H = Σ_e a_e E_e² + Σ_p (β_p tr W_p + β̄_p tr W_p†)` be the Hamiltonian of the pure theory of a
compact gauge group on a finite lattice, without a cutoff, in an orthonormal eigenbasis of the
electric energy of a link with a gap `c > 0` above the constant function. At strong coupling, in the
sense of `LGT.YangMills.IsStrongCoupling` for the couplings `β_p / ρ`, `ρ < 1`, there is a
normalized vector `Ω` of `ℓ²(E → κ)` with `H Ω = E₀ Ω` that is fixed by all gauge transformations
and has the gap `δ` of an excited link on **all** states
(`LGT.YangMills.IsLinkBasis.exists_groundVector_of_isStrongCoupling`):

`E₀ ‖y‖² + δ (‖y‖² - |⟨Ω, y⟩|²) ≤ ⟨y, H y⟩`, `δ = Δ - 2 e 2^{k/2} v d > 0`.

The numbers `Δ`, `v`, `k`, `d` are bounds for the couplings, the lengths of the plaquettes and the
number of plaquettes at a link, so `δ` does not depend on the size of the lattice. These are the
hypotheses of `LGT.YangMills.IsLinkBasis.exists_finset_isGappedGroundState`, which are therefore
satisfied at strong coupling. Nothing is said about other couplings.

*Proof.* The ground vectors at the finite cutoffs of the states of a link have the gap `δ`
(`LGT.YangMills.IsLinkBasis.exists_cutoff_groundVector`), and converge to the ground vector up to
phases (`ManyBody.IsGroundVector.tendsto_inner_apply`), so the gap passes to the limit
(`ManyBody.IsGroundVector.gap_of_eventually`).
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.FluxTail LGT.LocalCutoff
open scoped TensorProduct InnerProductSpace lp

noncomputable section

namespace ManyBody

open LGT

/-- **A gap above approximate ground vectors is a gap above the ground vector.** -/
theorem IsGroundVector.gap_of_eventually {κ M ι : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis κ ℂ M} {H : Module.End ℂ M} {E₀ : ℝ} {Ω : ℓ²(κ, ℂ)}
    (h : IsGroundVector b H E₀ Ω) {l : Filter ι} [l.NeBot] {χ : ι → ℓ²(κ, ℂ)}
    (hχ : ∀ i, ‖χ i‖ = 1) {E : ι → ℝ} (hE : ∀ i, E₀ ≤ E i) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ x, ∀ᶠ i in l, E i * ‖toL2 b x‖ ^ 2 +
      δ * (‖toL2 b x‖ ^ 2 - ‖⟪χ i, toL2 b x⟫_ℂ‖ ^ 2) ≤ (basisInner b x (H x)).re) (x : M) :
    E₀ * ‖toL2 b x‖ ^ 2 + δ * (‖toL2 b x‖ ^ 2 - ‖⟪Ω, toL2 b x⟫_ℂ‖ ^ 2) ≤
      (basisInner b x (H x)).re := by
  set y := toL2 b x with hy
  have h1 : ∀ z : ℓ²(κ, ℂ), ⟪z, (innerSL ℂ y).smulRight y z⟫_ℂ = ((‖⟪z, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
    fun z ↦ by
      rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right,
        ← inner_conj_symm y z, Complex.conj_mul']
      push_cast
      rfl
  have h2 := h.tendsto_inner_apply hχ hE hδ hgap ((innerSL ℂ y).smulRight y)
  simp only [h1] at h2
  have h3 : Tendsto (fun i ↦ ‖⟪χ i, y⟫_ℂ‖ ^ 2) l (𝓝 (‖⟪Ω, y⟫_ℂ‖ ^ 2)) := by
    have := (Complex.continuous_re.tendsto _).comp h2
    simpa only [Function.comp_def, Complex.ofReal_re] using this
  refine le_of_tendsto (((h3.const_sub (‖y‖ ^ 2)).const_mul δ).const_add (E₀ * ‖y‖ ^ 2)) ?_
  filter_upwards [hgap x] with i hi
  exact (add_le_add_left (mul_le_mul_of_nonneg_right (hE i) (sq_nonneg _)) _).trans hi

end ManyBody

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
  {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]

omit [DecidableEq ι] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
/-- **The gap on all states above the ground vector at strong coupling**, in the basis of the
states. -/
theorem IsLinkBasis.gap_groundVector (hb : IsLinkBasis μ hD hU T b ev o c) (hc : 0 < c) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : ρ < 1) {Δ v : ℝ} {k d : ℕ}
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq (fun p ↦ (ρ : ℂ)⁻¹ * β p) c Δ v k d) {E₀ : ℝ}
    {Ω : ℓ²((V → Unit) × (E → κ), ℂ)}
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ a plaq β) E₀ Ω)
    (x : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    E₀ * ‖toL2 (pureBasis b V E) x‖ ^ 2 + linkGap Δ v k d *
        (‖toL2 (pureBasis b V E) x‖ ^ 2 - ‖⟪Ω, toL2 (pureBasis b V E) x⟫_ℂ‖ ^ 2) ≤
      (basisInner (pureBasis b V E) x (pureHamiltonian T Λ a plaq β x)).re := by
  classical
  have hw := (hb.isWeakPerturbationL2 hs hc {o} (Finset.mem_singleton_self o)).toIsWeakCoupling
  choose Es χ hχ hE _ hgap using fun s : LinkCutoff o ↦
    hb.exists_cutoff_groundVector (V := V) hc hρ0 hρ hs s.val s.property
  have hδ : 0 < linkGap Δ v k d := hw.gapConstant_pos
  have hcut : ∀ q, ∀ᶠ s : LinkCutoff o in atTop, q ∈ Set.range (cutoffIndex V (E := E) s.val) :=
    fun q ↦ by
      filter_upwards [eventually_ge_atTop (⟨insert o (Finset.univ.image q.2),
        Finset.mem_insert_self _ _⟩ : LinkCutoff o)] with s hsq
      refine ⟨fun e ↦ ⟨q.2 e, hsq (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ e)))⟩, ?_⟩
      exact Prod.ext (Subsingleton.elim _ _) rfl
  have hev := eventually_gap_of_truncation (b := pureBasis b V E)
    (H := pureHamiltonian T Λ a plaq β) (l := atTop) (fun s : LinkCutoff o ↦ cutoffIndex V s.val)
    hcut (χ := χ) (E := Es) (δ := linkGap Δ v k d) hgap
  have hn : ∀ s : LinkCutoff o, ‖finiteL2 (cutoffIndex V s.val) (χ s)‖ = 1 := fun s ↦
    (norm_finiteL2 _ _).trans (hχ s)
  have hEs : ∀ s, E₀ ≤ Es s := fun s ↦ hΩ.le_truncated_energy _ (hχ s) (hE s)
  exact hΩ.gap_of_eventually hn hEs hδ hev x

omit [DecidableEq V] [DecidableEq E] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
/-- The states without the index of the matter. -/
theorem exists_isometry_configBasis (b : Module.Basis κ ℂ (Space D)) :
    ∃ I : ℓ²((V → Unit) × (E → κ), ℂ) →ₗᵢ[ℂ] ConfigL2 E κ,
      ∀ x, I (toL2 (pureBasis b V E) x) = toL2 (configBasis b V E) x := by
  refine ⟨embedL2 (Equiv.uniqueProd (E → κ) (V → Unit)).toEmbedding, fun x ↦ ?_⟩
  refine LinearMap.congr_fun ((pureBasis b V E).ext
    (f₁ := (embedL2 (Equiv.uniqueProd (E → κ) (V → Unit)).toEmbedding).toLinearMap ∘ₗ
      toL2 (pureBasis b V E)) (f₂ := toL2 (configBasis b V E)) fun q ↦ ?_) x
  have h2 : pureBasis b V E q = configBasis b V E q.2 := by
    rw [configBasis_apply]
    congr 1
  change embedL2 _ (toL2 (pureBasis b V E) (pureBasis b V E q)) = _
  rw [toL2_basis_eq_ketL2, embedL2_ketL2, h2, toL2_basis_eq_ketL2]
  rfl

/-- **A gauge transformation at a vertex** on the configurations of the links, without the trivial
factors of the vertices. -/
theorem IsLinkBasis.vertexGaugeL2_isometry (hb : IsLinkBasis μ hD hU T b ev o c)
    [μ.IsMulRightInvariant] {I : ℓ²((V → Unit) × (E → κ), ℂ) →ₗᵢ[ℂ] ConfigL2 E κ}
    (hI : ∀ x, I (toL2 (pureBasis b V E) x) = toL2 (configBasis b V E) x) (w : V) (g : G)
    (f : ℓ²((V → Unit) × (E → κ), ℂ)) :
    vertexGaugeL2 b Λ w g (I f) = I (gaugeL2 b Λ (Pi.mulSingle w g) f) := by
  classical
  exact (denseRange_toL2 (pureBasis b V E)).induction_on
    (p := fun f ↦ vertexGaugeL2 b Λ w g (I f) = I (gaugeL2 b Λ (Pi.mulSingle w g) f)) f
    (isClosed_eq ((vertexGaugeL2 b Λ w g).continuous.comp I.continuous)
      (I.continuous.comp (gaugeL2 b Λ (Pi.mulSingle w g)).continuous)) fun x ↦ by
        rw [hI, hb.gaugeL2_toL2, hI]
        exact extendL2_toL2 (hb.isL2Bounded_vertexGauge Λ w g) x

/-- **The ground vector as a function of the configurations of the links.** If a ground vector is
gauge invariant and has a gap `δ` on all states, then its image `I Ω` in `ℓ²(E → κ)` is normalized
and gauge invariant with `H I Ω = E₀ I Ω` and this gap. -/
theorem IsLinkBasis.groundVector_of_gap (hb : IsLinkBasis μ hD hU T b ev o c)
    [μ.IsMulRightInvariant] {δ E₀ : ℝ} {Ω : ℓ²((V → Unit) × (E → κ), ℂ)}
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ a plaq β) E₀ Ω)
    (hinv : Ω ∈ gaugeFixedL2 b Λ) (hgap : ∀ x, E₀ * ‖toL2 (pureBasis b V E) x‖ ^ 2 +
        δ * (‖toL2 (pureBasis b V E) x‖ ^ 2 - ‖⟪Ω, toL2 (pureBasis b V E) x⟫_ℂ‖ ^ 2) ≤
          (basisInner (pureBasis b V E) x (pureHamiltonian T Λ a plaq β x)).re)
    {I : ℓ²((V → Unit) × (E → κ), ℂ) →ₗᵢ[ℂ] ConfigL2 E κ}
    (hI : ∀ x, I (toL2 (pureBasis b V E) x) = toL2 (configBasis b V E) x) :
    ‖I Ω‖ = 1 ∧ (∀ v g, vertexGaugeL2 b Λ v g (I Ω) = I Ω) ∧
      (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * I Ω k +
        (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (I Ω) k = E₀ * I Ω k) ∧
      ∀ y, E₀ * ‖toL2 (configBasis b V E) y‖ ^ 2 + δ *
          (‖toL2 (configBasis b V E) y‖ ^ 2 - ‖⟪I Ω, toL2 (configBasis b V E) y⟫_ℂ‖ ^ 2) ≤
        energyForm (fun k ↦ ∑ e, a e * ev (k e))
          (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (toL2 (configBasis b V E) y) := by
  classical
  have hfix := mem_gaugeFixedL2.1 hinv
  refine ⟨(I.norm_map Ω).trans hΩ.norm_eq_one, fun w g ↦ ?_, fun k ↦ ?_, fun y ↦ ?_⟩
  · rw [hb.vertexGaugeL2_isometry hI, hfix]
  · -- the eigenvalue equation holds on the graph and is closed
    set S := ∑ p, hb.magneticOperator (β p) (plaq p).2.steps with hS
    have hev : ∀ (y : ConfigL2 E κ) (k : E → κ), y k = ⟪ketL2 k, y⟫_ℂ := fun y k ↦
      (inner_ketL2 k y).symm
    have h1 := closure_minimal (s := Set.range fun x ↦ (toL2 (pureBasis b V E) x,
        toL2 (pureBasis b V E) (pureHamiltonian T Λ a plaq β x)))
      (t := {q | ((∑ e, a e * ev (k e) : ℝ) : ℂ) * ⟪ketL2 k, I q.1⟫_ℂ + ⟪ketL2 k, S (I q.1)⟫_ℂ =
        ⟪ketL2 k, I q.2⟫_ℂ}) (by
          rintro _ ⟨x, rfl⟩
          simp only [Set.mem_ofPred_eq]
          rw [hI, hI, hS, hb.sum_magneticOperator_toL2, inner_ketL2, inner_ketL2, inner_ketL2,
            toL2_apply, toL2_apply, toL2_apply]
          exact (hb.repr_couplingHamiltonian Λ a β plaq x k).symm)
      (isClosed_eq (by fun_prop) (by fun_prop)) hΩ.mem_closure
    simp only [Set.mem_ofPred_eq, map_smul, inner_ketL2] at h1
    exact h1
  · rw [hb.energyForm_toL2_coupling, ← hI, I.norm_map, I.inner_map_map]
    exact hgap y

/-- If the ground vector is gauge invariant and has a gap `δ` on all states, then there is a
normalized gauge-invariant vector `Ω` of `ℓ²(E → κ)` with `H Ω = E₀ Ω` and this gap. -/
theorem IsLinkBasis.exists_groundVector_of_gap (hb : IsLinkBasis μ hD hU T b ev o c) (hc : 0 < c)
    (ha : ∀ e, 0 < a e) {δ : ℝ}
    (h : ∀ (E₀ : ℝ) (Ω : ℓ²((V → Unit) × (E → κ), ℂ)),
      IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ a plaq β) E₀ Ω →
      Ω ∈ gaugeFixedL2 b Λ ∧ ∀ x, E₀ * ‖toL2 (pureBasis b V E) x‖ ^ 2 +
        δ * (‖toL2 (pureBasis b V E) x‖ ^ 2 - ‖⟪Ω, toL2 (pureBasis b V E) x⟫_ℂ‖ ^ 2) ≤
          (basisInner (pureBasis b V E) x (pureHamiltonian T Λ a plaq β x)).re) :
    ∃ (Ω : ConfigL2 E κ) (E₀ : ℝ), ‖Ω‖ = 1 ∧ (∀ v g, vertexGaugeL2 b Λ v g Ω = Ω) ∧
      (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω k +
        (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) Ω k = E₀ * Ω k) ∧
      ∀ y, E₀ * ‖toL2 (configBasis b V E) y‖ ^ 2 + δ *
          (‖toL2 (configBasis b V E) y‖ ^ 2 - ‖⟪Ω, toL2 (configBasis b V E) y⟫_ℂ‖ ^ 2) ≤
        energyForm (fun k ↦ ∑ e, a e * ev (k e))
          (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (toL2 (configBasis b V E) y) := by
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  obtain ⟨E₀, Ω, hΩ⟩ := hb.exists_isGroundVector (V := V) (E := E) (Λ := Λ) (a := a) (plaq := plaq)
    (β := β) hc.le ha
  obtain ⟨I, hI⟩ := exists_isometry_configBasis (V := V) (E := E) b
  obtain ⟨hinv, hgap⟩ := h E₀ Ω hΩ
  exact ⟨I Ω, E₀, hb.groundVector_of_gap hΩ hinv hgap hI⟩

/-- **The ground vector at strong coupling.** There is a normalized gauge-invariant vector `Ω` with
`H Ω = E₀ Ω` and the gap `δ = Δ - 2 e 2^{k/2} v d > 0` on all states. The numbers do not depend on
the size of the lattice. -/
theorem IsLinkBasis.exists_groundVector_of_isStrongCoupling
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) (hc : 0 < c) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : ρ < 1) {Δ v : ℝ} {k d : ℕ} (ha : ∀ e, 0 < a e)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq (fun p ↦ (ρ : ℂ)⁻¹ * β p) c Δ v k d) :
    ∃ (Ω : ConfigL2 E κ) (E₀ : ℝ), ‖Ω‖ = 1 ∧ (∀ v g, vertexGaugeL2 b Λ v g Ω = Ω) ∧
      (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω k +
        (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) Ω k = E₀ * Ω k) ∧
      ∀ y, E₀ * ‖toL2 (configBasis b V E) y‖ ^ 2 + linkGap Δ v k d *
          (‖toL2 (configBasis b V E) y‖ ^ 2 - ‖⟪Ω, toL2 (configBasis b V E) y⟫_ℂ‖ ^ 2) ≤
        energyForm (fun k ↦ ∑ e, a e * ev (k e))
          (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (toL2 (configBasis b V E) y) := by
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  exact hb.exists_groundVector_of_gap hc ha fun E₀ Ω hΩ ↦
    ⟨hb.gaugeL2_groundVector hT hc hρ0 hρ hs hΩ, hb.gap_groundVector hc hρ0 hρ hs hΩ⟩

end YangMills

end LGT
