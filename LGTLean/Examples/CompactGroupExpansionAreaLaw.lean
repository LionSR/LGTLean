/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupAreaLaw
import LGTLean.Examples.StrongCouplingAreaLawUntruncated
import LGTLean.Gauge.Lattices.HypercubicOpen
import LGTLean.Gauge.Lattices.HypercubicTorusBridgeless
import LGTLean.Gauge.PathNodup
import LGTLean.Models.YangMills.GaugeAlgebraEntropy
import LGTLean.Models.YangMills.PlaquetteCut
import LGTLean.Reduction.ProductVacuum.CutAreaLaw

/-!
# The area law at strong coupling for a compact gauge group in any dimension

Let `H = Σ_e a_e E_e² + Σ_p (β_p tr W_p + β̄_p tr W_p†)` be the Hamiltonian of the pure theory of a
compact group of `N × N` matrices, without a cutoff, on a finite lattice. Let every plaquette have
four different links, let a link belong to at most `d ≥ 1` plaquettes, let `Δ ≤ a_e c` for the gap
`c` of the electric energy of a link, and `|β_p| ≤ B`. If

`640 e d² N² B ≤ Δ`, `e = exp 1`,

then there is a normalized gauge-invariant ground vector `Ω` with the gap `(4/5) Δ` on all states,
and for every set `A` of links the sum of its Schmidt coefficients for the cut along `A` is at most
`exp(|∂A|/(16 d))` and its entropy on `A` is at most `|∂A|/(8 d)`, with `∂A` the links of `A` in a
common plaquette with a link outside `A`
(`LGT.YangMills.IsLinkBasis.exists_groundVector_expansion`). **There is no assumption on the
geometry of the lattice**, in particular none on the dimension of space.

For `SU(N)` with the Kogut–Susskind couplings the condition is `640 e d² N² ≤ g⁴ C_F`, and on a
hypercubic lattice of dimension `D` it is `2560 e (D - 1)² N² ≤ g⁴ C_F`.

**Scope.** The theorem is about strong coupling at a fixed lattice spacing. The condition is
sufficient and not sharp. For the square lattice, `D = 2`, the planar theorem of
`LGTLean/Examples/CompactGroupAreaLaw.lean` has the weaker condition `20 N ≤ g⁴ C_F`. Nothing is
said about smaller `g` or about a continuum limit.

*Proof.* The argument is that of `docs/conjectures/area_law_expansion_nonabelian.md`. Between
finitely many states of the links the ground vector is a dressed vacuum, with a dressing `T` that is
small for `p = 2`. For each `A` the same `T` is estimated in the trace norm across the cut, in which
the plaquettes are bounded by `8 N² B` whatever the number of states
(`LGTLean/Models/YangMills/PlaquetteCut.lean`). This gives the bounds
(`LGTLean/Reduction/ProductVacuum/CutAreaLaw.lean`), and they pass to the limit.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy
  LGT.StrongCoupling
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

/-! ### The entropy from the finite sections -/

/-- **The entropy without a cutoff from the sums of the Schmidt coefficients of the finite
sections**: if these are at most `e^t` for a unit vector `Ω`, its entropy is at most `2 t`. -/
theorem BoxEntropy.configEntropy_le_of_cutNorm_le {E κ : Type*} [Fintype E] [DecidableEq E]
    [DecidableEq κ] {Ω : ℓ²(E → κ, ℂ)} (hΩ : ‖Ω‖ = 1) {A : Finset E} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ K : Finset κ, ProductVacuum.cutNorm A (restrictVector K Ω) ≤ Real.exp t) :
    configEntropy Ω A ≤ ENNReal.ofReal (2 * t) := by
  have hconst : Tendsto (fun K : Finset κ ↦ fun _ : E ↦ K) atTop atTop :=
    tendsto_atTop.2 fun s ↦ by
      filter_upwards [eventually_ge_atTop (Finset.univ.biUnion s)] with K hK e
      exact (Finset.subset_biUnion_of_mem s (Finset.mem_univ e)).trans hK
  have h1 := (tendsto_regionEntropy_boxState hΩ A).comp hconst
  have hn := (tendsto_norm_cut_box Ω).comp hconst
  rw [hΩ] at hn
  have h2 : Tendsto (fun K : Finset κ ↦ ENNReal.ofReal (2 * t + -2 *
      Real.log ‖cut (Set.range (boxConfig fun _ : E ↦ K)) Ω‖)) atTop
        (𝓝 (ENNReal.ofReal (2 * t))) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp hn).const_mul (-2)
      |>.const_add (2 * t)
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [hn.eventually_const_lt zero_lt_one] with K hK
  refine ENNReal.ofReal_le_ofReal ?_
  have hK' : 0 < ‖cut (Set.range (boxConfig fun _ : E ↦ K)) Ω‖ := hK
  have h3 : ‖cut (Set.range (boxConfig fun _ : E ↦ K)) Ω‖ =
      ‖WithLp.toLp 2 (WithLp.ofLp (restrictVector K Ω))‖ := by
    rw [← boxIncl_boxRestr, LinearIsometry.norm_map]
    rfl
  have h4 : ‖cut (Set.range (boxConfig fun _ : E ↦ K)) Ω‖ ≤ 1 := hΩ ▸ norm_cut_apply_le _ Ω
  have h5 := regionEntropy_normalize_le (A := A) h3 hK' h4 ht (h K)
  refine le_trans (le_of_eq ?_) h5
  change regionEntropy (boxState Ω fun _ : E ↦ K) A = _
  congr 1
  rw [boxState, Complex.ofReal_inv]
  rfl

namespace YangMills

open ProductVacuum RepFunctions

section General

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {a : E → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}
  {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]

/-! ### The ground vector at a cutoff -/

omit [DecidableEq ι] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
open Classical in
/-- **The ground vector between finitely many states of the links**, with the gap and the bound of
the sum of its Schmidt coefficients for every cut. The constants do not depend on the states. -/
theorem IsLinkBasis.exists_cutoff_groundVector_cutNorm_le [DecidableEq κ]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hc : 0 < c) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1)
    {Δ v : ℝ} {k d : ℕ}
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq (fun p ↦ (ρ : ℂ)⁻¹ * β p) c Δ v k d)
    (hcut : ∀ (s : Finset κ) (ho : o ∈ s) p (A : Finset E) (f : Config (fun _ : E ↦ s) → ℂ),
      excNorm (cutSeminorm (fun _ : E ↦ s) A) (fun _ : E ↦ (⟨o, ho⟩ : s))
          ((cutoffInteraction Λ b s plaq fun p ↦ (ρ : ℂ)⁻¹ * β p).term p *ᵥ f) ≤
        √2 ^ k * v * excNorm (cutSeminorm (fun _ : E ↦ s) A) (fun _ : E ↦ (⟨o, ho⟩ : s)) f)
    {N : ℕ} (hN : ∀ e, (Finset.univ.filter fun e' ↦
      ∃ p, e ∈ (plaq p).2.links ∧ e' ∈ (plaq p).2.links).card ≤ N) (hρN : ρ * N < 1)
    (s : Finset κ) (ho : o ∈ s) :
    ∃ (E₀ : ℝ) (χ : Config (fun _ : E ↦ s) → ℂ), ‖WithLp.toLp 2 χ‖ = 1 ∧
      (Matrix.of fun z y ↦ (pureBasis b V E).repr (pureHamiltonian T Λ a plaq β
        (pureBasis b V E (cutoffIndex V s y))) (cutoffIndex V s z)) *ᵥ χ = (E₀ : ℂ) • χ ∧
      (∀ φ : Config (fun _ : E ↦ s) → ℂ, E₀ * ‖WithLp.toLp 2 φ‖ ^ 2 + linkGap Δ v k d *
          (‖WithLp.toLp 2 φ‖ ^ 2 - ‖star χ ⬝ᵥ φ‖ ^ 2) ≤
        (star φ ⬝ᵥ ((Matrix.of fun z y ↦ (pureBasis b V E).repr (pureHamiltonian T Λ a plaq β
          (pureBasis b V E (cutoffIndex V s y))) (cutoffIndex V s z)) *ᵥ φ)).re) ∧
      ∀ A : Finset E, cutNorm A (WithLp.toLp 1 χ) ≤
        Real.exp (ρ / (k * (1 - ρ * N)) * (termBoundary (fun p ↦ (plaq p).2.links) A).card) := by
  have hcρ : ‖fun _ : P ↦ (ρ : ℂ)‖ ≤ ρ := (pi_norm_le_iff_of_nonneg hρ0.le).2 fun _ ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  have h := (hb.isWeakPerturbationL2 hs hc s ho).isWeakPerturbationIn
  have hT := h.isClusterSolution_dressing (hcρ.trans_lt hρ)
  have hDv := (hT.isDressing (h.withCouplings (hcρ.trans hρ.le))).isDressedVacuum
  rw [← cutoffHamiltonian_eq_of (Λ := Λ) (a := a) (plaq := plaq) (β := β) hb.casimir_eq s,
    cutoffHamiltonian, ← coupled_cutoffInteraction (β := β) s hρ0.ne']
  obtain ⟨r, hr1, hr2, hr3⟩ := hDv.exists_unit_groundVector (by
    rw [coupled_cutoffInteraction s hρ0.ne']
    exact isHermitian_cutoffHamiltonian Λ s μ hD hU hb.haarInner_eq ev a plaq β)
  refine ⟨_, _, hr1, hr2, hr3, fun A ↦ ?_⟩
  exact h.cutNorm_le_boundary (hcut s ho · A) (D := N) (by convert hN) hρ0 hρ hρN hcρ
    (χ := WithLp.toLp 2 _) hr1 (r := r) fun x ↦ rfl

/-! ### The limit -/

omit [DecidableEq ι] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
open Classical in
/-- **The sum of the Schmidt coefficients of the ground vector without a cutoff.** -/
theorem IsLinkBasis.cutNorm_groundVector_le [DecidableEq κ]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hc : 0 < c) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1)
    {Δ v : ℝ} {k d : ℕ}
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq (fun p ↦ (ρ : ℂ)⁻¹ * β p) c Δ v k d)
    (hcut : ∀ (s : Finset κ) (ho : o ∈ s) p (A : Finset E) (f : Config (fun _ : E ↦ s) → ℂ),
      excNorm (cutSeminorm (fun _ : E ↦ s) A) (fun _ : E ↦ (⟨o, ho⟩ : s))
          ((cutoffInteraction Λ b s plaq fun p ↦ (ρ : ℂ)⁻¹ * β p).term p *ᵥ f) ≤
        √2 ^ k * v * excNorm (cutSeminorm (fun _ : E ↦ s) A) (fun _ : E ↦ (⟨o, ho⟩ : s)) f)
    {N : ℕ} (hN : ∀ e, (Finset.univ.filter fun e' ↦
      ∃ p, e ∈ (plaq p).2.links ∧ e' ∈ (plaq p).2.links).card ≤ N) (hρN : ρ * N < 1) {E₀ : ℝ}
    {Ω : ℓ²((V → Unit) × (E → κ), ℂ)}
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ a plaq β) E₀ Ω)
    {I : ℓ²((V → Unit) × (E → κ), ℂ) →ₗᵢ[ℂ] ConfigL2 E κ}
    (hI : ∀ x, I (toL2 (pureBasis b V E) x) = toL2 (configBasis b V E) x) (A : Finset E)
    (K : Finset κ) :
    cutNorm A (restrictVector K (I Ω)) ≤
      Real.exp (ρ / (k * (1 - ρ * N)) * (termBoundary (fun p ↦ (plaq p).2.links) A).card) := by
  have hw := (hb.isWeakPerturbationL2 hs hc {o} (Finset.mem_singleton_self o)).toIsWeakCoupling
  choose Es χ hχ hE hgap hχA using fun s : LinkCutoff o ↦
    hb.exists_cutoff_groundVector_cutNorm_le (V := V) hc hρ0 hρ hs hcut hN hρN s.val s.property
  have hδ : 0 < linkGap Δ v k d := hw.gapConstant_pos
  have hrange : ∀ q, ∀ᶠ s : LinkCutoff o in atTop,
      q ∈ Set.range (cutoffIndex V (E := E) s.val) := fun q ↦ by
    filter_upwards [eventually_ge_atTop (⟨insert o (Finset.univ.image q.2),
      Finset.mem_insert_self _ _⟩ : LinkCutoff o)] with s hsq
    refine ⟨fun e ↦ ⟨q.2 e, hsq (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ e)))⟩, ?_⟩
    exact Prod.ext (Subsingleton.elim _ _) rfl
  have hev := eventually_gap_of_truncation (b := pureBasis b V E)
    (H := pureHamiltonian T Λ a plaq β) (l := atTop) (fun s : LinkCutoff o ↦ cutoffIndex V s.val)
    hrange (χ := χ) (E := Es) (δ := linkGap Δ v k d) hgap
  have hlim := hΩ.tendsto_norm_inner
    (fun s : LinkCutoff o ↦ (norm_finiteL2 (cutoffIndex V s.val) (χ s)).trans (hχ s))
    (fun s ↦ hΩ.le_truncated_energy _ (hχ s) (hE s)) hδ hev
  have hket : ∀ q, I (ketL2 q) = ketL2 q.2 := fun q ↦ by
    have h2 : pureBasis b V E q = configBasis b V E q.2 := by
      rw [configBasis_apply]
      congr 1
    rw [← toL2_basis_eq_ketL2 (b := pureBasis b V E), hI, h2, toL2_basis_eq_ketL2]
  have hfin : ∀ s : LinkCutoff o, I (finiteL2 (cutoffIndex V s.val) (χ s)) =
      finiteL2 (windowEmb E s.val) (χ s) := fun s ↦ by
    simp only [finiteL2, map_sum, map_smul, hket]
    rfl
  refine cutNorm_restrictVector_le_of_tendsto (l := (atTop : Filter (LinkCutoff o)))
    ((I.norm_map Ω).trans hΩ.norm_eq_one) (K := fun s ↦ s.val) (χ := χ) hχ ?_ (fun s ↦ hχA s A) ?_
  · refine hlim.congr fun s ↦ ?_
    rw [← hfin, I.inner_map_map]
  · filter_upwards [eventually_ge_atTop (⟨insert o K, Finset.mem_insert_self _ _⟩ :
      LinkCutoff o)] with s hsK
    exact (Finset.subset_insert _ _).trans hsK

/-! ### The theorem -/

open Classical in
/-- **The conclusions of the strict area law at strong coupling**, for the Hamiltonian
`H = Σ_e a_e E_e² + Σ_p (β_p tr W_p + β̄_p tr W_p†)`, a normalized vector `Ω`, a number `E₀`, an
energy `Δ` and a number `d`. The boundary `∂A` of a set `A` of links consists of the links of `A` in
a common plaquette with a link outside `A`. -/
structure IsLinkBasis.IsAreaLawGroundVector (hb : IsLinkBasis μ hD hU T b ev o c)
    (Λ : Lattice V E) (a : E → ℝ) (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (Δ : ℝ) (d : ℕ)
    (Ω : ConfigL2 E κ) (E₀ : ℝ) : Prop where
  /-- `Ω` is normalized. -/
  norm_eq_one : ‖Ω‖ = 1
  /-- `Ω` is gauge invariant: there are no static charges. -/
  gauge_invariant : ∀ v g, vertexGaugeL2 b Λ v g Ω = Ω
  /-- `H Ω = E₀ Ω`. -/
  eigen : ∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω k +
    (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) Ω k = E₀ * Ω k
  /-- `E₀` is the lowest energy on all states, with or without static charges, with the gap
  `(4/5) Δ` above it. -/
  gap : ∀ y, E₀ * ‖toL2 (configBasis b V E) y‖ ^ 2 + 4 / 5 * Δ *
      (‖toL2 (configBasis b V E) y‖ ^ 2 - ‖⟪Ω, toL2 (configBasis b V E) y⟫_ℂ‖ ^ 2) ≤
    energyForm (fun k ↦ ∑ e, a e * ev (k e))
      (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (toL2 (configBasis b V E) y)
  /-- Every normalized vector with `H Ω' = E₀ Ω'` is `z Ω` with `|z| = 1`. -/
  unique : ∀ Ω' : ConfigL2 E κ, ‖Ω'‖ = 1 →
    (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω' k +
      (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) Ω' k = E₀ * Ω' k) →
    ∃ z : ℂ, ‖z‖ = 1 ∧ Ω' = z • Ω
  /-- The sum of the Schmidt coefficients for the cut along `A` is at most `exp(|∂A|/(16 d))`, for
  the restriction of `Ω` to any finite set `K` of states of the links. -/
  cutNorm_le : ∀ (A : Finset E) (K : Finset κ), cutNorm A (restrictVector K Ω) ≤
    Real.exp ((termBoundary (fun p ↦ (plaq p).2.links) A).card / (16 * d))
  /-- The entropy of `Ω` on `A`, in the tensor product of the spaces of the links, is at most
  `|∂A|/(8 d)`. -/
  configEntropy_le : ∀ A : Finset E, configEntropy Ω A ≤
    ENNReal.ofReal ((termBoundary (fun p ↦ (plaq p).2.links) A).card / (8 * d))
  /-- The entropy of `Ω` for the algebra of the gauge-invariant operators on `A` is at most
  `|∂A|/(8 d)`. -/
  algebraEntropy_le : ∀ A : Finset E, algebraEntropy (gaugeAlgebra b Λ A) Ω ≤
    ENNReal.ofReal ((termBoundary (fun p ↦ (plaq p).2.links) A).card / (8 * d))

/-- **The area law at strong coupling for a compact gauge group on any finite lattice, without a
cutoff.** Let every plaquette have four different links, let a link belong to at most `d ≥ 1`
plaquettes, let `0 < Δ ≤ a_e c` and `|β_p| ≤ B`, and let `640 e d² N² B ≤ Δ`, with `N ≥ 1` the size
of the matrices. Then there are a normalized gauge-invariant vector `Ω` and a number `E₀` with
`H Ω = E₀ Ω`, the gap `(4/5) Δ` on all states, with or without static charges, and `Ω` unique up to
a phase, such that for every set `A` of links the sum of the Schmidt coefficients of `Ω` is at most
`exp(|∂A|/(16 d))` and the entropy of `Ω` on `A` is at most `|∂A|/(8 d)`, both in the tensor product
of the spaces of the links and for the algebra of the gauge-invariant operators on `A`. The precise
statements are the fields of `LGT.YangMills.IsLinkBasis.IsAreaLawGroundVector`.

The gap is not a hypothesis, and there is no assumption on the geometry of the lattice. The
condition is one of strong coupling at a fixed lattice spacing, sufficient and not sharp. On the
square lattice the planar theorem `LGT.YangMills.IsLinkBasis.exists_groundVector_configEntropy_le`
has a weaker condition. -/
theorem IsLinkBasis.exists_groundVector_expansion [Nonempty n]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) (hc : 0 < c)
    (hp : ∀ p, (plaq p).2.linkList.Nodup) (h4 : ∀ p, (plaq p).2.links.card = 4) {d : ℕ}
    (hd1 : 1 ≤ d) (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)
    {Δ B : ℝ} (hΔ : 0 < Δ) (ha : ∀ e, Δ ≤ a e * c) (hB : 0 ≤ B) (hβ : ∀ p, ‖β p‖ ≤ B)
    (hstrong : 640 * Real.exp 1 * d ^ 2 * (Fintype.card n : ℝ) ^ 2 * B ≤ Δ) :
    ∃ (Ω : ConfigL2 E κ) (E₀ : ℝ), hb.IsAreaLawGroundVector Λ a plaq β Δ d Ω E₀ := by
  classical
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hN1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
  set N : ℝ := (Fintype.card n : ℝ) with hNdef
  set ρ : ℝ := 1 / (8 * d) with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρ : ρ < 1 := by
    rw [hρdef, div_lt_one (by positivity)]
    linarith
  have hρB : ∀ p, ‖(ρ : ℂ)⁻¹ * β p‖ ≤ B / ρ := fun p ↦ by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ0.le, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hβ p) hρ0.le
  have hBρ : 0 ≤ B / ρ := div_nonneg hB hρ0.le
  have hs : IsStrongCoupling Λ (Fintype.card n) a plaq (fun p ↦ (ρ : ℂ)⁻¹ * β p) c Δ
      (2 * N ^ 2 * (B / ρ)) 4 d :=
    { pos := hΔ
      le_link := ha
      nonneg := by positivity
      plaquette_le := fun p ↦ by
        calc 2 * ‖(ρ : ℂ)⁻¹ * β p‖ * N ≤ 2 * (B / ρ) * N ^ 2 := by
              gcongr
              exacts [hρB p, le_self_pow₀ hN1 two_ne_zero]
          _ = _ := by ring
      one_le := by norm_num
      length_le := fun p ↦ by
        have h2 := List.toFinset_card_of_nodup (hp p)
        rw [← Lattice.Path.links_eq_toFinset_linkList, h4 p, Lattice.Path.linkList,
          List.length_map, Lattice.Path.length_steps] at h2
        exact h2.ge
      card_le := hd
      weak := by
        have h1 : √2 ^ 4 = (4 : ℝ) := by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt zero_le_two]
          norm_num
        rw [h1]
        refine le_trans (le_of_eq ?_) hstrong
        rw [hρdef]
        push_cast
        field_simp
        ring }
  have hcard : ∀ e, (Finset.univ.filter fun e' ↦
      ∃ p, e ∈ (plaq p).2.links ∧ e' ∈ (plaq p).2.links).card ≤ 4 * d := fun e ↦ by
    calc _ ≤ ((Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).biUnion
          fun p ↦ (plaq p).2.links).card := Finset.card_le_card fun e' he' ↦ by
            obtain ⟨p, h1, h2⟩ := (Finset.mem_filter.1 he').2
            exact Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, h1⟩, h2⟩
      _ ≤ (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card * 4 :=
          Finset.card_biUnion_le_card_mul _ _ _ fun p _ ↦ (h4 p).le
      _ ≤ d * 4 := Nat.mul_le_mul_right 4 (hd e)
      _ = 4 * d := mul_comm _ _
  have hρN : ρ * ((4 * d : ℕ) : ℝ) = 1 / 2 := by
    rw [hρdef]
    push_cast
    field_simp
    norm_num
  have hcoef : ρ / ((4 : ℕ) * (1 - ρ * ((4 * d : ℕ) : ℝ))) = 1 / (16 * d) := by
    rw [hρN, hρdef]
    push_cast
    field_simp
    norm_num
  have ha' : ∀ e, 0 < a e := fun e ↦ pos_of_mul_pos_left (hΔ.trans_le (ha e)) hc.le
  obtain ⟨E₀, Ω, hΩ⟩ := hb.exists_isGroundVector (V := V) (E := E) (Λ := Λ) (a := a) (plaq := plaq)
    (β := β) hc.le ha'
  obtain ⟨I, hI⟩ := exists_isometry_configBasis (V := V) (E := E) b
  obtain ⟨h1, h2, h3, h5⟩ := hb.groundVector_of_gap hΩ (hb.gaugeL2_groundVector hT hc hρ0 hρ hs hΩ)
    (hb.gap_groundVector hc hρ0 hρ hs hΩ) hI
  have hgap : 4 / 5 * Δ ≤ linkGap Δ (2 * N ^ 2 * (B / ρ)) 4 d := by
    refine le_trans (le_of_eq ?_) hs.le_linkGap
    norm_num
    ring
  have hgap' : ∀ y, E₀ * ‖toL2 (configBasis b V E) y‖ ^ 2 + 4 / 5 * Δ *
      (‖toL2 (configBasis b V E) y‖ ^ 2 - ‖⟪I Ω, toL2 (configBasis b V E) y⟫_ℂ‖ ^ 2) ≤
      energyForm (fun k ↦ ∑ e, a e * ev (k e))
        (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (toL2 (configBasis b V E) y) := fun y ↦ by
    refine le_trans ?_ (h5 y)
    have h6 : 0 ≤ ‖toL2 (configBasis b V E) y‖ ^ 2 -
        ‖⟪I Ω, toL2 (configBasis b V E) y⟫_ℂ‖ ^ 2 := by
      have h7 := norm_inner_le_norm (𝕜 := ℂ) (I Ω) (toL2 (configBasis b V E) y)
      rw [h1, one_mul] at h7
      exact sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) h7 2)
    gcongr
  have hground : FluxTail.IsGappedGroundState (fun k : E → κ ↦ ∑ e, a e * ev (k e))
      (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (I Ω) E₀ (4 / 5 * Δ) := by
    refine ⟨h1, h3, fun y hy hy0 ↦ ?_⟩
    obtain ⟨x, rfl⟩ := exists_toL2_eq (J := configBasis b V E) hy
    have h6 := hgap' x
    rw [hy0, norm_zero, energyForm] at h6
    linarith
  have hcut : ∀ (A : Finset E) (K : Finset κ), cutNorm A (restrictVector K (I Ω)) ≤
      Real.exp ((termBoundary (fun p ↦ (plaq p).2.links) A).card / (16 * d)) := fun A K ↦ by
    have h6 := hb.cutNorm_groundVector_le hc hρ0 hρ hs
      (fun s ho p A f ↦ hb.excNorm_cut_cutoffInteraction_le (β := fun p ↦ (ρ : ℂ)⁻¹ * β p) (hp p)
        (h4 p) (hρB p) s ho A f) hcard (by rw [hρN]; norm_num) hΩ hI A K
    rwa [hcoef, one_div_mul_eq_div] at h6
  have hent : ∀ A : Finset E, configEntropy (I Ω) A ≤
      ENNReal.ofReal ((termBoundary (fun p ↦ (plaq p).2.links) A).card / (8 * d)) := fun A ↦ by
    refine (BoxEntropy.configEntropy_le_of_cutNorm_le h1 (by positivity) (hcut A)).trans
      (le_of_eq ?_)
    congr 1
    field_simp
    ring
  exact ⟨I Ω, E₀,
    { norm_eq_one := h1
      gauge_invariant := h2
      eigen := h3
      gap := hgap'
      unique := fun Ω' h1' h3' ↦ by
        have hz := hground.eq_smul (by positivity) h3'
        refine ⟨⟪I Ω, Ω'⟫_ℂ, ?_, hz⟩
        have h6 := congrArg norm hz
        rwa [norm_smul, h1, h1', mul_one, eq_comm] at h6
      cutNorm_le := hcut
      configEntropy_le := hent
      algebraEntropy_le := fun A ↦ (hb.algebraEntropy_gaugeAlgebra_le Λ h1 h2 A).trans (hent A) }⟩

end General

/-! ### `SU(N)` -/

section SpecialUnitary

variable {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
  (μ : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom n)}

/-- **The area law for `SU(N)` at strong coupling on any finite lattice, without a cutoff.** Let
`N ≥ 2`, let `H = (g²/2) Σ_e E_e² - (1/(2 g²)) Σ_p (tr U_p + tr U_p†)` on a finite lattice in which
every plaquette has four different links and every link belongs to at most `d ≥ 1` plaquettes, and
let `640 e d² N² ≤ g⁴ C_F`, `C_F = (N² - 1)/(2 N)`. Then the ground vector `Ω` of `H` is gauge
invariant and unique up to a phase, the gap above it is at least `(2/5) g² C_F` on all states, with
or without static charges, and for every set `A` of links the sum of the Schmidt coefficients of `Ω`
is at most `exp(|∂A|/(16 d))` and its entropy on `A` at most `|∂A|/(8 d)`, both in the tensor
product of the spaces `L²(SU(N))` and for the algebra of the gauge-invariant operators on `A`.

The orthonormal eigenbasis `b` of the electric energy of a link does not depend on the lattice or on
`g`. The condition is one of strong coupling at a fixed lattice spacing, sufficient and not sharp;
nothing is said about smaller `g` or about a continuum limit. -/
theorem exists_groundVector_expansion_specialUnitary (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)),
      ∀ {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
        {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {d : ℕ} {g : ℝ},
        (∀ p, (plaq p).2.linkList.Nodup) → (∀ p, (plaq p).2.links.card = 4) → 1 ≤ d →
        (∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d) →
        640 * Real.exp 1 * d ^ 2 * (Fintype.card n : ℝ) ^ 2 ≤ g ^ 4 * fundamentalCasimir n →
        ∃ (Ω : ConfigL2 E κ) (E₀ : ℝ), hb.IsAreaLawGroundVector Λ (fun _ ↦ g ^ 2 / 2) plaq
          (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) (g ^ 2 / 2 * fundamentalCasimir n) d Ω E₀ := by
  have hF : 0 < fundamentalCasimir n := fundamentalCasimir_pos
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  obtain ⟨κ, b, ev, o, hb⟩ := exists_isLinkBasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT (hasLinkGap_specialUnitary hT)
  refine ⟨κ, b, ev, o, hb, fun {V E P} _ _ _ _ _ {Λ plaq d g} hp h4 hd1 hd hg ↦ ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hg0 : g ≠ 0 := by
    rintro rfl
    have h1 : 0 < 640 * Real.exp 1 * d ^ 2 * (Fintype.card n : ℝ) ^ 2 := by positivity
    norm_num at hg
    linarith
  have hg2 : 0 < g ^ 2 := by positivity
  refine hb.exists_groundVector_expansion hT hF hp h4 hd1 hd (B := 1 / (2 * g ^ 2))
    (by positivity) (fun _ ↦ le_rfl) (by positivity) (fun _ ↦ le_of_eq ?_) ?_
  · rw [norm_neg, norm_div, norm_one, norm_mul, norm_pow, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_eq_abs, sq_abs]
  · rw [mul_one_div, div_le_iff₀ (by positivity)]
    calc _ ≤ g ^ 4 * fundamentalCasimir n := hg
      _ = _ := by ring

/-- **The area law for `SU(N)` at strong coupling on the hypercubic lattices of dimension `D ≥ 2`,
without a cutoff.** Let `N ≥ 2` and `2560 e (D - 1)² N² ≤ g⁴ C_F`. For every `L`, on the open
lattice `{0, …, L - 1}^D`, and for every `L ≥ 2` on the periodic lattice `(ℤ/L)^D`, the
Kogut–Susskind Hamiltonian of `LGT.YangMills.exists_groundVector_expansion_specialUnitary` has a
gauge-invariant ground vector, unique up to a phase, with the gap `(2/5) g² C_F` on all states. For
every set `A` of links the sum of its Schmidt coefficients is at most `exp(|∂A|/(32 (D - 1)))` and
its entropy on `A` is at most `|∂A|/(16 (D - 1))`. The bounds do not depend on `L`.

On the periodic lattice with `L = 2` two neighbours are joined by two links, and the four links of a
plaquette are still different, which is what is used. For `D = 2` the planar theorem
`LGT.YangMills.exists_configEntropy_le_specialUnitary` has the weaker condition
`20 N ≤ g⁴ C_F`. -/
theorem exists_groundVector_hypercubic_specialUnitary (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D)
    {g : ℝ} (hg : 2560 * Real.exp 1 * ((D : ℝ) - 1) ^ 2 * (Fintype.card n : ℝ) ^ 2 ≤
      g ^ 4 * fundamentalCasimir n) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)),
      (∀ L : ℕ, ∃ (Ω : ConfigL2 (HypercubicOpenLink L D) κ) (E₀ : ℝ),
        hb.IsAreaLawGroundVector (hypercubicOpen L D) (fun _ ↦ g ^ 2 / 2)
          (hypercubicOpenSquares L D) (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2)))
          (g ^ 2 / 2 * fundamentalCasimir n) (2 * (D - 1)) Ω E₀) ∧
      ∀ (L : ℕ) [NeZero L], 2 ≤ L →
        ∃ (Ω : ConfigL2 ((Fin D → ZMod L) × Fin D) κ) (E₀ : ℝ),
          hb.IsAreaLawGroundVector (hypercubicTorus L D) (fun _ ↦ g ^ 2 / 2)
            (hypercubicSquares L D) (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2)))
            (g ^ 2 / 2 * fundamentalCasimir n) (2 * (D - 1)) Ω E₀ := by
  obtain ⟨κ, b, ev, o, hb, H⟩ := exists_groundVector_expansion_specialUnitary μ hT
  have hg' : 640 * Real.exp 1 * ((2 * (D - 1) : ℕ) : ℝ) ^ 2 * (Fintype.card n : ℝ) ^ 2 ≤
      g ^ 4 * fundamentalCasimir n := by
    refine le_trans (le_of_eq ?_) hg
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  refine ⟨κ, b, ev, o, hb, fun L ↦ ?_, fun L _ hL ↦ ?_⟩
  · refine H (fun p ↦ Lattice.Path.nodup_linkList_of_card ?_)
      (fun p ↦ card_links_hypercubicOpenPlaquette p.val) (by omega)
      card_filter_mem_links_hypercubicOpenSquares_le hg'
    exact (card_links_hypercubicOpenPlaquette p.val).trans
      (by simp [hypercubicOpenSquares, hypercubicOpenPlaquette, Lattice.Path.length])
  · have _ : Fact (1 < L) := ⟨hL⟩
    refine H (fun p ↦ Lattice.Path.nodup_linkList_of_card ?_) card_links_hypercubicSquares
      (by omega) card_filter_mem_links_hypercubicSquares_le hg'
    exact (card_links_hypercubicSquares p).trans
      (by simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length])

end SpecialUnitary

end YangMills

end LGT

end
