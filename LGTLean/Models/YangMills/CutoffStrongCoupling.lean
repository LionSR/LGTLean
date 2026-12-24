/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PathNodup
import LGTLean.Models.YangMills.CutoffSpectrum
import LGTLean.Models.YangMills.MassGapSpectrum

/-!
# Mass gap and confinement at strong coupling at every cutoff, for a compact gauge group

Let `F` be a gauge-invariant cutoff of the links that contains the constants, for example the
functions with `E² ≤ r`, `r ≥ 0`. For the Hamiltonian
`H = Σ_e a_e E_e² + Σ_p (β_p Tr U_p + β̄_p Tr U_p†)` at strong coupling
(`LGT.YangMills.IsStrongCoupling`) and the constant `δ` of the theory without a truncation:

* **mass gap**: on the gauge-invariant states of the cutoff the second min–max value exceeds the
  first by at least `δ·girth(Λ)`, if there are two independent such states
  (`LGT.YangMills.add_girth_le_minMaxValue_cutoff`);
* **linear confinement**: with static charges at `x` and `y` that carry a nontrivial central charge,
  the lowest energy exceeds that of the pure theory with the same cutoff by at least `δ R`, `R` the
  distance (`LGT.YangMills.add_dist_le_minMaxValue_cutoff_static`).

On the hypercubic torus `LGT.YangMills.hypercubic_gap_cutoff` puts this together with the
convergence of `LGTLean/Models/YangMills/CutoffSpectrum.lean`: for every compact gauge group with a
link gap the gaps of the truncated theories converge to the gap of the theory without a truncation,
at every coupling, and at strong coupling all of them are at least `4 δ`.

The proof is that of `LGTLean/Models/YangMills/MassGap.lean` with the cutoff kept fixed. The
statements are about a finite lattice of fixed spacing, not about the continuum theory.

Source of the Hamiltonian: arXiv:1503.02312v2, `eq:KS_Ham` (line 699); of the strong-coupling
picture: lines 1095–1157. The bounds with the magnetic term and a cutoff are ours.
-/

open Matrix ManyBody MeasureTheory Filter
open scoped TensorProduct Topology

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {Λ : Lattice V E}
  {P : Type*} [Fintype P] {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]

omit [DecidableEq V] [Fintype V] in
/-- The states of a cutoff are the states of the configurations of an adapted basis. -/
theorem range_lTensor_cutoffState_eq {κ : Type} {b : Module.Basis κ ℂ (Space D)}
    {s : Finset κ} {F : Submodule ℂ (Space D)} (hF : Submodule.span ℂ (b '' s) = F) :
    LinearMap.range ((cutoffState E b s).lTensor (⨂[ℂ] v, MM v)) = cutoffStates E MM F := by
  classical
  refine le_antisymm ?_ fun x hx ↦ cutoffStates_induction
    (p := fun x ↦ x ∈ LinearMap.range ((cutoffState E b s).lTensor (⨂[ℂ] v, MM v)))
    (fun _ _ ↦ add_mem) (fun m f hf ↦ ?_) hx
  · rintro _ ⟨x, rfl⟩
    induction x with
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul m f =>
      rw [LinearMap.lTensor_tmul, cutoffState, configEmb_apply, TensorProduct.tmul_sum]
      refine Submodule.sum_mem _ fun y _ ↦ ?_
      rw [TensorProduct.tmul_smul]
      refine Submodule.smul_mem _ _ (tmul_tprod_mem_cutoffStates m fun e ↦ ?_)
      rw [← hF]
      exact Submodule.subset_span ⟨_, (y e).property, rfl⟩
  · obtain ⟨g, hg⟩ : PiTensorProduct.tprod ℂ f ∈ LinearMap.range (cutoffState E b s) := by
      refine tprod_mem_range_configEmb fun e ↦ ?_
      have h2 : Set.range (fun j : s ↦ b j) = b '' s := by
        ext x
        simp
      rw [h2, hF]
      exact hf e
    exact ⟨m ⊗ₜ[ℂ] g, by rw [LinearMap.lTensor_tmul, hg]⟩

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ unitaryGroup n ℂ} [DecidableEq ι]
  {κM : V → Type*} [∀ v, Fintype (κM v)] {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)}
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))} {a : E → ℝ} {β : P → ℂ}
  {plaq : P → Σ x : V, Λ.Path x x} {c C Δ v : ℝ} {k d : ℕ} {F : Submodule ℂ (Space D)}

/-- The lowest min–max value on the gauge-invariant states of a cutoff is at most the energy of the
dressed vacuum of the cutoff. -/
theorem IsDressedCutoff.minMaxValue_cutoff_le {δ E₁ : ℝ} {κ : Type} [DecidableEq κ]
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {s : Finset κ} {o : s} {S : (CutoffMatrix E s)ˣ}
    (hd : IsDressedCutoff Λ T μ hD hU a plaq β δ F b ev s o S E₁) (hT : IsColourBasis T)
    (ha : ∀ e, 0 ≤ a e) :
    minMaxValue (noMatterBasis V) μ (couplingHamiltonian Λ (noMatter V D) T a β plaq)
      ((system Λ (noMatter V D)).physical ⊓ cutoffStates E (fun _ : V ↦ ℂ) F) 0 ≤ E₁ := by
  refine csInf_le (bddBelow_rayleighBounds_of_nonneg hD hU hT ha _ 0) ?_
  have hb := hd.isAdaptedBasis
  rw [rayleighBounds_eq _ μ hD hU hb.haarInner_eq]
  have hJ := basisInner_lTensor_configEmb_configEmb (fun _ : E ↦ b)
    (fun _ ↦ (Subtype.val_injective : Function.Injective (Subtype.val : s → κ)))
      (Basis.piTensorProduct (noMatterBasis V))
  refine mem_minMaxBoundsOn_zero (Submodule.mem_inf.2
    ⟨hd.dressing.dressed_mem_physical (fun _ ↦ gaugeLink D)
    (noMatter V D) (leftRight_eq_sum_cutoffGauge Λ hb hd.isCutoff)
    (fixesVacuum_cutoffGauge Λ hb hT hd.constant hd.vacuum) map_noMatter_charge, by
      rw [← range_lTensor_cutoffState_eq hb.span_eq]
      exact LinearMap.mem_range_self _ _⟩) (fun h ↦ ?_) ?_
  · have h2 := lTensor_injective_of_injective
      (configEmb_injective (fun _ : E ↦ b) fun _ ↦ Subtype.val_injective)
      (h.trans (map_zero _).symm)
    rw [← TensorProduct.tmul_zero (Config (fun _ : E ↦ s) → ℂ)
      (Basis.piTensorProduct (noMatterBasis V) fun _ ↦ ())] at h2
    exact hd.dressing.dressed_ne_zero
      (tmul_right_injective_of_ne_zero (Module.Basis.ne_zero _ _) h2)
  · refine (basisInner_couplingHamiltonian (noMatter V D) (noMatterBasis V) s hb.casimir_eq
      _ _).trans ?_
    rw [LinearMap.lTensor_tmul, Matrix.mulVecLin_apply, hd.dressing.mulVec_eq,
      TensorProduct.tmul_smul, map_smul, smul_eq_mul]
    exact congrArg (_ * ·) (hJ _ _).symm

omit [μ.IsOpenPosMeasure] in
/-- **Eigenvectors from a Rayleigh bound at a cutoff.** -/
theorem IsDressedCutoff.exists_eigenvectors {δ E₁ : ℝ} {κ : Type} [DecidableEq κ]
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {s : Finset κ} {o : s} {S : (CutoffMatrix E s)ˣ}
    (hd : IsDressedCutoff Λ T μ hD hU a plaq β δ F b ev s o S E₁) (hT : IsColourBasis T) {m : ℕ}
    {e : ℝ} (he : e ∈ rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq)
      ((system Λ matter).physical ⊓ cutoffStates E MM F) m) :
    ∃ Φ : Fin (m + 1) → (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ s) → ℂ),
      LinearIndependent ℂ Φ ∧ ∀ i, (cutoffState E b s).lTensor (⨂[ℂ] v, MM v) (Φ i) ∈
          (system Λ matter).physical ∧
        ∃ t : ℝ, (cutoffHamiltonian Λ b s ev a plaq β).mulVecLin.lTensor (⨂[ℂ] v, MM v) (Φ i) =
          (t : ℂ) • Φ i ∧ t ≤ e := by
  obtain ⟨W, hWL, hW, hb⟩ := he
  have hr := hd.right_invariant
  exact exists_eigenvectors_of_le_range hT (Or.inr rfl) hd.isAdaptedBasis hd.isCutoff
    (hWL.trans inf_le_left) hW (by
      rw [range_lTensor_cutoffState_eq hd.isAdaptedBasis.span_eq]; exact hWL.trans inf_le_right) hb

variable (hD hU) (hT : IsColourBasis T) (hc : HasLinkGap T c)
  (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d) (hF : IsCutoff F) (h1F : 1 ∈ F)

include hD hU hT hc hs hF h1F

/-- **The mass gap at strong coupling at every cutoff**, for a compact gauge group: on the
gauge-invariant states of the pure theory with the functions of every link in a gauge-invariant
cutoff `F`, the second min–max value of the Hamiltonian exceeds the first by at least
`δ·girth(Λ)`, if there are two independent states. -/
theorem add_girth_le_minMaxValue_cutoff
    {W : Submodule ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hW : W ≤ (system Λ (noMatter V D)).physical ⊓ cutoffStates E (fun _ : V ↦ ℂ) F)
    (hW2 : Module.finrank ℂ W = 2) :
    minMaxValue (noMatterBasis V) μ (couplingHamiltonian Λ (noMatter V D) T a β plaq)
        ((system Λ (noMatter V D)).physical ⊓ cutoffStates E (fun _ : V ↦ ℂ) F) 0 +
        linkGap Δ v k d * Λ.girth ≤
      minMaxValue (noMatterBasis V) μ (couplingHamiltonian Λ (noMatter V D) T a β plaq)
        ((system Λ (noMatter V D)).physical ⊓ cutoffStates E (fun _ : V ↦ ℂ) F) 1 := by
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hcas := casimir_eq_casimir hT' hT
  simp only [couplingHamiltonian, hcas]
  replace hc := hc.of_casimir_eq hcas
  refine le_csInf (rayleighBounds_nonempty _ μ hD hU _ hW hW2) fun e he ↦ ?_
  obtain ⟨κ, _, b, ev, s, o, S, E₁, hd⟩ :=
    exists_isDressedCutoff (hD := hD) (hU := hU) (μ := μ) hT' hTh hc hs hF h1F
  obtain ⟨Φ, hΦ, h⟩ := hd.exists_eigenvectors hT' he
  have hb := hd.isAdaptedBasis
  have hE := hd.minMaxValue_cutoff_le hT' fun e ↦ (hs.link_pos hc.pos e).le
  have key := add_le_of_linearIndependent_pair (E₁ := E₁) (Δ := linkGap Δ v k d * Λ.girth) hΦ
    (fun i ↦ by
      obtain ⟨hphys, t, ht, hte⟩ := h i
      refine ⟨t, ht, hte, hd.dressing.eq_or_add_mul_le (fun _ ↦ gaugeLink D) (noMatter V D)
        (fun _ ↦ Subtype.val_injective) (leftRight_eq_sum_cutoffGauge Λ hb hd.isCutoff)
        (noMatterBasis V) (fun Ψ' hΨ' m y hy hyo ↦ ?_) hphys (hΦ.ne_zero i) ht⟩
      rw [excited_eq_excitedLinks hd.vacuum]
      refine (excitedLinks_eq_empty_or_girth_le_of_gauss Λ (noMatter V D) (noMatterBasis V) hT'
        hb.casimir_eq hd.constant
        (fun v i ↦ gauss_noMatter_eq_zero_of_mem_physical Λ
          (exists_isOneParameter hD hU (T' i).property (hTh i)) hΨ' v) hy).resolve_left
          fun h0 ↦ ?_
      rw [← excited_eq_excitedLinks hd.vacuum, ProductVacuum.excited_eq_empty_iff] at h0
      exact hyo h0)
    fun _ ↦ hd.dressing.exists_eq_smul (Basis.piTensorProduct (noMatterBasis V))
  exact (add_le_add_left hE _).trans key

variable (bM matter) in
/-- **Linear confinement at strong coupling at every cutoff**, for a compact gauge group: if a
central element `z` acts on the matter of every vertex `v` by a number `χ v`, with `χ x ≠ 1` and
`χ v = 1` for `v ≠ x, y`, and every path from `x` to `y` has at least `R` links, the lowest energy
of the gauge-invariant states of the cutoff exceeds that of the pure theory with the same cutoff by
at least `δ R`, if there is such a state. -/
theorem add_dist_le_minMaxValue_cutoff_static {z : G} (hz : z ∈ Subgroup.center G) {χ : V → ℂ}
    (hχ : ∀ v (m : MM v), ((matter v).charge z : Module.End ℂ (MM v)) m = χ v • m) {x y : V}
    (hx : χ x ≠ 1) (hv : ∀ v, v ≠ x → v ≠ y → χ v = 1) {R : ℕ}
    (hR : ∀ p : Λ.Path x y, R ≤ p.length)
    (hne : (system Λ matter).physical ⊓ cutoffStates E MM F ≠ ⊥) :
    minMaxValue (noMatterBasis V) μ (couplingHamiltonian Λ (noMatter V D) T a β plaq)
        ((system Λ (noMatter V D)).physical ⊓ cutoffStates E (fun _ : V ↦ ℂ) F) 0 +
        linkGap Δ v k d * R ≤
      minMaxValue bM μ (couplingHamiltonian Λ matter T a β plaq)
        ((system Λ matter).physical ⊓ cutoffStates E MM F) 0 := by
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hcas := casimir_eq_casimir hT' hT
  simp only [couplingHamiltonian, hcas]
  replace hc := hc.of_casimir_eq hcas
  obtain ⟨Ψ, hΨ, hΨ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine le_csInf (rayleighBounds_nonempty bM μ hD hU _
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hΨ) (finrank_span_singleton hΨ0)) fun e he ↦ ?_
  obtain ⟨κ, _, b, ev, s, o, S, E₁, hd⟩ :=
    exists_isDressedCutoff (hD := hD) (hU := hU) (μ := μ) hT' hTh hc hs hF h1F
  obtain ⟨Φ, hΦ, h⟩ := hd.exists_eigenvectors hT' he
  have hb := hd.isAdaptedBasis
  have hE := hd.minMaxValue_cutoff_le hT' fun e ↦ (hs.link_pos hc.pos e).le
  obtain ⟨hphys, t, ht, hte⟩ := h 0
  have := hd.dressing.add_mul_le (fun _ ↦ gaugeLink D) matter (fun _ ↦ Subtype.val_injective)
    (leftRight_eq_sum_cutoffGauge Λ hb hd.isCutoff) (hs.linkGap_nonneg) bM (k := R)
    (fun Ψ' hΨ' m y hy ↦ by
      rw [excited_eq_excitedLinks hd.vacuum]
      refine (isFluxSupport_excitedLinks Λ matter bM hT' hb.casimir_eq hd.constant hΨ'
        hy).le_card_of_center Λ matter hT' hb.casimir_eq (fun j hj ↦ ?_) hz hχ hx hv hR
      refine (hc.le_of_apply_eq _ _ (hb.casimir_eq j)).resolve_right fun h2 ↦ ?_
      exact absurd hc.pos (by rw [hj] at h2; exact h2.not_gt))
    hphys (hΦ.ne_zero 0) ht
  exact (add_le_add_left hE _).trans (this.trans hte)

omit hD hU hT hc hs hF h1F

/-! ### Two independent states of the cutoff -/

omit [MeasurableSpace G] [BorelSpace G] [Fintype V] [Fintype E] in
include hD hU in
/-- **A Wilson loop maps the states with `E_e² ≤ C N²` to states with `E_e² ≤ C (N + 1)²`**, if it
uses no link twice. -/
theorem wilsonLoop_mem_cutoffStates [Finite V] [Finite E] [∀ v, Module.Finite ℂ (MM v)]
    (hT : IsColourBasis T) (hC0 : 0 < C)
    (hC : ∑ a, (T a).val * (T a).val = (C : ℂ) • 1) {x : V} {p : Λ.Path x x}
    (hp : p.linkList.Nodup) {N : ℕ} {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hΨ : Ψ ∈ cutoffStates E MM (casimirCutoff T (C * (N : ℝ) ^ 2))) :
    (system Λ matter).wilsonLoop p Ψ ∈
      cutoffStates E MM (casimirCutoff T (C * ((N + 1 : ℕ) : ℝ) ^ 2)) := by
  classical
  have := Fintype.ofFinite E
  let _ : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haarMeasure ⊤
  have hprob : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let bM := fun v ↦ Module.Free.chooseBasis ℂ (MM v)
  obtain ⟨κ, b, ev, -, hev, -, -, -⟩ := exists_basis_isDiagonalAddTerms (Λ := Λ) bM μ hD hU matter
    (fun p : Empty ↦ p.elim) (fun p : Empty ↦ p.elim) hT
  rw [cutoffStates_casimirCutoff_eq bM hev] at hΨ ⊢
  simp only [← maxHeight_le_iff hC0] at hΨ ⊢
  exact map_mem_cutoffSpan (fun k hk j hj ↦
    (raisesBy_wilsonLoop_maxHeight bM hD hU matter hT hC0 hC hev hp k j hj).trans
      (Nat.add_le_add_right hk 1)) hΨ

omit [MeasurableSpace G] [BorelSpace G] in
include hD hU in
/-- **Two independent gauge-invariant states of the pure theory with `E_e² ≤ r`**, if `r` is at
least the electric energy `C` of a link in the representation of the link variable: the vacuum and
a Wilson loop. -/
theorem exists_le_physical_cutoff_finrank_eq_two [Nonempty n] (hT : IsColourBasis T) (hC0 : 0 < C)
    (hC : ∑ a, (T a).val * (T a).val = (C : ℂ) • 1) {x : V} (p : Λ.Path x x)
    (hp : p.links.card = p.length) (h0 : p.length ≠ 0) {r : ℝ} (hr : C ≤ r) :
    ∃ W ≤ (system Λ (noMatter V D)).physical ⊓ cutoffStates E (fun _ : V ↦ ℂ) (casimirCutoff T r),
      Module.finrank ℂ W = 2 := by
  set Ω := pureVacuum D V E with hΩ
  set H := (system Λ (noMatter V D)).electric fun _ ↦ ((2 : ℂ) / 2) • casimir T with hH
  have hΩ0 : Ω ≠ 0 := pureVacuum_ne_zero
  set Ψ := (system Λ (noMatter V D)).wilsonLoop p Ω with hΨ
  have hΨ0 : Ψ ≠ 0 := wilsonLoop_vacuum_ne_zero Λ (noMatter V D) p fun _ ↦ one_ne_zero
  have h1 : H Ω = 0 := electric_vacuum Λ _ _ _
  have h2 : H Ψ = ((C * p.length : ℝ) : ℂ) • Ψ := by
    rw [hΨ, hΩ, pureVacuum, hH, electric_wilsonLoop_vacuum Λ (noMatter V D) hC _ p hp]
    simp
  have hc : ((C * p.length : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_ne_zero hC0.ne' (Nat.cast_ne_zero.2 h0))
  have hli : LinearIndependent ℂ ![Ω, Ψ] := by
    refine (LinearIndependent.pair_iff' hΩ0).2 fun c h ↦ hΨ0 ?_
    have h3 : ((C * p.length : ℝ) : ℂ) • Ψ = 0 := by rw [← h2, ← h, map_smul, h1, smul_zero]
    rw [← one_smul ℂ Ψ, ← inv_mul_cancel₀ hc, mul_smul, h3, smul_zero]
  have hΩF : ∀ s : ℝ, 0 ≤ s → Ω ∈ cutoffStates E (fun _ : V ↦ ℂ) (casimirCutoff T s) :=
    fun s h ↦ tmul_tprod_mem_cutoffStates _ fun _ ↦ one_mem_casimirCutoff T h
  have hΨF := wilsonLoop_mem_cutoffStates hD hU (matter := noMatter V D) hT hC0 hC
    (Lattice.Path.nodup_linkList_of_card hp) (N := 0) (hΩF _ (by simp))
  refine ⟨Submodule.span ℂ (Set.range ![Ω, Ψ]), Submodule.span_le.2 ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨pureVacuum_mem_physical Λ, hΩF r (hC0.le.trans hr)⟩
    · exact ⟨wilsonLoop_mem_physical Λ _ p (pureVacuum_mem_physical Λ),
        cutoffStates_mono (casimirCutoff_mono T (by simpa using hr)) hΨF⟩
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

/-! ### Hypercubic lattices -/

omit [DecidableEq ι] in
variable (μ) in
include hD hU in
/-- **Truncated lattice gauge theory and the theory without a truncation on the hypercubic torus**
`(ℤ_L)^d`, `L ≥ 4`, `d ≥ 2`, for a compact gauge group with the link gap `c` and a nontrivial
unitary representation `D` of dimension `N` with the Casimir number `C`. Let `E_k(r)` be the
eigenvalues, in increasing order, of the Kogut–Susskind Hamiltonian of the pure theory on the
gauge-invariant states with `E_e² ≤ r` on every link, and `E_k` the min–max values without a
truncation.

* At every coupling `g² > 0`, `E_1(r) - E_0(r)` tends to `E_1 - E_0` for `r → ∞`; along `r = C M²`
  it converges faster than every geometric sequence in `M`.
* For `c g⁴ ≥ 160 e N (d - 1)` all these gaps, for every `r ≥ C`, and the gap without a truncation
  are at least `4 δ` with `δ = (g²/2) c - 16 e N (d - 1)/g²`.

The lattice spacing is fixed; this is not a statement about the continuum theory. -/
theorem hypercubic_gap_cutoff {L d : ℕ} [NeZero L] (hL : 4 ≤ L) (hd : 2 ≤ d) [Nonempty n]
    [DecidableEq ι] (hT : IsColourBasis T) (hc : HasLinkGap T c)
    (hC : ∑ a, (T a).val * (T a).val = (C : ℂ) • 1) (h1 : ∃ g, D g ≠ 1) {g2 : ℝ} (hg : 0 < g2) :
    let Λ := hypercubicTorus L d
    let H := hamiltonian Λ hT g2 (hypercubicSquares L d)
    let b := noMatterBasis (Fin d → ZMod L)
    let S := (system Λ (noMatter _ D)).physical
    let W := fun r : ℝ ↦ S ⊓ cutoffStates ((Fin d → ZMod L) × Fin d) (fun _ ↦ ℂ) (casimirCutoff T r)
    let gap := minMaxValue b μ H S 1 - minMaxValue b μ H S 0
    let gapr := fun r ↦ minMaxValue b μ H (W r) 1 - minMaxValue b μ H (W r) 0
    Tendsto gapr atTop (𝓝 gap) ∧
      (∀ ρ : ℝ, Tendsto (fun M : ℕ ↦ ρ ^ M * (gapr (C * M ^ 2) - gap)) atTop (𝓝 0)) ∧
      (160 * Real.exp 1 * Fintype.card n * (d - 1 : ℕ) ≤ c * g2 ^ 2 →
        let δ := excitedLinkEnergy (Fintype.card n) c g2 (d - 1)
        4 / 5 * (g2 / 2 * c) ≤ δ ∧ 4 * δ ≤ gap ∧ ∀ r, C ≤ r → 4 * δ ≤ gapr r) := by
  intro Λ H b S W gap gapr
  have : Fact (1 < L) := ⟨by omega⟩
  have hC0 : 0 < C := hc.pos.trans_le (hc.le_of_sum_mul_self hC h1)
  have hlen : ∀ p, (hypercubicSquares L d p).2.length = 4 := fun p ↦ by
    simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length]
  have hcard : ∀ p, (hypercubicSquares L d p).2.links.card = (hypercubicSquares L d p).2.length :=
    fun p ↦ (card_links_hypercubicSquares p).trans (hlen p).symm
  have hH : H = couplingHamiltonian Λ (noMatter _ D) T (fun _ ↦ g2 / 2)
      (fun _ ↦ -(1 / (2 * (g2 : ℂ)))) (hypercubicSquares L d) := by
    rw [← staticHamiltonian_eq_couplingHamiltonian, staticHamiltonian_noMatter Λ hT]
  refine ⟨?_, ?_, fun hstrong ↦ ?_⟩
  · simp only [gapr, gap, hH]
    exact tendsto_gap_cutoff _ μ hD hU _ _ _ hT fun _ ↦ (half_pos hg).le
  · simp only [gapr, gap, hH]
    exact tendsto_pow_mul_gap_cutoff _ μ hD hU _ _ _ hT hC0 hC (fun _ ↦ half_pos hg) fun p ↦
      Lattice.Path.nodup_linkList_of_card (hcard p)
  intro δ
  have hs := isStrongCoupling_of_length_le_four Λ (Fintype.card n) hc.pos (fun p ↦ (hlen p).le)
    card_filter_mem_links_hypercubicSquares_le hg hstrong
  let p : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} :=
    (0, ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.mpr one_pos⟩)
  have h0 : (hypercubicSquares L d p).2.length ≠ 0 := by rw [hlen]; norm_num
  have hgirth : linkGap (g2 / 2 * c) (Fintype.card n / g2) 4 (2 * (d - 1)) * Λ.girth = 4 * δ := by
    rw [linkGap_eq_excitedLinkEnergy, girth_hypercubicTorus hL hd, Nat.cast_ofNat, mul_comm]
  obtain ⟨h2, h3⟩ : 4 / 5 * (g2 / 2 * c) ≤ δ ∧ 4 * δ ≤ gap := by
    have h := massGap_of_girth_eq_four hD hU Λ μ hT hc hC (girth_hypercubicTorus hL hd)
      (fun p ↦ (hlen p).le) card_filter_mem_links_hypercubicSquares_le hg hstrong h1
    simp only [groundEnergy_eq_minMaxValue _ _ hD hU] at h
    exact ⟨h.1, le_sub_iff_add_le'.2 h.2.2⟩
  refine ⟨h2, h3, fun r hr ↦ ?_⟩
  · obtain ⟨W, hW, hW2⟩ := exists_le_physical_cutoff_finrank_eq_two hD hU hT hC0 hC
      (hypercubicSquares L d p).2 (hcard p) h0 hr
    have h := add_girth_le_minMaxValue_cutoff (μ := μ) hD hU hT hc hs
      (isCutoff_casimirCutoff hD hU hT r) (one_mem_casimirCutoff T (hC0.le.trans hr)) hW hW2
    rw [hgirth, ← hH] at h
    exact le_sub_iff_add_le'.2 h

end YangMills

end LGT

end
