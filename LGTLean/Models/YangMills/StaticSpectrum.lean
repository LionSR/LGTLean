/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.CutoffStrongCoupling
import LGTLean.Models.YangMills.SupportComponents

/-!
# Resolving the strong-coupling spectrum by electric energy

For the Hamiltonian of arXiv:1503.02312v2, `eq:KS_Ham` (line 699), the electric strings
of lines 1127–1157 describe the zeroth order spectrum. Here the plaquette terms are
included. We allow a compact group with a link gap and arbitrary static matter.

Subtract the vacuum energy of the pure theory on the same graph. Each physical
min–max level lies within `dressingError` per occupied link of a *physical* joint
electric energy. The link count and the energy come from one configuration. This
is essential for string sources with a Casimir larger than the one-link gap.

The proof first selects a coefficient in a finite, symmetrically undressed
eigenvector. Projection onto the corresponding link energies preserves Gauss' law.
Near-optimal trial spaces for the two energies fit in a common cutoff, so their
difference has an enclosure with arbitrarily small slack. Only finitely many
electric energies occur in any bounded interval, and the slack can be removed.
-/

open Matrix ManyBody MeasureTheory LGT.RepFunctions
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {Λ : Lattice V E}
  {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))}

/-- The assignments of Casimir eigenvalues to links that occur in the physical space. -/
def physicalLinkEnergies (Λ : Lattice V E) (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
    (T : ι → lieAlgebra D) : Set (E → ℝ) :=
  {ξ | ∃ ψ ∈ (system Λ matter).physical, ψ ≠ 0 ∧
    ψ ∈ linkEigenspace Λ matter (casimir T) (fun e ↦ ξ e)}

variable {κM : V → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))

/-- Read the link energies off any electric eigenbasis, retaining a physical state
and a nonzero coefficient to which the Gauss law can be applied. -/
theorem exists_repr_of_mem_physicalLinkEnergies {κ : Type*} {b : Module.Basis κ ℂ (Space D)}
    {ev : κ → ℝ} (hev : ∀ i, casimir T (b i) = (ev i : ℂ) • b i)
    {ξ : E → ℝ} (hξ : ξ ∈ physicalLinkEnergies Λ matter T) :
    ∃ ψ ∈ (system Λ matter).physical, ∃ p : (∀ v, κM v) × (E → κ),
      (productBasis bM fun _ : E ↦ b).repr ψ p ≠ 0 ∧ ev ∘ p.2 = ξ := by
  obtain ⟨ψ, hψ, h0, hE⟩ := hξ
  let B := productBasis bM fun _ : E ↦ b
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr
    ((map_ne_zero_iff _ B.repr.injective).mpr h0)
  replace hp := Finsupp.mem_support_iff.mp hp
  refine ⟨ψ, hψ, p, hp, funext fun e ↦ ?_⟩
  have hh := repr_apply_of_eigenbasis B (linkEmb_casimir_productBasis Λ matter bM hev e) ψ p
  rw [mem_linkEigenspace_iff.mp hE e, map_smul, Finsupp.smul_apply, smul_eq_mul] at hh
  exact Complex.ofReal_injective (mul_right_cancel₀ hp hh.symm)

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ unitaryGroup n ℂ}
  [DecidableEq ι] [∀ v, Fintype (κM v)] {P : Type*} [Fintype P]
  {a : E → ℝ} {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x}
  {c Δ v : ℝ} {k d : ℕ}

/-! ### The two trial spaces on one cutoff -/

omit [DecidableEq ι] in
include hD hU in
private theorem exists_cutoff_of_rayleighBound (hTh : ∀ i, (T i).val.IsHermitian)
    {m : ℕ} {e : ℝ}
    (he : e ∈ rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq)
      (system Λ matter).physical m) :
    ∃ F : Submodule ℂ (Space D), IsCutoff F ∧ 1 ∈ F ∧
      e ∈ rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq)
        ((system Λ matter).physical ⊓ cutoffStates E MM F) m := by
  obtain ⟨W, hWL, hW, hb⟩ := he
  have : Module.Finite ℂ W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨F, hF, h1, hWF⟩ := exists_isCutoff_le_range W
  obtain ⟨κ, b, ev, s, h⟩ := exists_isAdaptedBasis μ hD hU hTh hF
  refine ⟨F, hF, h1, W, le_inf hWL ?_, hW, hb⟩
  rw [← range_lTensor_cutoffState_eq h.span_eq]
  exact hWF b s h.span_eq

variable {bM}

section Cutoff

/-- A proposed error on excitation sets works uniformly on the adapted
cutoffs. Only coordinates of the undressed vector have to be physical. -/
def IsCutoffError (Λ : Lattice V E) (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
    (T : ι → lieAlgebra D) (μ : Measure G) [IsProbabilityMeasure μ]
    (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (a : E → ℝ) (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
    (Δ v : ℝ) (k d : ℕ) (r : Finset E → ℝ) : Prop :=
  ∀ {κ : Type} [DecidableEq κ] {F : Submodule ℂ (Space D)}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {s : Finset κ} {o : s}
    {S : (CutoffMatrix E s)ˣ} {E₁ : ℝ},
    IsDressedCutoff Λ T μ hD hU a plaq β (linkGap Δ v k d) F b ev s o S E₁ →
    ProductVacuum.HasClusterDressing (fun _ : E ↦ o) 2 (cutoffEnergy s ev a)
      (fun i ↦ (plaq i).2.links) (cutoffInteraction Λ b s plaq β).term Δ (√2 ^ k * v) k d
      S (E₁ : ℂ) →
    ∀ {t : ℝ} {φ : Config (fun _ : E ↦ s) → ℂ}, φ ≠ 0 →
      cutoffHamiltonian Λ b s ev a plaq β *ᵥ φ = (t : ℂ) • φ →
      (∀ y, (S⁻¹.val *ᵥ φ) y ≠ 0 → (fun e ↦ ev (y e)) ∈ physicalLinkEnergies Λ matter T) →
      ∃ y, (S⁻¹.val *ᵥ φ) y ≠ 0 ∧
        ‖(t : ℂ) - (E₁ + ProductVacuum.energy (cutoffEnergy s ev a) y)‖ ≤
          r (ProductVacuum.excited (fun _ : E ↦ o) y)

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [DecidableEq ι] in
/-- A linear loss per occupied link, uniform in the physical sector. -/
theorem isCutoffError_card :
    IsCutoffError Λ matter T μ hD hU a plaq β Δ v k d
      (fun J ↦ dressingError v k d * J.card) := by
  intro κ _ F b ev s o S E₁ _ hcl t φ hφ ht _
  exact hcl.enclosure hφ ht

variable {r : Finset E → ℝ} {E₁ : ℝ} {κ : Type} [DecidableEq κ] {F : Submodule ℂ (Space D)}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {s : Finset κ} {o : s} {S : (CutoffMatrix E s)ˣ}
  (hd : IsDressedCutoff Λ T μ hD hU a plaq β (linkGap Δ v k d) F b ev s o S E₁)
  (hT : IsColourBasis T)
  (hcw : IsCutoffError Λ matter T μ hD hU a plaq β Δ v k d r)
  (hcl : ProductVacuum.HasClusterDressing (fun _ : E ↦ o) 2 (cutoffEnergy s ev a)
    (fun i ↦ (plaq i).2.links) (cutoffInteraction Λ b s plaq β).term Δ (√2 ^ k * v) k d
    S (E₁ : ℂ))

include hd hT hcw hcl

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [∀ v, Fintype (κM v)] in
/-- Undress a physical eigenstate of the compression, then project onto the joint
electric eigenspace picked out by the spectral enclosure. -/
theorem IsDressedCutoff.exists_physicalLinkEnergies (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
    {Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ s) → ℂ)}
    (hphys : (cutoffState E b s).lTensor (⨂[ℂ] v, MM v) Φ ∈ (system Λ matter).physical)
    (hΦ : Φ ≠ 0) {t : ℝ}
    (ht : (cutoffHamiltonian Λ b s ev a plaq β).mulVecLin.lTensor (⨂[ℂ] v, MM v) Φ =
      (t : ℂ) • Φ) :
    ∃ ξ ∈ physicalLinkEnergies Λ matter T,
      |t - E₁ - ∑ e, a e * ξ e| ≤ r (Finset.univ.filter fun e ↦ ξ e ≠ 0) := by
  have hb := hd.isAdaptedBasis
  obtain ⟨φ, hφ, hφt, ψ, hψ, m, hrepr⟩ :=
    hd.dressing.exists_undressed (fun _ ↦ gaugeLink D) matter (fun _ ↦ Subtype.val_injective)
      (leftRight_eq_sum_cutoffGauge Λ hb hd.isCutoff) bM hphys hΦ ht
  have hrow (y : Config (fun _ : E ↦ s)) (hy : (S⁻¹.val *ᵥ φ) y ≠ 0) :
      (fun e ↦ ev (y e)) ∈ physicalLinkEnergies Λ matter T := by
    let ξ := fun e ↦ ev (y e)
    refine ⟨_, linkEnergyComponent_mem_physical bM hT hb.casimir_eq hψ ξ, ?_,
      linkEnergyComponent_mem_linkEigenspace bM Λ matter hb.casimir_eq ξ ψ⟩
    intro hz
    have h := congrArg (fun f ↦
      (productBasis bM fun _ : E ↦ b).repr f (m, fun e ↦ (y e : κ))) hz
    simp only [linkEnergyComponent, repr_diagProj, map_zero, Finsupp.zero_apply] at h
    rw [hrepr] at hy
    exact hy ((ite_eq_left (show ev ∘ (fun e ↦ (y e : κ)) = ξ from rfl)).symm.trans h)
  obtain ⟨y, hy, hbound⟩ := hcw hd hcl hφ hφt hrow
  refine ⟨_, hrow y hy, ?_⟩
  rw [← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    excited_eq_excitedLinks hd.vacuum] at hbound
  rw [sub_sub]
  exact hbound

omit [μ.IsOpenPosMeasure] in
/-- The largest of the selected eigenvalues is itself a Rayleigh bound on the
untruncated space at the same level, including multiplicities. -/
theorem IsDressedCutoff.exists_rayleighBound_near
    {m : ℕ} {z : ℝ} (hz : z ∈ rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq)
      ((system Λ matter).physical ⊓ cutoffStates E MM F) m) :
    ∃ t ∈ rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq)
      (system Λ matter).physical m, t ≤ z ∧ ∃ ξ ∈ physicalLinkEnergies Λ matter T,
        |t - E₁ - ∑ e, a e * ξ e| ≤ r (Finset.univ.filter fun e ↦ ξ e ≠ 0) := by
  obtain ⟨Φ, hΦ, h⟩ := hd.exists_eigenvectors hT hz
  choose t ht hle using fun i ↦ (h i).2
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  refine ⟨t i, ?_, hle i,
    hd.exists_physicalLinkEnergies hT hcw hcl bM (h i).1 (hΦ.ne_zero i) (ht i)⟩
  have hb := hd.isAdaptedBasis
  rw [rayleighBounds_eq _ μ hD hU hb.haarInner_eq]
  refine mem_minMaxBoundsOn_of_compression
    (J := (cutoffState E b s).lTensor (⨂[ℂ] v, MM v))
    (lTensor_injective_of_injective
      (configEmb_injective (fun _ : E ↦ b) fun _ ↦ Subtype.val_injective))
    (basisInner_lTensor_configEmb_configEmb (fun _ : E ↦ b) (fun _ ↦ Subtype.val_injective)
      (Basis.piTensorProduct bM))
    (basisInner_couplingHamiltonian matter bM s hb.casimir_eq) ?_
  exact mem_minMaxBoundsOn_of_eigenvectors
    (isAdjoint_lTensor_mulVecLin (Basis.piTensorProduct bM)
      (isHermitian_cutoffHamiltonian Λ s μ hD hU hb.haarInner_eq ev a plaq β))
    hΦ (fun j ↦ (h j).1) ht (fun j ↦ hi j (Finset.mem_univ j))

end Cutoff

/-! ### Removing the cutoff -/

variable (hD hU) (hT : IsColourBasis T)
  (hc : HasLinkGap T c) (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d)

include hD hU hT hc hs

variable {r : Finset E → ℝ}

/-- Approximate both infima on the same cutoff. It cancels the extensive vacuum
contribution even for a sequence of graphs with no uniform bound on the vacuum energy. -/
private theorem exists_physicalLinkEnergies_approx (hTh : ∀ i, (T i).val.IsHermitian)
    (hcw : IsCutoffError Λ matter T μ hD hU a plaq β Δ v k d r)
    {m : ℕ} (hne : (rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq)
      (system Λ matter).physical m).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ ∈ physicalLinkEnergies Λ matter T,
      |minMaxValue bM μ (couplingHamiltonian Λ matter T a β plaq) (system Λ matter).physical m -
        vacuumEnergy Λ T μ a plaq β - ∑ e, a e * ξ e| ≤
          r (Finset.univ.filter fun e ↦ ξ e ≠ 0) + ε := by
  have hne₀ : (rayleighBounds (noMatterBasis V) μ
      (couplingHamiltonian Λ (noMatter V D) T a β plaq) (system Λ (noMatter V D)).physical
        0).Nonempty := rayleighBounds_nonempty _ μ hD hU _
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (pureVacuum_mem_physical Λ))
    (finrank_span_singleton pureVacuum_ne_zero)
  obtain ⟨z, hz, hze⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  obtain ⟨z₀, hz₀, hz₀e⟩ := exists_lt_of_csInf_lt hne₀ (lt_add_of_pos_right _ hε)
  obtain ⟨F, hF, h1, h⟩ := exists_cutoff_of_rayleighBound (hD := hD) (hU := hU) bM hTh hz
  obtain ⟨F₀, hF₀, _, h₀⟩ :=
    exists_cutoff_of_rayleighBound (hD := hD) (hU := hU) (noMatterBasis V) hTh hz₀
  obtain ⟨κ, _, b, ev, s, o, S, E₁, hd, hcl⟩ :=
    exists_isDressedCutoff_and_cluster (hD := hD) (hU := hU) (μ := μ)
      hT hTh hc hs (hF.sup hF₀) (Submodule.mem_sup_left h1)
  obtain ⟨t, ht, htz, ξ, hξ, hbound⟩ := hd.exists_rayleighBound_near hT hcw hcl
    (rayleighBounds_mono (inf_le_inf_left _ (cutoffStates_mono le_sup_left)) h)
  obtain ⟨Φ, hΦ, hΦ'⟩ := hd.exists_eigenvectors hT
    (rayleighBounds_mono (inf_le_inf_left _ (cutoffStates_mono le_sup_right)) h₀)
  obtain ⟨_, t₀, ht₀, ht₀z₀⟩ := hΦ' 0
  have hE : E₁ ≤ t₀ := by
    rcases hd.dressing.eq_or_add_le (hΦ.ne_zero 0) ht₀ with rfl | h'
    · exact le_rfl
    · linarith [hs.linkGap_nonneg]
  have he := csInf_le (bddBelow_rayleighBounds (hD := hD) (hU := hU) hT hTh hc hs _ _) ht
  have he₀ := hd.vacuumEnergy_le hT hTh hc hs
  have hval := minMaxValue_physical_zero_eq (μ := μ) hD hU hT hTh hc hs
  unfold minMaxValue at hval ⊢
  rw [hval] at hz₀e
  obtain ⟨hlo, hhi⟩ := abs_le.mp hbound
  exact ⟨ξ, hξ, abs_le.mpr ⟨by linarith only [hlo, hze, htz, he₀],
    by linarith only [hhi, hz₀e, ht₀z₀, hE, he]⟩⟩

/-- **Removing a uniform cutoff error.** The error may depend arbitrarily
on the set of excited links. A bounded residual leaves only finitely many
joint electric energies, so an actual configuration witnesses the estimate. -/
theorem exists_physicalLinkEnergies_minMaxValue_of_cutoffError
    (hcut : ∀ {l : ℕ} {T' : Fin l → lieAlgebra D}, IsColourBasis T' →
      IsCutoffError Λ matter T' μ hD hU a plaq β Δ v k d r) {m : ℕ}
    (hne : (rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq)
      (system Λ matter).physical m).Nonempty) :
    ∃ ξ ∈ physicalLinkEnergies Λ matter T,
      |minMaxValue bM μ (couplingHamiltonian Λ matter T a β plaq) (system Λ matter).physical m -
        vacuumEnergy Λ T μ a plaq β - ∑ e, a e * ξ e| ≤
          r (Finset.univ.filter fun e ↦ ξ e ≠ 0) := by
  let z := minMaxValue bM μ (couplingHamiltonian Λ matter T a β plaq)
    (system Λ matter).physical m - vacuumEnergy Λ T μ a plaq β
  let f := fun ξ : E → ℝ ↦
    |z - ∑ e, a e * ξ e| - r (Finset.univ.filter fun e ↦ ξ e ≠ 0)
  have happ : ∀ ε > 0, ∃ ξ ∈ physicalLinkEnergies Λ matter T, f ξ ≤ ε := by
    intro ε hε
    obtain ⟨l, T', hTh, hT'⟩ := exists_isColourBasis hU
    have hcas := casimir_eq_casimir hT' hT
    have hh := exists_physicalLinkEnergies_approx (bM := bM) (matter := matter) (μ := μ)
      (m := m) hD hU hT' (hc.of_casimir_eq hcas) hs hTh (hcut hT')
    simp only [physicalLinkEnergies, vacuumEnergy, couplingHamiltonian, ← hcas] at hh
    obtain ⟨ξ, hξ, hhξ⟩ := hh hne hε
    exact ⟨ξ, hξ, sub_le_iff_le_add'.mpr hhξ⟩
  -- Below a fixed residual only finitely many joint electric energies can occur.
  let B := {ξ ∈ physicalLinkEnergies Λ matter T | f ξ ≤ 1}
  have hfin : B.Finite := by
    obtain ⟨κ, b, ev, _, hev, hev₀, hfin, _⟩ :=
      exists_basis_isDiagonalAddTerms bM μ hD hU matter β plaq hT
    obtain ⟨K, _, hK⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
    refine ((finite_sum_mul_le (κM := κM) hev₀ hfin (hs.link_pos hc.pos)
      (z + r K + 1)).image fun p ↦ ev ∘ p.2).subset ?_
    rintro ξ ⟨hξ, h1⟩
    obtain ⟨_, _, p, _, rfl⟩ := exists_repr_of_mem_physicalLinkEnergies bM hev hξ
    refine ⟨p, ?_, rfl⟩
    have hcard := hK (Finset.univ.filter fun e ↦ ev (p.2 e) ≠ 0) (Finset.mem_univ _)
    change ∑ e, a e * ev (p.2 e) ≤ _
    simp only [f, Function.comp_apply] at h1
    linarith only [h1, neg_le_abs (z - ∑ e, a e * ev (p.2 e)),
      hcard]
  obtain ⟨ξ, hξ, h1⟩ := happ 1 one_pos
  obtain ⟨η, hη, hmin⟩ := Set.exists_min_image B f hfin ⟨ξ, hξ, h1⟩
  refine ⟨η, hη.1, sub_nonpos.mp (show f η ≤ 0 from ?_)⟩
  by_contra! hpos
  obtain ⟨ζ, hζ, hζ'⟩ := happ (f η / 2) (half_pos hpos)
  have hlt := hζ'.trans_lt (half_lt_self hpos)
  exact hlt.not_ge (hmin ζ ⟨hζ, hlt.le.trans hη.2⟩)

/-- **The physical spectrum relative to the vacuum.** Every min–max level of the
untruncated magnetic Hamiltonian, counted with multiplicity, lies within
`2 e 2^{k/2} v d` per occupied link of a physical joint electric energy.
No dimension or volume occurs in the error per link. -/
theorem exists_physicalLinkEnergies_minMaxValue {m : ℕ}
    (hne : (rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq)
      (system Λ matter).physical m).Nonempty) :
    ∃ ξ ∈ physicalLinkEnergies Λ matter T,
      |minMaxValue bM μ (couplingHamiltonian Λ matter T a β plaq) (system Λ matter).physical m -
        vacuumEnergy Λ T μ a plaq β - ∑ e, a e * ξ e| ≤
          dressingError v k d * (Finset.univ.filter fun e ↦ ξ e ≠ 0).card := by
  refine exists_physicalLinkEnergies_minMaxValue_of_cutoffError
    (r := fun J ↦ dressingError v k d * J.card) hD hU hT hc hs ?_ hne
  exact fun _ ↦ isCutoffError_card

/-- The enclosure applies directly to the spectrum of the self-adjoint closure. -/
theorem exists_physicalLinkEnergies_of_mem_spectrumSet {z : ℂ}
    (hz : z ∈ spectrumSet (physicalHamiltonian μ hD hT matter bM a β plaq)) :
    ∃ ξ ∈ physicalLinkEnergies Λ matter T, z.im = 0 ∧
      |z.re - vacuumEnergy Λ T μ a plaq β - ∑ e, a e * ξ e| ≤
        dressingError v k d * (Finset.univ.filter fun e ↦ ξ e ≠ 0).card := by
  have he := spectrumSet_couplingHamiltonian bM μ (hD := hD) matter hU hT
    (hs.link_pos hc.pos) β plaq
    (fun ψ hψ ↦ electric_mem_physical (Λ := Λ) matter hT a (ψ := ψ) hψ)
    (fun ψ hψ ↦ magnetic_mem_physical (Λ := Λ) matter β plaq (ψ := ψ) hψ)
  obtain ⟨m, hm, rfl⟩ := (Set.ext_iff.mp he z).mp hz
  obtain ⟨ξ, hξ, h⟩ := exists_physicalLinkEnergies_minMaxValue hD hU hT hc hs hm
  exact ⟨ξ, hξ, Complex.ofReal_im _, h⟩

/-- The ground-energy version requires only a nonempty physical sector. -/
theorem exists_physicalLinkEnergies_groundEnergy (hne : (system Λ matter).physical ≠ ⊥) :
    ∃ ξ ∈ physicalLinkEnergies Λ matter T,
      |groundEnergy Λ matter bM μ (couplingHamiltonian Λ matter T a β plaq) -
        vacuumEnergy Λ T μ a plaq β - ∑ e, a e * ξ e| ≤
          dressingError v k d * (Finset.univ.filter fun e ↦ ξ e ≠ 0).card := by
  rw [groundEnergy_eq_minMaxValue bM μ hD hU]
  obtain ⟨ψ, hψ, hψ₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact exists_physicalLinkEnergies_minMaxValue hD hU hT hc hs (rayleighBounds_nonempty bM μ hD hU _
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hψ) (finrank_span_singleton hψ₀))

end LGT.YangMills
