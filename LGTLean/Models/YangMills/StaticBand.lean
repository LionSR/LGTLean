/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.MagneticInterpolation
import LGTLean.Models.YangMills.StaticSpectrum

/-!
# The count of magnetic levels across a gap between dressed electric intervals

For each physical joint electric energy, put an interval around its sum with
radius depending on the occupied links. If none of the intervals
meets an open gap, the static magnetic spectrum relative to the pure vacuum
has the same count below the gap as the electric theory. A disconnected
component can contain many different electric eigenvalues.

The proof uses continuity of each individual min–max value on a fixed finite
lattice. It never multiplies a perturbation bound by the volume to decide
whether the gap remains open. The Hamiltonian is that of arXiv:1503.02312v2,
`eq:KS_Ham`, line 699.
-/

open Matrix ManyBody MeasureTheory LGT.RepFunctions
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

private theorem le_iff_lt_of_gap {f : ℝ → ℝ} (hf : Continuous f) {l r : ℝ} (hlr : l < r)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ l ∨ r ≤ f t) : f 1 ≤ l ↔ f 0 < r := by
  obtain ⟨b, hl, hr⟩ := exists_between hlr
  have hne (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (he : f t = b) : False := by
    rcases h t ht with hh | hh <;> linarith
  constructor
  · intro h1
    by_contra! h0
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn
      (show b ∈ Set.Icc (f 1) (f 0) from ⟨h1.trans hl.le, hr.le.trans h0⟩)
    exact hne t ht he
  · intro h0
    have h0' := (h 0 ⟨le_rfl, zero_le_one⟩).resolve_right h0.not_ge
    rcases h 1 ⟨zero_le_one, le_rfl⟩ with h1 | h1
    · exact h1
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
      (show b ∈ Set.Icc (f 0) (f 1) from ⟨h0'.trans hl.le, hr.le.trans h1⟩)
    exact (hne t ht he).elim

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {Λ : Lattice V E} {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x}
  {a : E → ℝ} {β : P → ℂ} {c Δ v : ℝ} {k d : ℕ}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))} {κM : V → Type*} [∀ v, Fintype (κM v)]
  {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}
  {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hT : IsColourBasis T)
  (hc : HasLinkGap T c) (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d)
  {ρ : Finset E → ℝ}
  (hcut : ∀ {j : ℕ} {T' : Fin j → lieAlgebra D} {γ : P → ℂ}, IsColourBasis T' →
    IsCutoffError Λ matter T' μ hD hU a plaq γ Δ v k d ρ)
  {l r : ℝ} (hgap : ∀ ξ ∈ physicalLinkEnergies Λ matter T,
    (∑ e, a e * ξ e) + ρ (Finset.univ.filter fun e ↦ ξ e ≠ 0) ≤ l ∨
    r ≤ (∑ e, a e * ξ e) - ρ (Finset.univ.filter fun e ↦ ξ e ≠ 0))

local notation "𝓗" => (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)
local notation "𝓔" => GaugeSystem.electric (system Λ matter) (fun e ↦ (a e : ℂ) • casimir T)
local notation "𝓢" => GaugeSystem.physical (system Λ matter)

include hD hU hT hc hs hcut hgap

/-- The open interval `(l,r)` contains no physical min–max level above the
vacuum when it misses all dressed electric intervals. -/
theorem minMaxValue_sub_vacuumEnergy_gap {m : ℕ}
    (hne : (rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq) 𝓢 m).Nonempty) :
    minMaxValue bM μ (couplingHamiltonian Λ matter T a β plaq) 𝓢 m -
        vacuumEnergy Λ T μ a plaq β ≤ l ∨
      r ≤ minMaxValue bM μ (couplingHamiltonian Λ matter T a β plaq) 𝓢 m -
        vacuumEnergy Λ T μ a plaq β := by
  obtain ⟨ξ, hξ, hb⟩ := exists_physicalLinkEnergies_minMaxValue_of_cutoffError
    hD hU hT hc hs (fun h ↦ hcut h) hne
  rcases hgap ξ hξ with h | h
  · exact Or.inl (by linarith only [h, (abs_le.mp hb).2])
  · exact Or.inr (by linarith only [h, (abs_le.mp hb).1])

/-- **Counting through the gap.** A level below the gap exists at index `m`
(starting at zero) exactly when the algebraic physical space admits `m+1`
independent electric eigenvectors below the gap. The eigenvectors can have
different energies, and the magnetic levels can split or cross. -/
theorem minMaxValue_sub_vacuumEnergy_le_iff
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) (hlr : l < r) (m : ℕ) :
    ((rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq) 𝓢 m).Nonempty ∧
      minMaxValue bM μ (couplingHamiltonian Λ matter T a β plaq) 𝓢 m -
        vacuumEnergy Λ T μ a plaq β ≤ l) ↔
      ∃ ψ : Fin (m + 1) → 𝓗, LinearIndependent ℂ ψ ∧
        ∀ i, ψ i ∈ 𝓢 ∧ ∃ t : ℝ, 𝓔 (ψ i) = (t : ℂ) • ψ i ∧ t < r := by
  by_cases hn : (rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq) 𝓢 m).Nonempty
  · obtain ⟨_, W, hW, hk, _⟩ := hn
    have hne (γ : P → ℂ) := rayleighBounds_nonempty bM μ hD hU
      (couplingHamiltonian Λ matter T a γ plaq) hW hk
    have hne₀ : (rayleighBounds (noMatterBasis V) μ
        (couplingHamiltonian Λ (noMatter V D) T a β plaq) ⊤ 0).Nonempty :=
      rayleighBounds_nonempty _ μ hD hU _ (W := Submodule.span ℂ {pureVacuum D V E})
        le_top (finrank_span_singleton pureVacuum_ne_zero)
    have ha (e : E) := (hs.link_pos hc.pos e).le
    let f := fun t : ℝ ↦ fun p ↦ (t : ℂ) * β p
    let Z := fun t : ℝ ↦ minMaxValue bM μ (couplingHamiltonian Λ matter T a (f t) plaq) 𝓢 m -
      vacuumEnergy Λ T μ a plaq (f t)
    have hZ : Continuous Z := (continuous_minMaxValue_magnetic hD hU hT ha (hne β)).sub
      (continuous_minMaxValue_magnetic hD hU hT ha hne₀)
    have hh := le_iff_lt_of_gap hZ hlr fun t ht ↦
      minMaxValue_sub_vacuumEnergy_gap hD hU hT hc (hs.scale ht) hcut hgap (hne (f t))
    have hf₀ : f 0 = 0 := by ext; simp [f]
    have hf₁ : f 1 = β := by ext; simp [f]
    have hs₀ : IsStrongCoupling Λ (Fintype.card n) a plaq 0 c Δ v k d :=
      hf₀ ▸ (hs.scale (t := 0) ⟨le_rfl, zero_le_one⟩ : IsStrongCoupling Λ _ a plaq (f 0) _ _ _ _ _)
    rw [and_iff_right (hne β), ← minMaxValue_zero_lt_iff hD hU hT hc hs₀ (hne 0)]
    simpa only [Z, hf₁, hf₀, vacuumEnergy_zero hD hU hT μ plaq ha, sub_zero] using hh
  · refine iff_of_false (fun h ↦ hn h.1) ?_
    rintro ⟨ψ, hψ, h⟩
    refine hn (rayleighBounds_nonempty bM μ hD hU _ (W := Submodule.span ℂ (Set.range ψ)) ?_ ?_)
    · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (h i).1)
    · rw [finrank_span_eq_card hψ, Fintype.card_fin]

/-- **Stability of a lowest electric eigenspace as a band.** If the only
electric eigenvalue below `r` is `u`, the number of magnetic min–max values
below the gap is exactly the dimension of that physical electric eigenspace. -/
theorem minMaxValue_sub_vacuumEnergy_le_iff_lt_finrank
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) (hlr : l < r) {u : ℝ} (hu : u < r)
    (hpos : 0 < Module.finrank ℂ ↥(𝓢 ⊓ Module.End.eigenspace 𝓔 (u : ℂ)))
    (hisol : ∀ ψ ∈ 𝓢, ψ ≠ 0 → ∀ t : ℝ, 𝓔 ψ = (t : ℂ) • ψ → t < r → t = u)
    (m : ℕ) :
    ((rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq) 𝓢 m).Nonempty ∧
      minMaxValue bM μ (couplingHamiltonian Λ matter T a β plaq) 𝓢 m -
        vacuumEnergy Λ T μ a plaq β ≤ l) ↔
      m < Module.finrank ℂ ↥(𝓢 ⊓ Module.End.eigenspace 𝓔 (u : ℂ)) := by
  rw [minMaxValue_sub_vacuumEnergy_le_iff hD hU hT hc hs hcut hgap bM hlr m]
  let W := 𝓢 ⊓ Module.End.eigenspace 𝓔 (u : ℂ)
  have : Module.Finite ℂ W := Module.finite_of_finrank_pos hpos
  constructor
  · rintro ⟨ψ, hψ, h⟩
    have hW : Submodule.span ℂ (Set.range ψ) ≤ W := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      obtain ⟨hi, t, ht, htr⟩ := h i
      rw [hisol _ hi (hψ.ne_zero i) t ht htr] at ht
      exact ⟨hi, Module.End.mem_eigenspace_iff.mpr ht⟩
    have hle := Submodule.finrank_mono hW
    rw [finrank_span_eq_card hψ, Fintype.card_fin] at hle
    exact hle
  · intro hm
    obtain ⟨ψ, hψ⟩ := exists_linearIndependent_of_le_finrank
      (R := ℂ) (M := W) (n := m + 1) hm
    exact ⟨W.subtype ∘ ψ, hψ.map' W.subtype W.ker_subtype, fun i ↦ ⟨(ψ i).property.1, u,
      Module.End.mem_eigenspace_iff.mp (ψ i).property.2, hu⟩⟩

end LGT.YangMills
