/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.CutoffSpectrum

/-!
# Counting static levels along a magnetic interpolation

Turn on the magnetic part of the Hamiltonian of arXiv:1503.02312v2,
`eq:KS_Ham` (line 699), along the segment from zero to the desired couplings.
Every min–max value is continuous. At the electric end a trial space below
a given threshold can be replaced by independent physical eigenvectors below
that threshold. An adapted finite cutoff suffices for the trial space and
the electric operator leaves its range invariant.
-/

open Matrix ManyBody MeasureTheory LGT.RepFunctions
open scoped TensorProduct InnerProductSpace NNReal

noncomputable section

namespace LGT.YangMills

variable {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {P : Type*} [Fintype P]
  {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ} {β γ : P → ℂ} {c Δ v : ℝ} {k d : ℕ}

/-- The same estimates apply along the whole segment of couplings. -/
theorem IsStrongCoupling.scale {N : ℕ} (hs : IsStrongCoupling Λ N a plaq β c Δ v k d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsStrongCoupling Λ N a plaq (fun p ↦ (t : ℂ) * β p) c Δ v k d where
  pos := hs.pos
  le_link := hs.le_link
  nonneg := hs.nonneg
  plaquette_le p := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) ht.2) (by norm_num)) (by positivity))
      (hs.plaquette_le p)
  one_le := hs.one_le
  length_le := hs.length_le
  card_le := hs.card_le
  weak := hs.weak

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} [DecidableEq V] [Fintype V] [Fintype E]
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))} {κM : V → Type*} [∀ v, Fintype (κM v)]
  {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}
  {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hT : IsColourBasis T)

local notation "𝓗" => (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)
local notation "𝓔" => GaugeSystem.electric (system Λ matter) (fun e ↦ (a e : ℂ) • casimir T)
local notation "𝓢" => GaugeSystem.physical (system Λ matter)

variable {m : ℕ}

include hD hU hT

/-- A finite-volume continuity bound. Its extensive constant is used
only to count levels and does not enter the width of the band. -/
theorem minMaxValue_sub_le_magnetic {L : Submodule ℂ 𝓗} (ha : ∀ e, 0 ≤ a e) (β : P → ℂ)
    (hne : (rayleighBounds bM μ (couplingHamiltonian Λ matter T a γ plaq) L m).Nonempty) :
    minMaxValue bM μ (couplingHamiltonian Λ matter T a β plaq) L m -
      minMaxValue bM μ (couplingHamiltonian Λ matter T a γ plaq) L m ≤
        ∑ p, 2 * ‖(β - γ) p‖ * Fintype.card n := by
  have he : couplingHamiltonian Λ matter T a β plaq =
      couplingHamiltonian Λ matter T a γ plaq + magnetic Λ matter (β - γ) plaq := by
    rw [couplingHamiltonian, couplingHamiltonian, magnetic, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.sub_apply, star_sub, sub_smul, sub_smul]
    abel
  rw [sub_le_comm]
  refine le_csInf hne ?_
  rintro t ⟨W, hW, hk, hq⟩
  refine sub_le_iff_le_add.mpr (csInf_le (bddBelow_rayleighBounds_of_nonneg hD hU hT ha _ m)
    ⟨W, hW, hk, fun ψ hψ ↦ ?_⟩)
  rw [he, LinearMap.add_apply, ← inner_stateL2 bM μ hD, map_add, inner_add_right,
    Complex.add_re, inner_stateL2, add_mul]
  refine add_le_add (hq ψ hψ) ?_
  have hn : (⟪stateL2 bM μ hD ψ, stateL2 bM μ hD ψ⟫_ℂ).re = ‖stateL2 bM μ hD ψ‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← inner_stateL2 bM μ hD, hn]
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  refine (mul_le_mul_of_nonneg_left
    (norm_stateL2_magnetic_le bM μ hD matter hU (β - γ) plaq ψ) (norm_nonneg _)).trans_eq ?_
  ring

/-- Each ordered eigenvalue is continuous, including at crossings. -/
theorem continuous_minMaxValue_magnetic {L : Submodule ℂ 𝓗} (ha : ∀ e, 0 ≤ a e)
    (hne : (rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq) L m).Nonempty) :
    Continuous fun t : ℝ ↦ minMaxValue bM μ
      (couplingHamiltonian Λ matter T a (fun p ↦ (t : ℂ) * β p) plaq) L m := by
  let f := fun t : ℝ ↦ fun p ↦ (t : ℂ) * β p
  let B := ∑ p, 2 * ‖β p‖ * Fintype.card n
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ by positivity
  obtain ⟨_, W, hW, hk, _⟩ := hne
  have h (t s : ℝ) :
      minMaxValue bM μ (couplingHamiltonian Λ matter T a (f t) plaq) L m -
        minMaxValue bM μ (couplingHamiltonian Λ matter T a (f s) plaq) L m ≤
          B * |t - s| := by
    refine (minMaxValue_sub_le_magnetic hD hU hT ha (f t)
      (rayleighBounds_nonempty bM μ hD hU _ hW hk)).trans_eq ?_
    unfold B
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.sub_apply, f, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    ring
  refine (show LipschitzWith (⟨B, hB⟩ : ℝ≥0) _ from
    lipschitzWith_iff_dist_le_mul.mpr (fun t s ↦ ?_)).continuous
  rw [Real.dist_eq, Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨h t s, by rw [abs_sub_comm t]; exact h s t⟩

/-- The electric vacuum at zero magnetic coupling has energy zero. -/
theorem vacuumEnergy_zero (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] (plaq : P → Σ x : V, Λ.Path x x) (ha : ∀ e, 0 ≤ a e) :
    vacuumEnergy Λ T μ a plaq 0 = 0 := by
  let ψ := pureVacuum D V E
  have h : couplingHamiltonian Λ (noMatter V D) T a 0 plaq ψ = 0 := by
    simp only [couplingHamiltonian, Pi.zero_apply, zero_smul, star_zero, add_zero,
      Finset.sum_const_zero, GaugeSystem.electric, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have h1 : casimir T (1 : Space D) = 0 := by simpa using casimir_algebraMap T (1 : ℂ)
    rw [← zero_smul ℂ ψ]
    exact GaugeSystem.tensor_linkEmb_tprod_of_eq_smul _ _ _ e _ _ _
      (by rw [LinearMap.smul_apply, h1, smul_zero, zero_smul])
  obtain ⟨κ, b, ev, hb, hev, hp, _, _⟩ := exists_basis_isDiagonalAddTerms
    (noMatterBasis V) μ hD hU (noMatter V D) (0 : P → ℂ) plaq hT
  let E₀ := couplingHamiltonian Λ (noMatter V D) T a (0 : P → ℂ) plaq
  have hv : 0 ∈ rayleighBounds (noMatterBasis V) μ E₀ ⊤ 0 := by
    rw [rayleighBounds_eq _ μ hD hU hb]
    exact mem_minMaxBoundsOn_zero (x := ψ) (by simp)
      pureVacuum_ne_zero (by unfold E₀; rw [h, map_zero]; simp)
  refine le_antisymm (csInf_le (bddBelow_rayleighBounds_of_nonneg hD hU hT ha _ _) hv)
    (le_csInf ⟨_, hv⟩ fun e he ↦ ?_)
  rw [rayleighBounds_eq _ μ hD hU hb] at he
  refine le_of_mem_minMaxBoundsOn (fun x _ ↦ ?_) he
  simp only [couplingHamiltonian, Pi.zero_apply, zero_smul, star_zero, add_zero,
    Finset.sum_const_zero, zero_mul]
  rw [basisInner_apply_of_eigenbasis _
    (electric_link_productBasis (noMatterBasis V) Λ (noMatter V D) hev a), Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e) (hp _)) (by positivity)

variable (hc : HasLinkGap T c)

include hc in
/-- The electric min–max value is strictly below `b` exactly when there are
`m+1` independent physical eigenvectors strictly below `b`. The eigenvectors
are core states. In the forward implication one common finite cutoff works. -/
theorem minMaxValue_zero_lt_iff
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq 0 c Δ v k d)
    (hne : (rayleighBounds bM μ (couplingHamiltonian Λ matter T a 0 plaq) 𝓢 m).Nonempty)
    (b : ℝ) :
    minMaxValue bM μ (couplingHamiltonian Λ matter T a 0 plaq) 𝓢 m < b ↔
      ∃ ψ : Fin (m + 1) → 𝓗, LinearIndependent ℂ ψ ∧
        ∀ i, ψ i ∈ 𝓢 ∧ ∃ t : ℝ, 𝓔 (ψ i) = (t : ℂ) • ψ i ∧ t < b := by
  obtain ⟨l, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hcas := casimir_eq_casimir hT' hT
  constructor
  · intro hb
    obtain ⟨e, he, heb⟩ := exists_lt_of_csInf_lt hne hb
    have he' : e ∈ rayleighBounds bM μ (couplingHamiltonian Λ matter T' a 0 plaq) 𝓢 m := by
      simpa only [couplingHamiltonian, hcas] using he
    obtain ⟨κ, _, F, f, ev, s, o, S, E₁, hd, Φ, hΦ, h⟩ :=
      exists_eigenvectors_of_mem_rayleighBounds (hD := hD) (hU := hU) hT' hTh
        (hc.of_casimir_eq hcas) hs (Or.inr rfl) he'
    let J := (cutoffState E f s).lTensor (⨂[ℂ] v, MM v)
    have hj : Function.Injective J := lTensor_injective_of_injective
      (configEmb_injective (fun _ : E ↦ f) fun _ ↦ Subtype.val_injective)
    refine ⟨J ∘ Φ, hΦ.map' J (LinearMap.ker_eq_bot.mpr hj), fun i ↦ ?_⟩
    obtain ⟨hi, t, ht, hte⟩ := h i
    refine ⟨hi, t, ?_, hte.trans_lt heb⟩
    simp only [cutoffHamiltonian, Interaction.hamiltonian, cutoffInteraction, Pi.zero_apply,
      zero_smul, star_zero, add_zero, Finset.sum_const_zero] at ht
    simp only [Function.comp_apply, J]
    rw [hcas, electric_lTensor_cutoffState Λ s matter hd.isAdaptedBasis.casimir_eq, ht,
      map_smul]
  · rintro ⟨ψ, hψ, h⟩
    choose t ht hlt using fun i ↦ (h i).2
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
    have ha (e : E) := (hs.pos.trans_le (hs.le_link e)).le
    have ha' (e : E) : 0 ≤ a e := nonneg_of_mul_nonneg_left (ha e) hc.pos
    refine lt_of_le_of_lt (csInf_le (bddBelow_rayleighBounds_of_nonneg hD hU hT ha' 𝓢 m)
      ?_) (hlt i)
    obtain ⟨_, f, ev, hf, hev⟩ := exists_haar_eigenbasis μ hD hU hTh
    rw [← hcas] at hev
    rw [rayleighBounds_eq bM μ hD hU hf]
    simp only [couplingHamiltonian, Pi.zero_apply, zero_smul, star_zero, add_zero,
      Finset.sum_const_zero]
    exact mem_minMaxBoundsOn_of_eigenvectors
      (isAdjoint_of_eigenbasis _ (electric_link_productBasis bM Λ matter hev a))
      hψ (fun j ↦ (h j).1) ht (fun j ↦ hi j (Finset.mem_univ _))

end LGT.YangMills
