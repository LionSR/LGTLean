/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ExteriorFlux.MagneticTransport
import LGTLean.Models.YangMills.ExteriorFlux.Potential
import LGTLean.Models.YangMills.ExteriorFlux.StringCount
import LGTLean.Models.YangMills.StaticBand

/-!
# The lowest magnetic band of a pair of exterior charges

Let `R` be the distance and `w` the common electric coefficient. At zero magnetic
coupling each shortest path gives one state with energy `U = w R C_a`. Let `g`
be `w` times the electric price of an extra link. At strong coupling with
dressing error `η`, if `(2R+1) η < g`, then *exactly* this number of levels lie
within `η R` of `U` above the vacuum. All remaining levels are at least
`U + g - η (R+1)` above it. No near-degeneracy of the electric ground space
is assumed, and the magnetic levels inside the band may split.

The condition depends on the separation, independently of the total volume.
The Hamiltonian convention is arXiv:1503.02312v2, `eq:KS_Ham`, line 699.
-/

open Matrix ManyBody MeasureTheory Finset LGT.RepFunctions LGT.QubitEmbedding
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

/-- The excess energy above the string controls the number of additional
occupied links. Hence the wider intervals at high energy still miss the gap. -/
private theorem separate_string_intervals {u t s R g r : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hsep : (2 * R + 1) * r < g) (hcount : u + g * (s - R) ≤ t)
    (hgap : t = u ∨ u + g ≤ t) :
    (u - r * R ≤ t - r * s ∧ t + r * s ≤ u + r * R) ∨
      u + g - r * (R + 1) ≤ t - r * s := by
  have hrg : r < g := lt_of_le_of_lt
    (le_mul_of_one_le_left hr (by linarith only [hR])) hsep
  rcases hgap with rfl | h
  · have hs : s ≤ R := by
      have h := nonpos_of_mul_nonpos_right (show g * (s - R) ≤ 0 by linarith only [hcount])
        (hr.trans_lt hrg)
      exact sub_nonpos.mp h
    have hh := mul_le_mul_of_nonneg_left hs hr
    exact Or.inl ⟨sub_le_sub le_rfl hh, add_le_add le_rfl hh⟩
  right
  rcases le_total s (R + 1) with hs | hs
  · exact sub_le_sub h (mul_le_mul_of_nonneg_left hs hr)
  linarith only [hcount, mul_nonneg (sub_nonneg.mpr hrg.le) (sub_nonneg.mpr hs)]

variable {N : ℕ} [NeZero N] {V E : Type*} [LinearOrder V] [DecidableEq E]
  [Fintype V] [Fintype E] {Λ : Lattice V E} {x y : V} {a : ZMod N}
  {α : Type*} [Fintype α] [DecidableEq α] {T : α → lieAlgebra (specialUnitaryHom (Fin N))}
  {w : ℝ} {p : Λ.Path x y}

local notation "D₀" => specialUnitaryHom (Fin N)
local notation "G₀" => specialUnitaryGroup (Fin N) ℂ
local notation "M₀" => staticPair D₀ (exteriorHom N a.val) x y
local notation "B₀" => pairBasis (CompoundIndex N a.val) x y
local notation "𝓢" => GaugeSystem.physical (system Λ M₀)
local notation "𝓔" => GaugeSystem.electric (system Λ M₀) (fun _ ↦ (w : ℂ) • casimir T)

variable (ha : a ≠ 0) (hT : IsColourBasis T) (hxy : x ≠ y) (hw : 0 < w)
  (hp : ∀ q : Λ.Path x y, p.length ≤ q.length)

include ha hT hxy hw hp

private theorem electric_pair_alternative {ψ} (hψ : ψ ∈ 𝓢) (hn : ψ ≠ 0)
    {t : ℝ} (ht : 𝓔 ψ = (t : ℂ) • ψ) :
    t = w * (p.length * fluxCost a) ∨ w * (p.length * fluxCost a) + w * linkPrice N ≤ t := by
  have h := (electric_exteriorPair_gap ha hT hxy (g2 := w * 2) (by positivity) p hp).2
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_div_cancel_right₀ _ two_ne_zero] at h
  exact or_iff_not_imp_left.mpr (h t ⟨ψ, hψ, hn, ht⟩)

/-- A physical energy tuple either attains the electric minimum or pays
at least the extra-link price. -/
theorem physicalLinkEnergies_exteriorPair_gap {ξ : E → ℝ}
    (hξ : ξ ∈ physicalLinkEnergies Λ M₀ T) :
    (∑ e, w * ξ e) = w * (p.length * fluxCost a) ∨
      w * (p.length * fluxCost a) + w * linkPrice N ≤ ∑ e, w * ξ e := by
  obtain ⟨ψ, hψ, hn, he⟩ := hξ
  refine electric_pair_alternative ha hT hxy hw hp hψ hn ?_
  rw [electric_of_mem_linkEigenspace he]
  push_cast
  rfl

private theorem physicalLinkEnergies_pair_intervals {r : ℝ} (hr : 0 ≤ r)
    (hsep : (2 * (p.length : ℝ) + 1) * r < w * linkPrice N)
    {ξ : E → ℝ} (hξ : ξ ∈ physicalLinkEnergies Λ M₀ T) :
    let u := w * (p.length * fluxCost a)
    let t := ∑ e, w * ξ e
    let s : ℝ := (univ.filter fun e ↦ ξ e ≠ 0).card
    (u - r * p.length ≤ t - r * s ∧ t + r * s ≤ u + r * p.length) ∨
      u + w * linkPrice N - r * (p.length + 1) ≤ t - r * s := by
  classical
  refine separate_string_intervals hr (by positivity) hsep ?_ ?_
  · obtain ⟨z, hz, _⟩ := exists_centre_rootN (N := N)
    obtain ⟨_, C, q, A, J, hA, hd, rfl⟩ := exists_labels_of_mem_physicalLinkEnergies B₀
      hT hz (exterior_charge a hxy hz) hξ
    have h := hA.pair_count (two_le_of_residue_ne_zero ha) (neg_ne_zero.mpr ha) hd hp
    simp only [fluxCost_neg, Ne, ← hA.zero_iff] at h
    simpa only [Function.comp_apply, Ne, mul_add, mul_assoc, mul_sum] using
      mul_le_mul_of_nonneg_left h hw.le
  · exact physicalLinkEnergies_exteriorPair_gap ha hT hxy hw hp hξ

omit ha hT hxy [Fintype V] [Fintype E] [LinearOrder V] in
private theorem minWeight_const_iff (q : Λ.Path x y) :
    q.IsMinWeight (fun _ ↦ w) ↔ ∀ r : Λ.Path x y, q.length ≤ r.length := by
  constructor
  · intro h r
    have he := h.2 p (p.card_links_eq_length_of_shortest hp)
    simp only [sum_const, nsmul_eq_mul, h.1, p.card_links_eq_length_of_shortest hp] at he
    have hle : q.length ≤ p.length := by exact_mod_cast le_of_mul_le_mul_right he hw
    exact hle.trans (hp r)
  intro h
  have hh := q.card_links_eq_length_of_shortest h
  refine ⟨hh, fun r hr ↦ ?_⟩
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hh, hr]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h r) hw.le

private theorem shortest_rank :
    0 < Module.finrank ℂ ↥(𝓢 ⊓ Module.End.eigenspace 𝓔 ((w * (p.length * fluxCost a) : ℝ) : ℂ)) ∧
      Module.finrank ℂ ↥(𝓢 ⊓ Module.End.eigenspace 𝓔 ((w * (p.length * fluxCost a) : ℝ) : ℂ)) =
        Nat.card {q : Λ.Path x y // ∀ r : Λ.Path x y, q.length ≤ r.length} := by
  have hm := (minWeight_const_iff hw hp p).mpr hp
  have he : (∑ _e ∈ p.links, w) * fluxCost a = w * (p.length * fluxCost a) := by
    rw [sum_const, nsmul_eq_mul, hm.1, mul_comm _ w, mul_assoc]
  rw [← he]
  constructor
  · rw [finrank_exteriorPair_ground ha hT hxy (fun _ ↦ hw) hm]
    have : Nonempty {s : Finset E | ∃ q : Λ.Path x y, q.IsMinWeight (fun _ ↦ w) ∧ q.links = s} :=
      ⟨_, p, hm, rfl⟩
    exact Nat.card_pos
  · rw [finrank_exteriorPair_ground_eq_card_paths ha hT hxy (fun _ ↦ hw) hm]
    simp only [minWeight_const_iff hw hp]

variable [MeasurableSpace G₀] [BorelSpace G₀] (μ : Measure G₀)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  {P : Type*} [Fintype P] {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x}
  {Δ v : ℝ} {k d : ℕ}

/-- A physical interval estimate with any uniform cutoff error induces a
band of the same size as the family of shortest strings. -/
theorem exteriorPair_magnetic_band_of_intervals
    (hs : IsStrongCoupling Λ N (fun _ ↦ w) plaq β (fundamentalCasimir (Fin N)) Δ v k d)
    {ρ : Finset E → ℝ} {δ r : ℝ}
    (hcut : ∀ {j : ℕ} {T' : Fin j → lieAlgebra D₀} {γ : P → ℂ}, IsColourBasis T' →
      IsCutoffError Λ M₀ T' μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
        (fun _ ↦ w) plaq γ Δ v k d ρ)
    (hδ : 0 ≤ δ) (hsep : w * (p.length * fluxCost a) + δ < r)
    (hr : r ≤ w * (p.length * fluxCost a) + w * linkPrice N)
    (hi : ∀ ξ ∈ physicalLinkEnergies Λ M₀ T,
      let u := w * (p.length * fluxCost a)
      let t := ∑ e, w * ξ e
      let b := ρ (univ.filter fun e ↦ ξ e ≠ 0)
      (u - δ ≤ t - b ∧ t + b ≤ u + δ) ∨ r ≤ t - b)
    (m : ℕ) :
    let U := w * (p.length * fluxCost a)
    let M := Nat.card {q : Λ.Path x y // ∀ s : Λ.Path x y, q.length ≤ s.length}
    let A := couplingHamiltonian Λ M₀ T (fun _ ↦ w) β plaq
    let Z := minMaxValue B₀ μ A 𝓢 m - vacuumEnergy Λ T μ (fun _ ↦ w) plaq β
    (m < M → (rayleighBounds B₀ μ A 𝓢 m).Nonempty ∧ |Z - U| ≤ δ) ∧
    (M ≤ m → (rayleighBounds B₀ μ A 𝓢 m).Nonempty → r ≤ Z) := by
  intro U M A Z
  have hu : U < r := (le_add_of_nonneg_right hδ).trans_lt hsep
  letI : Fact (1 < N) := ⟨two_le_of_residue_ne_zero ha⟩
  have hc := hasLinkGap_specialUnitary hT
  have hs' : IsStrongCoupling Λ (Fintype.card (Fin N)) (fun _ ↦ w) plaq β
      (fundamentalCasimir (Fin N)) Δ v k d := by simpa only [Fintype.card_fin] using hs
  have hgap : ∀ ξ ∈ physicalLinkEnergies Λ M₀ T,
      (∑ e, w * ξ e) + ρ (univ.filter fun e ↦ ξ e ≠ 0) ≤ U + δ ∨
      r ≤ (∑ e, w * ξ e) - ρ (univ.filter fun e ↦ ξ e ≠ 0) :=
    fun ξ hξ ↦ (hi ξ hξ).imp_left And.right
  obtain ⟨hpos, hrank⟩ := shortest_rank ha hT hxy hw hp
  have hiff := minMaxValue_sub_vacuumEnergy_le_iff_lt_finrank continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT hc hs' hcut hgap B₀ hsep hu hpos (fun ψ hψ hn t ht htr ↦ by
      rcases electric_pair_alternative ha hT hxy hw hp hψ hn ht with he | he
      · exact he
      exact False.elim (htr.not_ge (hr.trans he))) m
  rw [hrank] at hiff
  constructor
  · intro hm
    obtain ⟨hne, hhi⟩ := hiff.mpr hm
    refine ⟨hne, abs_le.mpr ⟨?_, sub_le_iff_le_add'.mpr hhi⟩⟩
    obtain ⟨ξ, hξ, hb⟩ := exists_physicalLinkEnergies_minMaxValue_of_cutoffError
      continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup hT hc hs' (fun h ↦ hcut h) hne
    have hlo : (∑ e, w * ξ e) - ρ (univ.filter fun e ↦ ξ e ≠ 0) ≤ Z := by
      change |Z - ∑ e, w * ξ e| ≤ ρ (univ.filter fun e ↦ ξ e ≠ 0) at hb
      linarith only [(abs_le.mp hb).1]
    rcases hi ξ hξ with h | h
    · have hle : U - δ ≤ Z := h.1.trans hlo
      linarith only [hle]
    exact False.elim (hsep.not_ge (h.trans (hlo.trans hhi)))
  · intro hm hne
    exact (minMaxValue_sub_vacuumEnergy_gap continuous_specialUnitaryHom
      specialUnitaryHom_mem_unitaryGroup hT hc hs' hcut hgap hne).resolve_left
        fun hlow ↦ hm.not_gt (hiff.mp ⟨hne, hlow⟩)

/-- **Counting the magnetic string band.** Numbering min–max values from zero,
exactly the first `M` are in the low band, where `M` counts shortest paths.
The second implication concerns indices for which the trial spaces exist.
The width and the separation condition are independent of the lattice volume. -/
theorem exteriorPair_magnetic_band
    (hs : IsStrongCoupling Λ N (fun _ ↦ w) plaq β (fundamentalCasimir (Fin N)) Δ v k d)
    (hsep : (2 * (p.length : ℝ) + 1) * dressingError v k d < w * linkPrice N) (m : ℕ) :
    let U := w * (p.length * fluxCost a)
    let η := dressingError v k d
    let M := Nat.card {q : Λ.Path x y // ∀ r : Λ.Path x y, q.length ≤ r.length}
    let A := couplingHamiltonian Λ M₀ T (fun _ ↦ w) β plaq
    let Z := minMaxValue B₀ μ A 𝓢 m - vacuumEnergy Λ T μ (fun _ ↦ w) plaq β
    (m < M → (rayleighBounds B₀ μ A 𝓢 m).Nonempty ∧ |Z - U| ≤ η * p.length) ∧
    (M ≤ m → (rayleighBounds B₀ μ A 𝓢 m).Nonempty →
      U + w * linkPrice N - η * (p.length + 1) ≤ Z) := by
  have hη : 0 ≤ dressingError v k d := by
    have := hs.nonneg
    unfold dressingError
    positivity
  refine exteriorPair_magnetic_band_of_intervals ha hT hxy hw hp μ hs
    (ρ := fun J ↦ dressingError v k d * J.card) (fun _ ↦ isCutoffError_card)
    (by positivity) ?_ (sub_le_self _ (by positivity)) ?_ m
  · linarith only [hsep]
  · exact fun _ hξ ↦ physicalLinkEnergies_pair_intervals ha hT hxy hw hp hη hsep hξ

end LGT.YangMills
