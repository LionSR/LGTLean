/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.AxialHeight
import LGTLean.Models.YangMills.ExteriorFlux.MagneticPotential
import LGTLean.Models.YangMills.ExteriorFlux.OccupiedCuts
import LGTLean.Models.YangMills.PackingBound

/-!
# Quadratic stability of static strings

Consider a static exterior charge `a` and its conjugate at distance `R`,
with `m = min(a,N-a) ≥ 2`. On a singleton distance cut the occupied link
cannot have the defining Casimir. A bare magnetic plaquette there must
fill all its links. For the defining charge and its dual the same argument
works when every nonempty plaquette contains a transverse link. In that
case we mark only these links. Away from singleton cuts the electric energy pays for
near-resonant plaquettes. The packing bound converts the selection rule
into a quadratic correction, with no dependence of the threshold on the
volume, the separation, or the degeneracy of the electric string.

The reference laws are arXiv:hep-lat/0107007v2, Appendix A.3, (56)–(59),
and the Hamiltonian of arXiv:1503.02312v2, `eq:KS_Ham`, line 699.
This is a finite-volume inequality at nonzero magnetic coupling.
-/

open Matrix ManyBody MeasureTheory Finset LGT.RepFunctions LGT.QubitEmbedding

noncomputable section

namespace LGT.RepFunctions

theorem IsFluxMinimum.unforced_bounds
    {N : ℕ} [NeZero N] {V E : Type*} [DecidableEq V] [Finite V] [DecidableEq E] [Fintype E]
    {Λ : Lattice V E} {x y : V} {a : ZMod N} {R : ℕ} {φ : V → ℤ}
    {ι : Type*} {C : ι → ℝ} {q : ι → ZMod N} {A : ZMod N → ι} {J : E → ι}
    (hA : IsFluxMinimum C q A) (ha : a ≠ 0)
    (hd : Λ.divergence (fun e ↦ q (J e)) = Lattice.pairCharge x y (-a))
    (hφ : ∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1) (hx : φ x = 0) (hy : φ y = R) :
    let B := Λ.unforcedLinks φ R (univ.filter fun e ↦ C (J e) ≠ 0)
    (2 ≤ a.valMinAbs.natAbs → ∀ e ∉ B, C (J e) ≠ fundamentalCasimir (Fin N)) ∧
      R * fluxCost a + B.card * unforcedPrice a ≤ ∑ e, C (J e) := by
  have hN : 2 ≤ N := two_le_of_residue_ne_zero ha
  have hpos : 0 < fundamentalCasimir (Fin N) :=
    (mul_pos two_pos (unforcedPrice_pos ha)).trans_le (two_mul_unforcedPrice_le a)
  let s := univ.filter fun e ↦ C (J e) ≠ 0
  have hs (e : E) (he : e ∉ s) : q (J e) = 0 := by
    have he₀ : C (J e) = 0 := by simpa [s] using he
    rw [hA.zero_iff.mp he₀, hA.right_inv]
  constructor
  · intro hm e he heq
    have hmem : e ∈ s := mem_filter.mpr ⟨mem_univ _, ne_of_eq_of_ne heq hpos.ne'⟩
    have h := hA.le (J e)
    rcases Lattice.eq_or_neg_of_notMem_unforcedLinks hd hs hx hy hmem he with hf | hf <;>
      simp only [hf, fluxCost_neg] at h <;>
      exact (fundamentalCasimir_lt_fluxCost hm).not_ge (h.trans_eq heq)
  have hc (e : E) (he : e ∈ s) : fundamentalCasimir (Fin N) ≤ C (J e) := by
    have hr : fundamentalCasimir (Fin N) ≤ 1 * fundamentalCasimir (Fin N) := by rw [one_mul]
    have h := (effectiveFluxCost_nonneg zero_le_one hr (q (J e))).trans
      (hA.effectiveFluxCost_le hN zero_le_one hr (J e))
    rw [ite_eq_left (mem_filter.mp he).2, one_mul] at h
    exact sub_nonneg.mp h
  have h := fluxCost_add_unforcedPrice_le_sum (neg_ne_zero.mpr ha) hφ hx hy hd hs (fun e ↦ hA.le (J e)) hc
  simpa only [fluxCost_neg, unforcedPrice_neg] using h

end LGT.RepFunctions

namespace LGT.YangMills

variable {N : ℕ} [NeZero N] {V E : Type*} [LinearOrder V] [Fintype V]
  [DecidableEq E] [Fintype E] {Λ : Lattice V E} {x y : V} {a : ZMod N}
  {α : Type*} [Fintype α] [DecidableEq α] {T : α → lieAlgebra (specialUnitaryHom (Fin N))}
  {P : Type*} [Fintype P] {w : ℝ} {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x}
  {R : ℕ} {φ : V → ℤ}

local notation "D₀" => specialUnitaryHom (Fin N)
local notation "G₀" => specialUnitaryGroup (Fin N) ℂ
local notation "C₁" => fundamentalCasimir (Fin N)
local notation "M₀" => staticPair D₀ (exteriorHom N a.val) x y
local notation "B₀" => pairBasis (CompoundIndex N a.val) x y

/-- Two consequences of the same electric labels. At absolute residue at least two the
defining Casimir is excluded outside the exceptional links, and each exceptional link
pays an excess energy proportional to `m-1`. -/
theorem physicalLinkEnergies_unforced (hT : IsColourBasis T) (hxy : x ≠ y)
    (ha : a ≠ 0)
    (hφ : ∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1) (hx : φ x = 0) (hy : φ y = R)
    {ξ : E → ℝ} (hξ : ξ ∈ physicalLinkEnergies Λ M₀ T) :
    let B := Λ.unforcedLinks φ R (univ.filter fun e ↦ ξ e ≠ 0)
    (2 ≤ a.valMinAbs.natAbs → ∀ e ∉ B, ξ e ≠ C₁) ∧
      R * fluxCost a + B.card * unforcedPrice a ≤ ∑ e, ξ e := by
  obtain ⟨z, hz, _⟩ := exists_centre_rootN (N := N)
  obtain ⟨_, C, q, A, J, hA, hd, rfl⟩ :=
    exists_labels_of_mem_physicalLinkEnergies B₀ hT hz (exterior_charge a hxy hz) hξ
  exact hA.unforced_bounds ha hd hφ hx hy

variable [MeasurableSpace G₀] [BorelSpace G₀] (μ : Measure G₀) [IsProbabilityMeasure μ]
  {Δ v : ℝ} {k d : ℕ} (hxy : x ≠ y) (ha : a ≠ 0) (hw : 0 < w)
  (hp : ∀ i, (plaq i).2.links.card = (plaq i).2.length)
  (hs : IsStrongCoupling Λ N (fun _ ↦ w) plaq β C₁ Δ v k d)
  (hsmall : 4 * k * d * dressingError v k d ≤ w * unforcedPrice a)

include hxy ha hw hp hs hsmall in
/-- The bound holds on all adapted cutoffs and for every interpolation
of the plaquette coefficients satisfying the same norm estimate. -/
theorem isCutoffError_exterior (hφ : ∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1)
    (hx : φ x = 0) (hy : φ y = R)
    (hmark : 2 ≤ a.valMinAbs.natAbs ∨ ∀ i, (plaq i).2.links.Nonempty →
      ∃ e ∈ (plaq i).2.links, φ (Λ.src e) = φ (Λ.dst e))
    {j : ℕ} {T' : Fin j → lieAlgebra D₀} {γ : P → ℂ} (hT' : IsColourBasis T') :
    IsCutoffError Λ M₀ T' μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
      (fun _ ↦ w) plaq γ Δ v k d
      (fun J ↦ packingError (w * unforcedPrice a) Δ (dressingError v k d) k d * J.card +
        w * unforcedPrice a / 2 * (Λ.unforcedLinks φ R J).card) := by
  classical
  have hpos : 0 < C₁ := (mul_pos two_pos (unforcedPrice_pos ha)).trans_le
    (two_mul_unforcedPrice_le a)
  rcases hmark with hm | hflat
  · exact isCutoffError_quadratic hT'.sum_mul_self_eq_fundamentalCasimir hpos.ne' hp
      (M := fun i ↦ (plaq i).2.links) (fun _ ↦ ⟨Subset.rfl, id⟩)
      (Λ.unforcedLinks φ R) (fun _ i h ↦ (plaq i).2.links_subset_unforcedLinks (hp i) h φ R)
      (fun _ hξ _ e _ ↦ (physicalLinkEnergies_unforced hT' hxy ha hφ hx hy hξ).1 hm e)
      hs (mul_pos hw (unforcedPrice_pos ha)) hsmall
  let M := fun i ↦ (plaq i).2.links.filter fun e ↦ φ (Λ.src e) = φ (Λ.dst e)
  refine isCutoffError_quadratic hT'.sum_mul_self_eq_fundamentalCasimir hpos.ne' hp
    (M := M) (fun i ↦ ⟨filter_subset _ _, ?_⟩)
    (Λ.unforcedLinks φ R) (fun _ i h e he ↦
      Lattice.mem_unforcedLinks_of_eq (h he) (mem_filter.mp he).2)
    ?_ hs (mul_pos hw (unforcedPrice_pos ha)) hsmall
  · intro hi
    obtain ⟨e, he, he'⟩ := hflat i hi
    exact ⟨e, mem_filter.mpr ⟨he, he'⟩⟩
  · intro ξ _ i e he hn heq
    exact hn (Lattice.mem_unforcedLinks_of_eq
      (mem_filter.mpr ⟨mem_univ _, ne_of_eq_of_ne heq hpos.ne'⟩) (mem_filter.mp he).2)

theorem unforced_interval_lower {t u g δ s b L : ℝ}
    (hδ : 0 ≤ δ) (hs : s ≤ L + b) (ht : u + g * b ≤ t) :
    u - δ * L + (g / 2 - δ) * b ≤ t - (δ * s + g / 2 * b) := by
  linarith only [ht, mul_le_mul_of_nonneg_left hs hδ]

variable [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (hT : IsColourBasis T)
  {p : Λ.Path x y} (hheight : HasStringHeight Λ plaq x y p.length a.valMinAbs.natAbs)

include hT hxy ha hw hp hs hsmall hheight

/-- **Quadratic magnetic correction to the static potential.** The error per
link is at most `η² (2kd/g + (k+1)/Δ)`, where `η = 2 e 2^(k/2) v d` and
`g = w (N+1)(m-1)/(2N)` for `m ≥ 2` and `g = w C₁ / 2` for `m = 1`. Both the error and the hypotheses are uniform in
volume and separation. No uniqueness of a shortest path is assumed. -/
theorem exteriorPotential_quadratic :
    let U := w * (p.length * fluxCost a)
    let δ := packingError (w * unforcedPrice a) Δ (dressingError v k d) k d
    U - exteriorPotential Λ T μ (fun _ ↦ w) β plaq x y a ∈ Set.Icc 0 (δ * p.length) := by
  intro U δ
  have hN : 2 ≤ N := two_le_of_residue_ne_zero ha
  letI : Fact (1 < N) := ⟨hN⟩
  have hc := hasLinkGap_specialUnitary hT
  have ht := p.card_links_eq_length_of_shortest hheight.le_length
  refine ⟨sub_nonneg.mpr ?_, ?_⟩
  · have h := exteriorPotential_le μ β plaq hT (fun _ ↦ hw.le) hxy p ht a
    rw [sum_const, nsmul_eq_mul, ht, mul_comm _ w, mul_assoc] at h
    exact h
  obtain ⟨φ, hφ, hx, hy, hmark⟩ := hheight
  have hne := rayleighBounds_nonempty_exterior μ (T := T) (w := fun _ ↦ w)
    (β := β) (plaq := plaq) a hxy ⟨p⟩
  obtain ⟨ξ, hξ, hb⟩ := exists_physicalLinkEnergies_minMaxValue_of_cutoffError
    continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup hT hc
    (by simpa only [Fintype.card_fin] using hs)
    (fun h ↦ isCutoffError_exterior μ hxy ha hw hp hs hsmall hφ hx hy hmark h) hne
  let J := univ.filter fun e ↦ ξ e ≠ 0
  let B := Λ.unforcedLinks φ p.length J
  have he := (physicalLinkEnergies_unforced hT hxy ha hφ hx hy hξ).2
  have ht' : U + w * unforcedPrice a * B.card ≤ ∑ e, w * ξ e := by
    unfold U
    rw [← mul_sum, mul_assoc w, mul_comm (unforcedPrice a), ← mul_add]
    exact mul_le_mul_of_nonneg_left he hw.le
  have hδ := hs.packingError_mem_Icc (mul_pos hw (unforcedPrice_pos ha)) hsmall
  have hJ : (J.card : ℝ) ≤ p.length + (B.card : ℝ) := by
    exact_mod_cast Λ.card_le_add_card_unforcedLinks φ p.length J
  have hl := (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hδ.2) (Nat.cast_nonneg B.card))).trans
    (unforced_interval_lower hδ.1 hJ ht')
  rw [exteriorPotential_eq_minMaxValue_sub μ hT hs ha]
  linarith only [hl, (abs_le.mp hb).1]

end LGT.YangMills
