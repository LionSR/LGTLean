/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PairComponents
import LGTLean.Models.YangMills.StaticEnergyOrder

/-!
# A screening bound from the support and degree of a Wilson polynomial

Consider a continuous unitary matrix representation of a compact group with
scalar Casimir `C > 0`. A polynomial carrying the two static charges can be
used at any coupling. If it is supported on `S` and has degree at most `d e`
in link `e`, then

  `0 ≤ E(x,y) − E₀ ≤ ∑ e ∈ S, (a e * C * (d e)^2 + 2 * w e)`,

where `w e` bounds the sum of the magnetic operator bounds on plaquettes
incident to `e`. To see this, remove the incident plaquettes, insert the
polynomial on links in the constant state, and restore the plaquettes.
The two changes of magnetic couplings account for `2 * w e`.

This is a variational result for the question in arXiv:1701.06941, §4.2,
lines 1757–1768. The lattice is finite. We compare infima on finite sums of
products of representative functions, without a representation cutoff.
There is no assertion about the decay rate of a prepared string.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
variable {x y : V} {d : E → ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {a : E → ℝ}
  {P : Type*} [Fintype P] {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x}
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

include hD hU

private theorem quarkPair_le_of_disjoint_coeff
    (hT : IsColourBasis T) {C : ℝ} (hC0 : 0 < C)
    (hC : ∑ i, (T i).val * (T i).val = (C : ℂ) • 1) (ha : ∀ e, 0 < a e)
    (hxy : x ≠ y) (h : HasPairPolynomial D Λ x y d) {S : Finset E}
    (hd : ∀ e ∉ S, d e = 0) (β' : P → ℂ)
    (hp : ∀ p, β' p ≠ 0 → Disjoint S (plaq p).2.links) :
    groundEnergy Λ (quarkPair D x y) (pairBasis n x y) μ
      (couplingHamiltonian Λ (quarkPair D x y) T a β plaq) ≤
    leastEnergy (noMatterBasis V) μ (couplingHamiltonian Λ (noMatter V D) T a β' plaq) +
      ((∑ e ∈ S, a e * (C * d e ^ 2)) + ∑ p, 2 * ‖β p - β' p‖ * Fintype.card n) := by
  obtain ⟨A, hA, ⟨i, j, hn⟩, hg⟩ := h
  rw [← sub_le_iff_le_add]
  refine le_leastEnergy_of_constantOnLinks μ hD hU hT ha hp fun φ hφ hf hne ↦ ?_
  have hpos := re_latticeInner_self_pos μ hD hU (noMatterBasis V) hne
  rw [← le_div_iff₀ hpos, sub_le_iff_le_add]
  let t := (latticeInner (noMatterBasis V) μ φ
    (couplingHamiltonian Λ (noMatter V D) T a β' plaq φ)).re /
    (latticeInner (noMatterBasis V) μ φ φ).re
  have ht : (latticeInner (noMatterBasis V) μ φ
      (couplingHamiltonian Λ (noMatter V D) T a β' plaq φ)).re ≤
        t * (latticeInner (noMatterBasis V) μ φ φ).re := (div_le_iff₀ hpos).1 le_rfl
  refine groundEnergy_quarkPair_le_of_components μ hD hU hT ha hxy
    (fun a b ↦ A a b φ) (hg φ hφ) ⟨i, j, wilsonDegree_apply_ne_zero μ hD hU
      (hA i j) hd hf hne hn⟩ fun k l ↦ ?_
  rw [← add_assoc, add_mul]
  refine (re_latticeInner_couplingHamiltonian_le (noMatterBasis V) (noMatter V D) μ hD hU
    β' (A k l φ)).trans (add_le_add_left ?_ _)
  exact re_latticeInner_of_wilsonDegree_le μ hD hU hT hC0 hC (fun e ↦ (ha e).le)
    (hA k l) hd hf hp ht

/-- **Local screening at every coupling.** The potential is bounded in terms of
the supporting links and their incident magnetic terms. -/
theorem staticPotential_mem_Icc_of_hasPairPolynomial
    (hT : IsColourBasis T) {C : ℝ} (hC0 : 0 < C)
    (hC : ∑ i, (T i).val * (T i).val = (C : ℂ) • 1) (ha : ∀ e, 0 < a e)
    (hxy : x ≠ y) (h : HasPairPolynomial D Λ x y d) {S : Finset E}
    (hd : ∀ e ∉ S, d e = 0) {w : E → ℝ}
    (hw : ∀ e ∈ S, ∑ p with e ∈ (plaq p).2.links, 2 * ‖β p‖ * Fintype.card n ≤ w e) :
    (groundEnergy Λ (quarkPair D x y) (pairBasis n x y) μ
      (couplingHamiltonian Λ (quarkPair D x y) T a β plaq)) -
      (groundEnergy Λ (noMatter V D) (noMatterBasis V) μ
      (couplingHamiltonian Λ (noMatter V D) T a β plaq)) ∈
      Set.Icc 0 (∑ e ∈ S, (a e * (C * d e ^ 2) + 2 * w e)) := by
  refine ⟨sub_nonneg.mpr (groundEnergy_noMatter_le_of_static μ hD hU _ _ hT
    (fun e ↦ (ha e).le) (isAdjoint_quarkPair_charge hU x y)
      (h.exists_physical_ne_zero μ hD hU hxy)), ?_⟩
  obtain ⟨β', hp, hsum⟩ := exists_disjoint_magnetic_coeff n S hw
  have h1 := quarkPair_le_of_disjoint_coeff (β := β) μ hD hU hT hC0 hC ha hxy h hd β' hp
  have h2 := leastEnergy_le_add_magnetic (Λ := Λ) (β := β') (plaq := plaq) μ hD hU hT ha β
  simp_rw [norm_sub_rev (β' _) (β _)] at h2
  rw [groundEnergy_eq_minMaxValue (noMatterBasis V) μ hD hU,
    minMaxValue_physical_zero_eq_leastEnergy μ hD hU hT ha, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  linarith

end LGT.YangMills
