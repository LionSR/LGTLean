/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.LocalPair
import LGTLean.Models.YangMills.PolynomialScreening

/-!
# Screening on two short loops

Suppose a loop can carry the defining charge at degree `r`. On a lattice
with two nonempty loops at the charged sites, each without repeated links
and with disjoint sets of links, the potential is bounded in terms of the
two lengths. The bound is independent of the separation of the charges.
The two vertices need not lie in the same connected component.

This is a finite-lattice answer to the screening question of arXiv:1701.06941,
§4.2, lines 1757–1768, for representations with a vector polynomial and
a positive scalar Casimir. The link Hilbert spaces are not truncated.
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

include hD hU in
/-- **Screening from a one-loop vector.** The potential is at most the combined
length of the two loops times the local cost `a₀ C r² + 2 w`. Only on the two
loops does one need uniform bounds for the couplings and the incident weights. -/
theorem staticPotential_mem_Icc_of_hasLoopVector
    (hT : IsColourBasis T) {C : ℝ} (hC0 : 0 < C)
    (hC : ∑ i, (T i).val * (T i).val = (C : ℂ) • 1) (ha : ∀ e, 0 < a e)
    {r : ℕ} (hf : HasLoopVector D r)
    (hxy : x ≠ y) (p : Λ.Path x x) (q : Λ.Path y y) (hp : 0 < p.length) (hq : 0 < q.length)
    (hp' : p.links.card = p.length) (hq' : q.links.card = q.length)
    (hd : Disjoint p.links q.links) {a₀ w : ℝ}
    (ha₀ : ∀ e ∈ p.links ∪ q.links, a e ≤ a₀)
    (hw : ∀ e ∈ p.links ∪ q.links, ∑ z with e ∈ (plaq z).2.links,
      2 * ‖β z‖ * Fintype.card n ≤ w) :
    (groundEnergy Λ (quarkPair D x y) (pairBasis n x y) μ
      (couplingHamiltonian Λ (quarkPair D x y) T a β plaq)) -
      (groundEnergy Λ (noMatter V D) (noMatterBasis V) μ
      (couplingHamiltonian Λ (noMatter V D) T a β plaq)) ∈
      Set.Icc 0 (((p.length + q.length : ℕ) : ℝ) * (a₀ * (C * r ^ 2) + 2 * w)) := by
  let S := p.links ∪ q.links
  let d := fun e ↦ r * p.linkList.count e + r * q.linkList.count e
  have h : HasPairPolynomial D Λ x y d :=
    hasPairPolynomial_of_hasLoopVector p q hD hU hf hp hq hp' hq' hd
  have h0 : ∀ e ∉ S, d e = 0 := by
    intro e he
    simp only [S, Finset.mem_union, Lattice.Path.links_eq_toFinset_linkList, List.mem_toFinset,
      not_or] at he
    simp [d, List.count_eq_zero.mpr he.1, List.count_eq_zero.mpr he.2]
  have h1 := staticPotential_mem_Icc_of_hasPairPolynomial μ hD hU hT hC0 hC ha hxy h h0
    (w := fun _ ↦ w) hw
  refine ⟨h1.1, h1.2.trans ?_⟩
  have hc : S.card = p.length + q.length := by
    rw [Finset.card_union_of_disjoint hd, hp', hq']
  rw [← hc, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun e he ↦ add_le_add_left ?_ _
  have hle : d e ≤ r := loop_pair_degree_le p q hp' hq' hd r e
  exact mul_le_mul (ha₀ e he) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) _) hC0.le)
    (by positivity) ((ha e).le.trans (ha₀ e he))

end LGT.YangMills
