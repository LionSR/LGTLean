/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Examples.IsingBoundary.Terminals
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# Covariance of two spin products

We keep both factors obtained by switching a pair of sources between two
expansions. For two even products on disjoint supports, each factor on the
right then has an odd number of sources from each side. In particular two
estimates on odd correlations can be used together.

Compare Duminil-Copin, Goswami and Raoufi, arXiv:1808.00439v2,
`Correlation_decay_revision.tex`, lines 402–410, for the selection of a
component meeting both source sets. Here the graph has zero external field,
and the expansion uses edge subsets with a prescribed symmetric difference.
-/

open Finset
noncomputable section

namespace LGT.Ising.Boundary
open GroupElement (pairCharge)

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
  {src dst : E → V} {t : E → ℝ} {D : Finset E} {P Q : Finset V}

local notation "𝕊" => V → ZMod 2

omit [Fintype E] [Fintype V] in
private theorem switch_left [Finite V] {a b : 𝕊} (ha : Supported P a) (hb : Supported Q b)
    (h : CanSwitch src dst D (a + b))
    (hc : ∀ x ∈ P, ∀ y ∈ Q, ¬ CanSwitch src dst D (pairCharge x y)) :
    CanSwitch src dst D a := by
  induction P using Finset.strongInductionOn generalizing a with
  | _ P ih =>
    by_cases hz : a = 0
    · exact ⟨∅, empty_subset _, by simp [hz, bdry]⟩
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hz
    change a x ≠ 0 at hx
    have hxp := ha x hx
    have hxb : b x = 0 := by
      by_contra hn
      exact hc x hxp x (hb x hn) (canSwitch_refl _)
    obtain ⟨y, hxy, hy, he⟩ := h.partner (x := x) (by simpa [hxb] using hx)
    have hyb : b y = 0 := by
      by_contra hn
      exact hc x hxp y (hb y hn) he
    have hyp := ha y (by simpa [hyb] using hy)
    have hnew : Supported (P.erase x) (a + pairCharge x y) := by
      intro z hz
      refine mem_erase.mpr ⟨?_, ha.add (supported_pair hxp hyp) z hz⟩
      rintro rfl
      have hx1 := (Hypercube.zmod_two_eq_zero_or_one (a z)).resolve_left hx
      exact hz (by rw [Pi.add_apply, hx1, pair_left hxy]; decide)
    have H := ih (P.erase x) (erase_ssubset hxp) hnew
      (by rw [add_right_comm]; exact h.add he)
      (fun z hz ↦ hc z (mem_of_mem_erase hz))
    simpa only [cancel_pair] using H.add he

omit [Fintype V] [Fintype E] in
private theorem crossing [Finite V] {a b : 𝕊} (ha : Supported P a) (hb : Supported Q b)
    (hs : CanSwitch src dst D (a + b)) (g : 𝕊 → ℝ) (hn : ∀ p, 0 ≤ g p)
    (hi : ∀ p, CanSwitch src dst D p → g p = g 0) :
    g 0 ≤ g a + ∑ y ∈ Q, ∑ x ∈ P, g (pairCharge x y) := by
  by_cases hc : ∀ x ∈ P, ∀ y ∈ Q, ¬ CanSwitch src dst D (pairCharge x y)
  · rw [hi a (switch_left ha hb hs hc)]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ hn _)
  push Not at hc
  obtain ⟨x, hx, y, hy, hxy⟩ := hc
  refine le_add_of_nonneg_of_le (hn _) ?_
  rw [← hi _ hxy]
  calc
    _ ≤ ∑ z ∈ P, g (pairCharge z y) :=
      single_le_sum (f := fun z ↦ g (pairCharge z y)) (fun z _ ↦ hn _) hx
    _ ≤ _ := single_le_sum (f := fun w ↦ ∑ z ∈ P, g (pairCharge z w))
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ hn _) hy

theorem loop_crossing (ht : ∀ i, 0 ≤ t i) {a b : 𝕊}
    (ha : Supported P a) (hb : Supported Q b) :
    loopSum src dst t 0 * loopSum src dst t (a + b) ≤
      loopSum src dst t a * loopSum src dst t b +
        ∑ x ∈ P, ∑ y ∈ Q, loopSum src dst t (pairCharge x y) *
          loopSum src dst t (pairCharge x y + (a + b)) := by
  classical
  have he (p : 𝕊) := sum_pairWeight (src := src) (dst := dst) (t := t) p (a + b)
  have h₀ := he 0
  have h₁ := he a
  rw [zero_add] at h₀
  rw [← add_assoc, twice, zero_add] at h₁
  rw [← h₀, ← h₁]
  simp_rw [← he]
  let S := univ.filter fun D ↦ bdry src dst D = a + b
  rw [sum_comm (s := P)]
  have horiz (y : V) :
      (∑ x ∈ P, ∑ D ∈ S, pairWeight src dst t D (pairCharge x y)) =
        ∑ D ∈ S, ∑ x ∈ P, pairWeight src dst t D (pairCharge x y) := sum_comm
  rw [sum_congr (s₁ := Q) rfl (fun y _ ↦ horiz y)]
  rw [sum_comm (s := Q), ← sum_add_distrib]
  refine sum_le_sum fun D hD ↦ ?_
  apply crossing ha hb (show CanSwitch src dst D (a + b) from
    ⟨D, Subset.rfl, (mem_filter.mp hD).2⟩) (pairWeight src dst t D) (pairWeight_nonneg ht D)
  intro p hp
  simpa only [zero_add] using hp.invariant (t := t) 0

/-- On a zero-field Ising graph the covariance of two spin products is
bounded by a sum of products of two correlations. Compare the switch in
arXiv:1808.00439v2, lines 402–410. The variables `t` are the bond parameters
in the high-temperature expansion. The inequality includes repeated
terminals, zero bonds and identifications by bonds of parameter one.
An intersection of the supports contributes terms with `x = y`. For `t > 1`
on an edge this is an algebraic inequality for normalized signed weights. -/
theorem mean_chi_covariance_le (ht : ∀ i, 0 ≤ t i) {a b : 𝕊}
    (ha : Supported P a) (hb : Supported Q b) :
    mean src dst t (chi (a + b)) - mean src dst t (chi a) * mean src dst t (chi b) ≤
      ∑ x ∈ P, ∑ y ∈ Q, mean src dst t (chi (pairCharge x y)) *
        mean src dst t (chi (pairCharge x y + (a + b))) := by
  classical
  have h := loop_crossing (src := src) (dst := dst) ht ha hb
  have h₀ := loopSum_zero_pos (src := src) (dst := dst) ht
  simp_rw [mean_chi, div_mul_div_comm, ← sum_div]
  rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ h₀ (mul_pos h₀ h₀)]
  rw [← mul_assoc, mul_comm (loopSum src dst t (a + b)), add_comm _ (loopSum src dst t a * _)]
  exact mul_le_mul_of_nonneg_right h h₀.le

end LGT.Ising.Boundary
