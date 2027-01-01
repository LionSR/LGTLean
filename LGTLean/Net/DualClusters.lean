/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IsingRandomCluster
import LGTLean.Net.SpinClusters
import Mathlib.Algebra.CharP.Two
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# The dual clusters of a set of plaquettes

Let `S p ⊆ V`, `p ∈ P`, be sets of links (the boundaries of plaquettes), and let every `p` also be
a bond of a graph on `W`, from `src p` to `dst p` (the cubes on its two sides). The sets are
**exact** (`LGT.SpinClusters.IsExact`) if a set of plaquettes has no boundary exactly when it
consists of the bonds between a subset of `W` and its complement.

**Duality** (`LGT.SpinClusters.weight_eq_dual`): the weight of the open plaquettes `O` is, up to a
factor that does not depend on `O`, the random-cluster weight with two colours of the closed
plaquettes as bonds of the graph on `W`, with `a_p = 2 (1 - p)/p`. So every probability of a set of
closed plaquettes is one of the random-cluster model of the Ising model on `W`
(`LGT.SpinClusters.sum_compl_mul_weight_eq`), and the probability that two elements of `W` are
joined by closed plaquettes is the correlation of two spins with the couplings `t = 1 - p`
(`LGT.SpinClusters.prob_joined_eq_mean`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Ising

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpinClusters

variable {V P W : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype W]
  [DecidableEq W]

/-- **Exactness**: the sets of plaquettes without boundary are the cuts of the dual graph. -/
def IsExact (S : P → Finset V) (src dst : P → W) : Prop :=
  ∀ f : P → ZMod 2, chainBoundary S f = 0 ↔ ∃ g : W → ZMod 2, ∀ p, f p = g (src p) + g (dst p)

variable {S : P → Finset V} {src dst : P → W} {p : P → ℝ}

/-- The rank as a number of chains without boundary. -/
theorem half_pow_rank_eq (O : Finset P) : (1 / 2 : ℝ) ^ rank S O = (1 / 2) ^ O.card *
    (univ.filter fun f : P → ZMod 2 ↦ chainBoundary S f = 0 ∧ ∀ q ∉ O, f q = 0).card := by
  classical
  set t : P → ℝ := fun q ↦ if q ∈ O then 1 else 0 with ht
  have h1 : ∀ σ : V → ℤˣ, compatible S O σ = (1 / 2) ^ O.card * coupledWeight S t σ := fun σ ↦ by
    rw [compatible, prod_congr rfl fun q _ ↦ half_one_add_spin (S q) σ, prod_mul_distrib,
      prod_const, coupledWeight, ← prod_subset (subset_univ O) fun q _ hq ↦ by
        rw [ht]
        dsimp only
        rw [ite_eq_right hq, zero_mul, add_zero]]
    congr 1
    exact prod_congr rfl fun q hq ↦ by
      rw [ht]
      dsimp only
      rw [ite_eq_left hq, one_mul]
  have h2 := sum_chi_mul_compatible (S := S) O 0
  have h3 : ∀ σ : V → ℤˣ, chi 0 σ = 1 := fun σ ↦ by simp [chi]
  simp only [h3, one_mul, Submodule.zero_mem, ite_true, h1] at h2
  rw [← mul_sum, sum_coupledWeight_eq_chainSum] at h2
  have h4 : chainSum S t 0 =
      (univ.filter fun f : P → ZMod 2 ↦ chainBoundary S f = 0 ∧ ∀ q ∉ O, f q = 0).card := by
    have h5 : ∀ f : P → ZMod 2, ∏ q, chainWeight (t q) (f q) =
        if ∀ q ∉ O, f q = 0 then 1 else 0 := fun f ↦ by
      have h6 : ∀ q, chainWeight (t q) (f q) = if q ∉ O → f q = 0 then 1 else 0 := fun q ↦ by
        by_cases hq : q ∈ O <;> by_cases hf : f q = 0 <;> simp [chainWeight, ht, hq, hf]
      rw [prod_congr rfl fun q _ ↦ h6 q, prod_boole]
      simp only [mem_univ, true_implies]
    rw [chainSum, sum_congr rfl fun f _ ↦ h5 f, sum_boole, filter_filter]
  have hc : (Fintype.card (V → ℤˣ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [h4] at h2
  exact mul_left_cancel₀ hc (by linarith)

/-- The signs of a function with values modulo two. -/
def signEquivTwo (W : Type*) : (W → ℤˣ) ≃ (W → ZMod 2) where
  toFun s w := if s w = 1 then 0 else 1
  invFun g w := signTwo (g w)
  left_inv s := by
    funext w
    rcases Int.units_eq_one_or (s w) with h | h <;> simp [h, signTwo]
  right_inv g := by
    funext w
    rcases Hypercube.zmod_two_eq_zero_or_one (g w) with h | h <;> simp [h, signTwo]

/-- The spins without a change along any bond. -/
def constantCount (src dst : P → W) : ℕ :=
  (univ.filter fun g : W → ZMod 2 ↦ ∀ q, g (src q) + g (dst q) = 0).card

theorem constantCount_pos : 0 < constantCount src dst :=
  card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, fun _ ↦ by simp⟩⟩

/-- The spins that are constant on the clusters of closed plaquettes are the cuts, up to the
functions that are constant along all bonds. -/
theorem card_comp_eq (h : IsExact S src dst) (O : Finset P) :
    Nat.card (RandomCluster.comp (equalEnds src dst) ⊤ Oᶜ) = constantCount src dst *
      (univ.filter fun f : P → ZMod 2 ↦ chainBoundary S f = 0 ∧ ∀ q ∉ O, f q = 0).card := by
  classical
  set A := univ.filter fun g : W → ZMod 2 ↦ ∀ q ∉ O, g (src q) + g (dst q) = 0 with hA
  have h1 : Nat.card (RandomCluster.comp (equalEnds src dst) ⊤ Oᶜ) = A.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine card_bij' (fun s _ ↦ signEquivTwo W s) (fun g _ ↦ (signEquivTwo W).symm g)
      (fun s hs ↦ ?_) (fun g hg ↦ ?_) (fun s _ ↦ (signEquivTwo W).symm_apply_apply s)
        fun g _ ↦ (signEquivTwo W).apply_symm_apply g
    · refine mem_filter.2 ⟨mem_univ _, fun q hq ↦ ?_⟩
      have h2 := (RandomCluster.mem_comp.1 (mem_filter.1 hs).2).2 q (mem_compl.2 hq)
      have h3 : s (src q) = s (dst q) := h2
      simp only [signEquivTwo, Equiv.coe_fn_mk, h3]
      exact CharTwo.add_self_eq_zero _
    · refine mem_filter.2 ⟨mem_univ _, RandomCluster.mem_comp.2 ⟨Subgroup.mem_top _,
        fun q hq ↦ ?_⟩⟩
      have h2 := (mem_filter.1 hg).2 q (mem_compl.1 hq)
      have h3 : ∀ a b : ZMod 2, a + b = 0 → signTwo a = signTwo b := by decide
      exact h3 _ _ h2
  rw [h1]
  set d : (W → ZMod 2) → P → ZMod 2 := fun g q ↦ g (src q) + g (dst q) with hd
  have hadd : ∀ g g', d (g + g') = d g + d g' := fun g g' ↦ funext fun q ↦ by
    simp only [hd, Pi.add_apply]
    ring
  have hself : ∀ g : W → ZMod 2, g + g = 0 := fun g ↦ funext fun _ ↦ CharTwo.add_self_eq_zero _
  have hmaps : ∀ g ∈ A, d g ∈ univ.filter fun f : P → ZMod 2 ↦
      chainBoundary S f = 0 ∧ ∀ q ∉ O, f q = 0 := fun g hg ↦
    mem_filter.2 ⟨mem_univ _, (h _).2 ⟨g, fun _ ↦ rfl⟩, (mem_filter.1 hg).2⟩
  rw [card_eq_sum_card_fiberwise hmaps, sum_const_nat (m := constantCount src dst), mul_comm]
  intro f hf
  obtain ⟨-, hf1, hf2⟩ := mem_filter.1 hf
  obtain ⟨g₀, hg₀⟩ := (h f).1 hf1
  have hdg : d g₀ = f := funext fun q ↦ (hg₀ q).symm
  have hback : ∀ g : W → ZMod 2, g + g₀ + g₀ = g := fun g ↦ by rw [add_assoc, hself, add_zero]
  refine card_bij' (fun g _ ↦ g + g₀) (fun g _ ↦ g + g₀) (fun g hg ↦ ?_) (fun g hg ↦ ?_)
    (fun g _ ↦ hback g) fun g _ ↦ hback g
  · have h2 := (mem_filter.1 hg).2
    refine mem_filter.2 ⟨mem_univ _, fun q ↦ ?_⟩
    have h3 : d (g + g₀) = 0 := by
      rw [hadd, h2, hdg]
      exact funext fun _ ↦ CharTwo.add_self_eq_zero _
    exact congrFun h3 q
  · have h2 : d g = 0 := funext (mem_filter.1 hg).2
    have h3 : d (g + g₀) = f := by rw [hadd, h2, hdg, zero_add]
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun q hq ↦ ?_⟩, h3⟩
    exact (congrFun h3 q).trans (hf2 q hq)

/-- The factor between the two weights. -/
def dualFactor (src dst : P → W) (p : P → ℝ) : ℝ :=
  (constantCount src dst : ℝ)⁻¹ * ∏ q, p q / 2

theorem dualFactor_pos (hp : ∀ q, 0 < p q) : 0 < dualFactor src dst p :=
  mul_pos (inv_pos.2 (Nat.cast_pos.2 constantCount_pos)) (prod_pos fun q _ ↦ half_pos (hp q))

/-- **Duality of random clusters.** -/
theorem weight_eq_dual (h : IsExact S src dst) (hp : ∀ q, 0 < p q) (O : Finset P) :
    weight S p O = dualFactor src dst p *
      RandomCluster.weight (equalEnds src dst) (fun q ↦ 2 * (1 - p q) / p q) ⊤ Oᶜ := by
  have h1 : bernoulli p O * (1 / 2) ^ O.card = (∏ q, p q / 2) * ∏ q ∈ Oᶜ, 2 * (1 - p q) / p q := by
    rw [bernoulli_eq, ← prod_const, mul_right_comm, ← prod_mul_distrib, ← compl_eq_univ_sdiff,
      ← prod_mul_prod_compl O, mul_assoc, ← prod_mul_distrib]
    congr 1
    · exact prod_congr rfl fun q _ ↦ by ring
    · refine prod_congr rfl fun q _ ↦ ?_
      have := (hp q).ne'
      field_simp
  have h2 : (constantCount src dst : ℝ) ≠ 0 := Nat.cast_ne_zero.2 constantCount_pos.ne'
  rw [weight, half_pow_rank_eq, ← mul_assoc, h1, dualFactor, RandomCluster.weight,
    card_comp_eq h O]
  push_cast
  field_simp

/-- Sums over the closed plaquettes. -/
theorem sum_compl_mul_weight_eq (h : IsExact S src dst) (hp : ∀ q, 0 < p q) (F : Finset P → ℝ) :
    ∑ O, F Oᶜ * weight S p O = dualFactor src dst p *
      ∑ ω, F ω * RandomCluster.weight (equalEnds src dst) (fun q ↦ 2 * (1 - p q) / p q) ⊤ ω := by
  rw [mul_sum, ← Equiv.sum_comp (compl_involutive (α := Finset P)).toPerm]
  refine sum_congr rfl fun O _ ↦ ?_
  rw [weight_eq_dual h hp, Function.Involutive.coe_toPerm, compl_compl]
  ring

/-- **Two cubes joined by closed plaquettes** and the correlation of the dual Ising model. The
condition is that all spins that are constant along the closed plaquettes agree at `x` and `y`. -/
theorem prob_joined_eq_mean (h : IsExact S src dst) (hp : ∀ q, 0 < p q) (x y : W) :
    (∑ O, trivOn (at' x * at' y) (RandomCluster.comp (equalEnds src dst) ⊤ Oᶜ) * weight S p O) /
      ∑ O, weight S p O = mean src dst (fun q ↦ 1 - p q) fun s ↦ spin {x} s * spin {y} s := by
  have h1 := sum_compl_mul_weight_eq h hp fun ω ↦
    trivOn (at' x * at' y) (RandomCluster.comp (equalEnds src dst) ⊤ ω)
  have h2 := sum_compl_mul_weight_eq h hp fun _ ↦ 1
  simp only [one_mul] at h2
  rw [h1, h2, mul_div_mul_left _ _ (dualFactor_pos hp).ne',
    mean_pair_eq_clusterMean (a := fun q ↦ 2 * (1 - p q) / p q) (fun q ↦ by linarith [hp q])
      fun q ↦ by
        have := (hp q).ne'
        field_simp
        ring]
  rfl

end LGT.SpinClusters

end
