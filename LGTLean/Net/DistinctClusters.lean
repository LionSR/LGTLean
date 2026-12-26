/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.JoinedExcess

/-!
# Connections in distinct clusters of the random-cluster model

The random clusters of the Ising model on a finite graph, with the weights `Π_{e ∈ ω} a_e 2^{k(ω)}`
(`LGTLean/Net/IsingRandomCluster.lean`). Two vertices are joined if every configuration that is
constant along the open links agrees at them.

* `LGT.Ising.sum_unforced_le` — **one cluster after the other**: let `U` be the set of the vertices
  that are not joined to `B`. A bound that holds for the free model on every subset `S` holds for
  the model inside `U`, given the clusters that meet `B`.
* `LGT.Ising.prob_two_distinct_le` — the probability that `x₁` is joined to `y₁`, and `x₂` to `y₂`
  by another cluster, is at most the product of the probabilities of the two connections. For the
  second one, the free model on a subset has smaller correlations than that on the whole graph
  (`LGT.Ising.clusterMean_inner_le`).

The first statement can be used again for the second factor, so it gives the bound for chains of
connections.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.RandomCluster

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {src dst : E → V} {a : E → ℝ}

theorem inner_nonneg (ha : ∀ e, 0 ≤ a e) (S : Finset V) (e : E) : 0 ≤ inner src dst S a e := by
  unfold inner
  split_ifs
  exacts [ha e, le_rfl]

/-- **One cluster after the other.** `f` is a function of the set `U` of the vertices that are not
joined to `B`, and `g U` a function of the open links inside `U`. If the mean of `g S` in the free
model on `S` is at most `M` for every `S`, then the mean of `f(U) g_U` is at most `M` times that of
`f(U)`. -/
theorem sum_unforced_le (ha : ∀ e, 0 ≤ a e) (B : Finset V) {f : Finset V → ℝ}
    (hf : ∀ S, 0 ≤ f S) {g : Finset V → Finset E → ℝ} {M : ℝ}
    (hg : ∀ S, f S ≠ 0 → Disjoint S B →
      ∑ ω, g S ω * RandomCluster.weight (equalEnds src dst) (inner src dst S a) ⊤ ω ≤
        M * ∑ ω, RandomCluster.weight (equalEnds src dst) (inner src dst S a) ⊤ ω) :
    ∑ ω, f (unforced src dst B ω) *
        g (unforced src dst B ω) (ω ∩ insideLinks src dst (unforced src dst B ω)) *
          RandomCluster.weight (equalEnds src dst) a (plus B) ω ≤
      M * ∑ ω, f (unforced src dst B ω) *
        RandomCluster.weight (equalEnds src dst) a (plus B) ω := by
  classical
  rw [← sum_fiberwise (s := univ) (g := unforced src dst B), mul_sum,
    ← sum_fiberwise (s := univ) (g := unforced src dst B)]
  refine sum_le_sum fun S _ ↦ ?_
  rw [← mul_sum]
  by_cases hS : Disjoint S B
  · by_cases hfS : f S = 0
    · rw [sum_eq_zero fun ω hω ↦ by rw [(mem_filter.1 hω).2, hfS, zero_mul, zero_mul],
        sum_eq_zero fun ω hω ↦ by rw [(mem_filter.1 hω).2, hfS, zero_mul], mul_zero]
    · have h1 := sum_unforced_eq (src := src) (dst := dst) a hS (g S)
      have h2 := sum_unforced_eq (src := src) (dst := dst) a hS fun _ ↦ 1
      simp only [one_mul] at h2
      have hc : (0 : ℝ) < Nat.card (plus S) := Nat.cast_pos.2 Nat.card_pos
      have h3 : 0 ≤ ∑ ω ∈ (insideLinks src dst S)ᶜ.powerset with unforced src dst B ω = S,
          ∏ e ∈ ω, a e := sum_nonneg fun ω _ ↦ prod_nonneg fun e _ ↦ ha e
      have h4 := mul_le_mul_of_nonneg_right (hg S hfS hS) h3
      rw [← h1, mul_assoc, ← h2, ← mul_assoc] at h4
      have h5 := le_of_mul_le_mul_right h4 hc
      have e1 : ∑ ω with unforced src dst B ω = S, f (unforced src dst B ω) *
          g (unforced src dst B ω) (ω ∩ insideLinks src dst (unforced src dst B ω)) *
            RandomCluster.weight (equalEnds src dst) a (plus B) ω =
          f S * ∑ ω with unforced src dst B ω = S, g S (ω ∩ insideLinks src dst S) *
            RandomCluster.weight (equalEnds src dst) a (plus B) ω := by
        rw [mul_sum]
        exact sum_congr rfl fun ω hω ↦ by rw [(mem_filter.1 hω).2, mul_assoc]
      have e2 : ∑ ω with unforced src dst B ω = S, f (unforced src dst B ω) *
          RandomCluster.weight (equalEnds src dst) a (plus B) ω =
          f S * ∑ ω with unforced src dst B ω = S,
            RandomCluster.weight (equalEnds src dst) a (plus B) ω := by
        rw [mul_sum]
        exact sum_congr rfl fun ω hω ↦ by rw [(mem_filter.1 hω).2]
      rw [e1, e2, mul_left_comm]
      exact mul_le_mul_of_nonneg_left h5 (hf S)
  · have h1 : (univ.filter fun ω ↦ unforced src dst B ω = S) = ∅ :=
      filter_eq_empty_iff.2 fun ω _ h ↦ hS (h ▸ disjoint_unforced ω)
    rw [h1, sum_empty, sum_empty, mul_zero]

/-- The free model on a subset has smaller correlations. -/
theorem clusterMean_inner_le (ha : ∀ e, 0 ≤ a e) (S : Finset V) (x y : V) :
    clusterMean src dst (inner src dst S a) ⊤ (at' x * at' y) ≤
      clusterMean src dst a ⊤ (at' x * at' y) :=
  clusterMean_pair_mono (inner_nonneg ha S) (fun e ↦ by
    unfold inner
    split_ifs
    exacts [le_rfl, ha e]) x y

/-! ### Two connections -/

/-- One spin can be fixed: this is a factor of two. -/
theorem card_comp_top (x : V) (ω : Finset E) : Nat.card (comp (equalEnds src dst) ⊤ ω) =
    2 * Nat.card (comp (equalEnds src dst) (plus {x}) ω) := by
  have h2 : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_units_int]
  rw [← h2, ← Nat.card_prod]
  have hmem : ∀ (σ : V → ℤˣ) (u : ℤˣ), σ ∈ comp (equalEnds src dst) ⊤ ω →
      (fun v ↦ u * σ v) ∈ comp (equalEnds src dst) ⊤ ω := fun σ u hσ ↦
    mem_comp.2 ⟨Subgroup.mem_top _, fun e he ↦
      congrArg (u * ·) ((mem_comp.1 hσ).2 e he : σ (src e) = σ (dst e))⟩
  have hle : ∀ {σ : V → ℤˣ}, σ ∈ comp (equalEnds src dst) (plus {x}) ω →
      σ ∈ comp (equalEnds src dst) ⊤ ω := fun h ↦ comp_mono le_top (Subset.refl ω) h
  refine Nat.card_congr
    { toFun := fun σ ↦ (σ.val x, ⟨fun v ↦ σ.val x * σ.val v, mem_comp.2 ⟨fun b hb ↦ ?_,
        (mem_comp.1 (hmem σ.val (σ.val x) σ.property)).2⟩⟩)
      invFun := fun p ↦ ⟨fun v ↦ p.1 * p.2.val v, hmem _ _ (hle p.2.property)⟩
      left_inv := fun σ ↦ Subtype.ext (funext fun v ↦ ?_)
      right_inv := fun p ↦ ?_ }
  · rw [mem_singleton.1 hb]
    exact Int.units_mul_self _
  · change σ.val x * (σ.val x * σ.val v) = σ.val v
    rw [← mul_assoc, Int.units_mul_self, one_mul]
  · have h1 : p.2.val x = 1 := (mem_comp.1 p.2.property).1 x (mem_singleton_self x)
    refine Prod.ext ?_ (Subtype.ext (funext fun v ↦ ?_))
    · change p.1 * p.2.val x = p.1
      rw [h1, mul_one]
    · change p.1 * p.2.val x * (p.1 * p.2.val v) = p.2.val v
      rw [h1, mul_one, ← mul_assoc, Int.units_mul_self, one_mul]

theorem weight_top (x : V) (ω : Finset E) : RandomCluster.weight (equalEnds src dst) a ⊤ ω =
    2 * RandomCluster.weight (equalEnds src dst) a (plus {x}) ω := by
  rw [RandomCluster.weight, RandomCluster.weight, card_comp_top x]
  push_cast
  ring

/-- A connection of a vertex that is not joined to `B` uses only links between such vertices. -/
theorem trivOn_inside_le {B : Finset V} {ω : Finset E} {x : V} (hx : x ∈ unforced src dst B ω)
    (y : V) : trivOn (at' x * at' y) (comp (equalEnds src dst) ⊤ ω) ≤
      trivOn (at' x * at' y) (comp (equalEnds src dst) ⊤
        (ω ∩ insideLinks src dst (unforced src dst B ω))) := by
  set U := unforced src dst B ω with hU
  unfold trivOn
  split_ifs with h1 h2 h2
  · exact le_rfl
  · refine (h2 fun σ hσ ↦ ?_).elim
    by_cases hy : y ∈ U
    · -- the configuration that is `σ` on `U`
      have h3 : (fun w ↦ if w ∈ U then σ w else 1) ∈ comp (equalEnds src dst) ⊤ ω :=
        mem_comp.2 ⟨Subgroup.mem_top _, fun e he ↦ by
          change (if src e ∈ U then σ (src e) else 1) = if dst e ∈ U then σ (dst e) else 1
          have h4 := unforced_ends (src := src) (dst := dst) (B := B) he
          by_cases h5 : dst e ∈ U
          · rw [ite_eq_left (h4.2 h5), ite_eq_left h5]
            exact (mem_comp.1 hσ).2 e (mem_inter.2 ⟨he, mem_insideLinks.2 ⟨h4.2 h5, h5⟩⟩)
          · rw [ite_eq_right (mt h4.1 h5), ite_eq_right h5]⟩
      have h4 : (if x ∈ U then σ x else 1) * (if y ∈ U then σ y else 1) = 1 := h1 _ h3
      rwa [ite_eq_left hx, ite_eq_left hy] at h4
    · obtain ⟨τ, hτ, hτx⟩ := mem_unforced.1 hx
      have h3 : τ x * τ y = 1 := h1 τ (comp_mono le_top (Subset.refl ω) hτ)
      rw [eq_one_of_notMem hy hτ, mul_one] at h3
      exact (hτx h3).elim
  · exact zero_le_one
  · exact le_rfl

open scoped Classical in
/-- **Two connections by distinct clusters.** `y₁` is joined to `x₁`, `x₂` is not, and `x₂` is joined
to `y₂`: this has at most the product of the two probabilities. -/
theorem prob_two_distinct_le (ha : ∀ e, 0 ≤ a e) (x₁ y₁ x₂ y₂ : V) :
    ∑ ω, (if y₁ ∉ unforced src dst {x₁} ω ∧ x₂ ∈ unforced src dst {x₁} ω then 1 else 0) *
        trivOn (at' x₂ * at' y₂) (comp (equalEnds src dst) ⊤ ω) *
          RandomCluster.weight (equalEnds src dst) a ⊤ ω ≤
      clusterMean src dst a ⊤ (at' x₂ * at' y₂) *
        ∑ ω, (if y₁ ∉ unforced src dst {x₁} ω then 1 else 0) *
          RandomCluster.weight (equalEnds src dst) a ⊤ ω := by
  set M := clusterMean src dst a ⊤ (at' x₂ * at' y₂) with hM
  have hM0 : 0 ≤ M := div_nonneg (sum_nonneg fun ω _ ↦ mul_nonneg (trivOn_nonneg _ _)
    (RandomCluster.weight_nonneg ha _ _)) (sum_nonneg fun ω _ ↦
      RandomCluster.weight_nonneg ha _ _)
  set f : Finset V → ℝ := fun S ↦ if y₁ ∉ S ∧ x₂ ∈ S then 1 else 0 with hf
  have hf0 : ∀ S, 0 ≤ f S := fun S ↦ by
    rw [hf]
    dsimp only
    split_ifs <;> norm_num
  have h1 := sum_unforced_le (src := src) (dst := dst) ha {x₁} hf0
    (g := fun _ ω ↦ trivOn (at' x₂ * at' y₂) (comp (equalEnds src dst) ⊤ ω)) (M := M)
    fun S _ _ ↦ by
      have h2 := RandomCluster.sum_weight_pos (K := equalEnds src dst) 
        (inner_nonneg (src := src) (dst := dst) ha S) ⊤
      exact (div_le_iff₀ h2).1 (clusterMean_inner_le ha S x₂ y₂)
  have hw : ∀ ω, 0 ≤ RandomCluster.weight (equalEnds src dst) a (plus {x₁}) ω := fun ω ↦
    RandomCluster.weight_nonneg ha _ _
  simp only [weight_top x₁]
  calc _ ≤ 2 * ∑ ω, f (unforced src dst {x₁} ω) * trivOn (at' x₂ * at' y₂)
        (comp (equalEnds src dst) ⊤ (ω ∩ insideLinks src dst (unforced src dst {x₁} ω))) *
          RandomCluster.weight (equalEnds src dst) a (plus {x₁}) ω := by
        rw [mul_sum]
        refine sum_le_sum fun ω _ ↦ ?_
        rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (hw ω)) zero_le_two
        rw [hf]
        dsimp only
        split_ifs with h
        · rw [one_mul, one_mul]
          exact trivOn_inside_le h.2 y₂
        · rw [zero_mul, zero_mul]
    _ ≤ 2 * (M * ∑ ω, f (unforced src dst {x₁} ω) *
          RandomCluster.weight (equalEnds src dst) a (plus {x₁}) ω) :=
        mul_le_mul_of_nonneg_left h1 zero_le_two
    _ ≤ _ := by
        rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ hM0
        rw [mul_sum]
        refine sum_le_sum fun ω _ ↦ ?_
        rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg zero_le_two (hw ω))
        rw [hf]
        dsimp only
        by_cases h : y₁ ∉ unforced src dst {x₁} ω ∧ x₂ ∈ unforced src dst {x₁} ω
        · rw [ite_eq_left h, ite_eq_left h.1]
        · rw [ite_eq_right h]
          split_ifs <;> norm_num

end LGT.Ising

end
