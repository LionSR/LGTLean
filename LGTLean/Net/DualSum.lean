/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClusterWeights
import LGTLean.Net.DualClusters

/-!
# Sums over plaquettes as sums over closed plaquettes

Let `S p`, `p ∈ P`, be sets (the boundaries of plaquettes), and let `D` be a set of plaquettes that
are bonds of a graph on `W`, exact in the sense of `LGTLean/Net/DualClusters.lean`: a set of
plaquettes in `D` has no boundary exactly when it is a cut of the graph.

* `LGT.SpinClusters.exists_half_pow_rank_eq` — for `A ⊆ D` the factor `2^{-rk A}` is, up to a
  constant, `2^{|D \ A|} 2^{-rk' (D \ A)}`, `rk'` the rank of the bonds.
* `LGT.SpinClusters.mean_eq_dual` — **if only the elements of `D` can be open, the mean of a
  function of the open plaquettes is the mean over the closed plaquettes `ω ⊆ D` with the weight
  `LGT.SpinClusters.clusterWeight` of the random clusters of the graph**, `a = 2 (1 - p)/p`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Ising LGT.Clusters

noncomputable section

namespace LGT.SpinClusters

variable {V P W : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype W]
  [DecidableEq W]

/-- The two ends of a bond. -/
def bondEnds (src dst : P → W) (p : P) : Finset W := {src p, dst p}

omit [Fintype V] [Fintype P] [DecidableEq P] in
/-- The rank of a family that is reached through a map. -/
theorem rank_map {Q : Type*} [Fintype Q] [DecidableEq Q] (S : P → Finset V) (j : Q ↪ P)
    (O : Finset Q) : rank (fun q ↦ S (j q)) O = rank S (O.map j) := by
  have h1 : (fun q ↦ indicatorTwo (S (j q))) '' (O : Set Q) =
      (fun p ↦ indicatorTwo (S p)) '' (O.map j : Set P) := by
    rw [coe_map, Set.image_image]
  rw [rank, rank, openSpan, openSpan, h1]

theorem equalEnds_eq_evenOn {src dst : P → W} (hne : ∀ p, src p ≠ dst p) (p : P) :
    equalEnds src dst p = evenOn (bondEnds src dst p) := by
  ext σ
  rw [mem_equalEnds]
  change _ ↔ spin {src p, dst p} σ = 1
  rw [spin, prod_pair (hne p)]
  rcases Int.units_eq_one_or (σ (src p)) with h1 | h1 <;>
    rcases Int.units_eq_one_or (σ (dst p)) with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- **Duality of the ranks**, for all plaquettes. -/
theorem exists_half_pow_rank_eq_univ {S : P → Finset V} {src dst : P → W}
    (h : IsExact S src dst) (hne : ∀ p, src p ≠ dst p) : ∃ c : ℝ, 0 < c ∧ ∀ O : Finset P,
      (1 / 2 : ℝ) ^ rank S O =
        c * (2 ^ Oᶜ.card * (1 / 2) ^ rank (bondEnds src dst) Oᶜ) := by
  have hp : ∀ _q : P, (0 : ℝ) < 1 / 2 := fun _ ↦ by norm_num
  have hb : ∀ O : Finset P, bernoulli (fun _ : P ↦ (1 / 2 : ℝ)) O = (1 / 2) ^ Fintype.card P :=
    fun O ↦ by
      rw [bernoulli, prod_congr rfl (g := fun _ ↦ (1 / 2 : ℝ)) fun q _ ↦ by
        split_ifs <;> norm_num, prod_const, card_univ]
  have hB : (0 : ℝ) < (1 / 2) ^ Fintype.card P := by positivity
  refine ⟨((1 / 2) ^ Fintype.card P)⁻¹ * (dualFactor src dst (fun _ ↦ 1 / 2) *
    Fintype.card (W → ℤˣ)), mul_pos (inv_pos.2 hB) (mul_pos (dualFactor_pos hp)
      (Nat.cast_pos.2 Fintype.card_pos)), fun O ↦ ?_⟩
  have h1 := weight_eq_dual h hp O
  rw [weight, hb] at h1
  have h2 : RandomCluster.weight (equalEnds src dst)
      (fun _ : P ↦ 2 * (1 - (1 / 2 : ℝ)) / (1 / 2)) ⊤ Oᶜ =
      2 ^ Oᶜ.card * (Fintype.card (W → ℤˣ) * (1 / 2) ^ rank (bondEnds src dst) Oᶜ) := by
    rw [RandomCluster.weight, prod_const, funext (equalEnds_eq_evenOn hne), card_comp_evenOn]
    norm_num
  rw [h2] at h1
  rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ hB.ne', h1]
  ring

/-- **Duality of the ranks**, for the plaquettes of a set `D`. -/
theorem exists_half_pow_rank_eq {S : P → Finset V} {src dst : P → W} (D : Finset P)
    (h : IsExact (fun q : D ↦ S q) (fun q ↦ src q) fun q ↦ dst q)
    (hne : ∀ p ∈ D, src p ≠ dst p) : ∃ c : ℝ, 0 < c ∧ ∀ A ⊆ D,
      (1 / 2 : ℝ) ^ rank S A =
        c * (2 ^ (D \ A).card * (1 / 2) ^ rank (bondEnds src dst) (D \ A)) := by
  obtain ⟨c, hc, h1⟩ := exists_half_pow_rank_eq_univ h fun q ↦ hne q q.property
  refine ⟨c, hc, fun A hA ↦ ?_⟩
  set j : D ↪ P := Function.Embedding.subtype _ with hj
  have h2 : (A.subtype (· ∈ D)).map j = A := by
    rw [hj, subtype_map, filter_true_of_mem fun x hx ↦ hA hx]
  have h3 : ((A.subtype (· ∈ D))ᶜ).map j = D \ A := by
    ext x
    simp only [hj, mem_map, mem_compl, mem_subtype, Function.Embedding.subtype_apply,
      Finset.mem_sdiff, Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right]
    exact and_comm
  have h4 := h1 (A.subtype (· ∈ D))
  have h5 := rank_map S j (A.subtype (· ∈ D))
  have h6 := rank_map (bondEnds src dst) j (A.subtype (· ∈ D))ᶜ
  rw [h2] at h5
  rw [h3] at h6
  rw [← card_map j, h3] at h4
  change (1 / 2 : ℝ) ^ rank (fun q : D ↦ S (j q)) _ = _ * (_ * _ ^ rank (fun q : D ↦
    bondEnds src dst (j q)) _) at h4
  rwa [h5, h6] at h4

/-! ### Sums -/

/-- The weight if only the elements of `D` can be open. -/
theorem weight_of_zero {S : P → Finset V} {q : P → ℝ} {D : Finset P} (hq : ∀ p ∉ D, q p = 0)
    (O : Finset P) : weight S q O = if O ⊆ D then
      (∏ p ∈ O, q p) * (∏ p ∈ D \ O, (1 - q p)) * (1 / 2) ^ rank S O else 0 := by
  split_ifs with h
  · rw [weight, bernoulli_eq]
    congr 2
    have h1 : univ \ O = (D \ O) ∪ Dᶜ := by
      ext e
      simp only [mem_compl, mem_union, Finset.mem_sdiff, mem_univ, true_and]
      have := @h e
      tauto
    rw [h1, prod_union (disjoint_left.2 fun e h2 h3 ↦
      mem_compl.1 h3 (Finset.mem_sdiff.1 h2).1), prod_eq_one (s := Dᶜ) fun e he ↦ by
        rw [hq e (mem_compl.1 he), sub_zero], mul_one]
  · obtain ⟨e, he, heD⟩ := not_subset.1 h
    rw [weight, bernoulli, prod_eq_zero (mem_univ e), zero_mul]
    rw [ite_eq_left he, hq e heD]

/-- **The open plaquettes and the closed ones.** See the module docstring. -/
theorem mean_eq_dual {S : P → Finset V} {src dst : P → W} (D : Finset P)
    (h : IsExact (fun q : D ↦ S q) (fun q ↦ src q) fun q ↦ dst q)
    (hne : ∀ p ∈ D, src p ≠ dst p) {q : P → ℝ} (hq : ∀ p ∉ D, q p = 0) (hq0 : ∀ p ∈ D, 0 < q p)
    (hq1 : ∀ p, q p ≤ 1) (F : Finset P → ℝ) :
    mean S q F * ∑ ω ∈ D.powerset, clusterWeight (bondEnds src dst)
        (fun p ↦ 2 * (1 - q p) / q p) ω =
      ∑ ω ∈ D.powerset, F (D \ ω) * clusterWeight (bondEnds src dst)
        (fun p ↦ 2 * (1 - q p) / q p) ω := by
  obtain ⟨c, hc, h1⟩ := exists_half_pow_rank_eq D h hne
  set a : P → ℝ := fun p ↦ 2 * (1 - q p) / q p with ha
  have hq0' : ∀ p, 0 ≤ q p := fun p ↦ by
    by_cases hp : p ∈ D
    exacts [(hq0 p hp).le, (hq p hp).ge]
  have hprod : 0 < ∏ p ∈ D, q p := prod_pos hq0
  have h2 : ∀ ω ⊆ D, weight S q (D \ ω) =
      (c * ∏ p ∈ D, q p) * clusterWeight (bondEnds src dst) a ω := fun ω hω ↦ by
    rw [weight_of_zero hq, ite_eq_left sdiff_subset, h1 _ sdiff_subset,
      Finset.sdiff_sdiff_eq_self hω,
      clusterWeight, oddsWeight, ← prod_sdiff hω]
    have h3 : ∏ p ∈ ω, a p = 2 ^ ω.card * (∏ p ∈ ω, (1 - q p)) / ∏ p ∈ ω, q p := by
      rw [ha, prod_div_distrib, prod_mul_distrib, prod_const]
    have h4 : ∏ p ∈ ω, q p ≠ 0 := (prod_pos fun p hp ↦ hq0 p (hω hp)).ne'
    rw [h3]
    field_simp
  have h3 : ∀ F : Finset P → ℝ, ∑ O, F O * weight S q O = (c * ∏ p ∈ D, q p) *
      ∑ ω ∈ D.powerset, F (D \ ω) * clusterWeight (bondEnds src dst) a ω := fun F ↦ by
    rw [← sum_subset (subset_univ D.powerset) fun O _ hO ↦ by
      rw [weight_of_zero hq, ite_eq_right fun h ↦ hO (mem_powerset.2 h), mul_zero], mul_sum]
    refine sum_bij' (fun O _ ↦ D \ O) (fun ω _ ↦ D \ ω) (fun O _ ↦ mem_powerset.2 sdiff_subset)
      (fun ω _ ↦ mem_powerset.2 sdiff_subset)
      (fun O hO ↦ Finset.sdiff_sdiff_eq_self (mem_powerset.1 hO))
      (fun ω hω ↦ Finset.sdiff_sdiff_eq_self (mem_powerset.1 hω)) fun O hO ↦ ?_
    have h4 := h2 (D \ O) sdiff_subset
    rw [Finset.sdiff_sdiff_eq_self (mem_powerset.1 hO)] at h4 ⊢
    rw [h4]
    ring
  have h4 := h3 fun _ ↦ 1
  simp only [one_mul] at h4
  have h5 := mean_mul (S := S) hq0' hq1 F
  rw [h3, h4, mul_left_comm] at h5
  exact mul_left_cancel₀ (mul_pos hc hprod).ne' h5

end LGT.SpinClusters

end
