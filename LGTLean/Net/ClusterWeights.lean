/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PathBound
import LGTLean.Net.ShellComparison

/-!
# Connections in random clusters of a graph, for blocks of vertices

`LGT.SpinClusters.clusterWeight S a O = (∏_{e ∈ O} a e) 2^{-rk O}` is the weight of the random
clusters of `LGTLean/Net/SpinClusters.lean`, normalized by the one of the empty set, with the
probabilities `p = a/(1 + a)`.

* `LGT.SpinClusters.isMultiplicative_clusterWeight` — it is a product for sets of elements without a
  common vertex, so `LGTLean/Net/DisjointClusters.lean` and `LGTLean/Net/ClusterChains.lean` apply.
* `LGT.SpinClusters.sum_powerset_le` — an increasing event has the largest probability if all
  elements are allowed.
* `LGT.SpinClusters.mean_mul_le` — positive association; `LGT.SpinClusters.prod_le_mean` — the
  elements of a set `F` are all open with a probability of at least `∏_{e ∈ F} p e/(2 - p e)`.
* `LGT.SpinClusters.sum_blocks_le` — **two blocks of vertices: let the elements of `F` join all
  vertices of the block `b`, those of `F'` all vertices of `b'`, and `u ∈ b`, `v ∈ b'`. For every
  set of allowed elements the blocks are connected with a probability of at most**

  `⟨σ_u σ_v⟩ / (∏_{e ∈ F} t e ∏_{e ∈ F'} t e)`,

  the mean in the Ising model with the couplings `t = a/(2 + a)`. A block that is long in one
  direction with couplings close to one costs only a bounded factor.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Ising LGT.Clusters

noncomputable section

namespace LGT.SpinClusters

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {S : E → Finset V} {p a : E → ℝ}

/-! ### The weight -/

variable (S) in
/-- The weight of random clusters, normalized by the one of the empty set. -/
def clusterWeight (a : E → ℝ) (O : Finset E) : ℝ := oddsWeight a O * (1 / 2) ^ rank S O

omit [Fintype E] in
theorem clusterWeight_nonneg (ha : ∀ e, 0 ≤ a e) (O : Finset E) : 0 ≤ clusterWeight S a O :=
  mul_nonneg (oddsWeight_nonneg ha O) (by positivity)

/-- The rank is additive for sets of elements without a common vertex. -/
theorem rank_union_of_disjoint {O₁ O₂ : Finset E}
    (h : ∀ e₁ ∈ O₁, ∀ e₂ ∈ O₂, Disjoint (S e₁) (S e₂)) :
    rank S (O₁ ∪ O₂) = rank S O₁ + rank S O₂ := by
  -- the vectors that vanish on the vertices of `O₂`, and those that vanish on the others
  have h1 : ∀ x ∈ openSpan S O₁, ∀ e ∈ O₂, ∀ v ∈ S e, x v = 0 := fun x hx e he v hv ↦ by
    refine Submodule.span_induction (p := fun x _ ↦ x v = 0) ?_ rfl
      (fun x y _ _ hx hy ↦ by rw [Pi.add_apply, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [Pi.smul_apply, hx, smul_zero]) hx
    rintro _ ⟨e₁, he₁, rfl⟩
    have h2 : v ∉ S e₁ := fun h3 ↦ disjoint_left.1 (h e₁ he₁ e he) h3 hv
    simp [indicatorTwo, h2]
  have h2 : ∀ x ∈ openSpan S O₂, ∀ v, (∀ e ∈ O₂, v ∉ S e) → x v = 0 := fun x hx v hv ↦ by
    refine Submodule.span_induction (p := fun x _ ↦ x v = 0) ?_ rfl
      (fun x y _ _ hx hy ↦ by rw [Pi.add_apply, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [Pi.smul_apply, hx, smul_zero]) hx
    rintro _ ⟨e₂, he₂, rfl⟩
    simp [indicatorTwo, hv e₂ he₂]
  have h3 : openSpan S O₁ ⊓ openSpan S O₂ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    funext v
    by_cases h4 : ∃ e ∈ O₂, v ∈ S e
    · obtain ⟨e, he, hv⟩ := h4
      exact h1 x hx.1 e he v hv
    · push Not at h4
      exact h2 x hx.2 v h4
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq (openSpan S O₁) (openSpan S O₂)
  rw [h3, finrank_bot, add_zero] at h4
  rw [rank, rank, rank, openSpan_union, h4]

/-- **The weight of random clusters is multiplicative.** -/
theorem isMultiplicative_clusterWeight (hS : ∀ e, (S e).Nonempty) (a : E → ℝ) :
    IsMultiplicative S (clusterWeight S a) := fun O₁ O₂ h ↦ by
  rw [clusterWeight, clusterWeight, clusterWeight, isMultiplicative_oddsWeight hS a O₁ O₂ h,
    rank_union_of_disjoint h, pow_add]
  ring

/-! ### Allowed elements -/

/-- The probabilities `a/(1 + a)` for the elements of `D`, and `0` for the others. -/
def probOn (a : E → ℝ) (D : Finset E) (e : E) : ℝ := if e ∈ D then a e / (1 + a e) else 0

omit [Fintype E] in
theorem probOn_nonneg (ha : ∀ e, 0 ≤ a e) (D : Finset E) (e : E) : 0 ≤ probOn a D e := by
  unfold probOn
  have := ha e
  split_ifs
  exacts [by positivity, le_rfl]

omit [Fintype E] in
theorem probOn_lt_one (ha : ∀ e, 0 ≤ a e) (D : Finset E) (e : E) : probOn a D e < 1 := by
  unfold probOn
  have := ha e
  split_ifs
  · rw [div_lt_one (by linarith)]
    linarith
  · exact one_pos

omit [Fintype E] in
theorem probOn_mono (ha : ∀ e, 0 ≤ a e) {D D' : Finset E} (h : D ⊆ D') (e : E) :
    probOn a D e ≤ probOn a D' e := by
  by_cases he : e ∈ D
  · rw [probOn, probOn, ite_eq_left he, ite_eq_left (h he)]
  · rw [probOn, ite_eq_right he]
    exact probOn_nonneg ha D' e

/-- The weight with the elements of `D` allowed. -/
theorem weight_probOn (ha : ∀ e, 0 ≤ a e) (D O : Finset E) : weight S (probOn a D) O =
    if O ⊆ D then (∏ e ∈ D, (1 - a e / (1 + a e))) * clusterWeight S a O else 0 := by
  split_ifs with h
  · rw [weight, clusterWeight, ← mul_assoc]
    congr 1
    rw [bernoulli_eq, ← compl_eq_univ_sdiff, oddsWeight, ← prod_sdiff h, mul_assoc,
      ← prod_mul_distrib, mul_comm]
    congr 1
    · have h1 : Oᶜ = (D \ O) ∪ Dᶜ := by
        ext e
        simp only [mem_compl, mem_union, Finset.mem_sdiff]
        have := @h e
        tauto
      rw [h1, prod_union (disjoint_left.2 fun e h2 h3 ↦
        mem_compl.1 h3 (Finset.mem_sdiff.1 h2).1), prod_eq_one (s := Dᶜ) fun e he ↦ by
          rw [probOn, ite_eq_right (mem_compl.1 he), sub_zero], mul_one]
      exact prod_congr rfl fun e he ↦ by rw [probOn, ite_eq_left (Finset.mem_sdiff.1 he).1]
    · refine prod_congr rfl fun e he ↦ ?_
      rw [probOn, ite_eq_left (h he)]
      have : 1 + a e ≠ 0 := by linarith [ha e]
      field_simp
      ring
  · obtain ⟨e, he, heD⟩ := not_subset.1 h
    rw [weight, bernoulli, prod_eq_zero (mem_univ e), zero_mul]
    rw [ite_eq_left he, probOn, ite_eq_right heD]

/-- Sums over the subsets of `D` as means. -/
theorem mean_probOn_mul (ha : ∀ e, 0 ≤ a e) (D : Finset E) (f : Finset E → ℝ) :
    mean S (probOn a D) f * ∑ O ∈ D.powerset, clusterWeight S a O =
      ∑ O ∈ D.powerset, f O * clusterWeight S a O := by
  set c : ℝ := ∏ e ∈ D, (1 - a e / (1 + a e)) with hc
  have hc0 : 0 < c := prod_pos fun e _ ↦ by
    rw [sub_pos, div_lt_one (by linarith [ha e])]
    linarith
  have h1 : ∀ f : Finset E → ℝ, ∑ O, f O * weight S (probOn a D) O =
      c * ∑ O ∈ D.powerset, f O * clusterWeight S a O := fun f ↦ by
    rw [mul_sum, ← sum_subset (subset_univ D.powerset) fun O _ hO ↦ by
      rw [weight_probOn ha, ite_eq_right fun h ↦ hO (mem_powerset.2 h), mul_zero]]
    refine sum_congr rfl fun O hO ↦ ?_
    rw [weight_probOn ha, ite_eq_left (mem_powerset.1 hO)]
    ring
  have h2 := h1 fun _ ↦ 1
  simp only [one_mul] at h2
  have h3 : 0 < ∑ O, weight S (probOn a D) O :=
    sum_weight_pos_of_mem (probOn_nonneg ha D) fun e ↦ (probOn_lt_one ha D e).le
  have h4 := mean_mul (S := S) (probOn_nonneg ha D) (fun e ↦ (probOn_lt_one ha D e).le) f
  rw [h1, h2, mul_left_comm] at h4
  exact mul_left_cancel₀ hc0.ne' h4

open scoped Classical in
/-- **An increasing event has the largest probability if more elements are allowed.** -/
theorem sum_powerset_le (ha : ∀ e, 0 ≤ a e) {A : Finset E → Prop}
    (hA : ∀ O O', O ⊆ O' → A O → A O') {D D' : Finset E} (h : D ⊆ D') :
    ∑ O ∈ D.powerset with A O, clusterWeight S a O ≤
      mean S (probOn a D') (fun O ↦ if A O then 1 else 0) *
        ∑ O ∈ D.powerset, clusterWeight S a O := by
  have h1 := mean_probOn_mul (S := S) ha D fun O ↦ if A O then 1 else 0
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter] at h1
  rw [← h1]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun O _ ↦ clusterWeight_nonneg ha O)
  refine mean_le_mean (probOn_nonneg ha D) (fun e ↦ (probOn_lt_one ha D' e).le)
    (probOn_mono ha h) fun O O' hO ↦ ?_
  by_cases h2 : A O
  · simp only [h2, hA O O' hO h2, ite_true, le_refl]
  · simp only [h2, ite_false]
    split_ifs
    exacts [zero_le_one, le_rfl]

/-! ### Positive association and a lower bound -/

/-- **Positive association.** -/
theorem mean_mul_le (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) {F G : Finset E → ℝ}
    (hF0 : ∀ O, 0 ≤ F O) (hF : Monotone F) (hG0 : ∀ O, 0 ≤ G O) (hG : Monotone G) :
    mean S p F * mean S p G ≤ mean S p fun O ↦ F O * G O := by
  have h1 := holley (S := S) (A := fun _ ↦ 1) (B := G) hp hp1 (fun _ ↦ le_rfl) hF0 hF
    (fun _ ↦ zero_le_one) hG0 fun a b ↦ by
      rw [one_mul, one_mul]
      exact hG subset_union_right
  simp only [one_mul] at h1
  have hZ := sum_weight_pos_of_mem (S := S) hp hp1
  rw [mean, mean, mean, div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  simp only [mul_assoc]
  calc _ = ((∑ O, F O * weight S p O) * ∑ O, G O * weight S p O) * ∑ O, weight S p O := by ring
    _ ≤ ((∑ O, weight S p O) * ∑ O, F O * (G O * weight S p O)) * ∑ O, weight S p O :=
        mul_le_mul_of_nonneg_right h1 hZ.le
    _ = _ := by ring

/-- Random clusters dominate independent elements with the probabilities `p/(2 - p)`. -/
theorem sum_bernoulli_le_mean (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) {F : Finset E → ℝ}
    (hF0 : ∀ O, 0 ≤ F O) (hF : Monotone F) :
    ∑ O, bernoulli (fun e ↦ p e / (2 - p e)) O * F O ≤ mean S p F := by
  set t : E → ℝ := fun e ↦ p e / (2 - p e) with ht
  have h2p : ∀ e, 0 < 2 - p e := fun e ↦ by linarith [hp1 e]
  have ht0 : ∀ e, 0 ≤ t e := fun e ↦ div_nonneg (hp e) (h2p e).le
  have ht1 : ∀ e, t e ≤ 1 := fun e ↦ (div_le_one (h2p e)).2 (by linarith [hp1 e])
  have hw := weight_nonneg (S := S) hp hp1
  have hb := bernoulli_nonneg ht0 ht1
  have hbp := bernoulli_nonneg hp hp1
  have h1 := sum_mul_sum_le hF0 hF hb hw fun a b ↦ by
    have h2 : bernoulli t a * bernoulli p b =
        bernoulli t (a ∩ b) * bernoulli p (a ∪ b) * (1 / 2) ^ (a \ b).card := by
      have h3 : (1 / 2 : ℝ) ^ (a \ b).card = ∏ e, if e ∈ a \ b then 1 / 2 else 1 := by
        rw [prod_ite_mem, univ_inter, prod_const]
      rw [h3]
      simp only [bernoulli, ← prod_mul_distrib]
      refine prod_congr rfl fun e _ ↦ ?_
      have h4 := (h2p e).ne'
      by_cases h5 : e ∈ a <;> by_cases h6 : e ∈ b <;> simp [h5, h6, ht]
      field_simp
      ring
    have h3 : rank S (a ∪ b) ≤ (a \ b).card + rank S b := by
      have h4 : a ∪ b = (a \ b) ∪ b := (sdiff_union_self_eq_union).symm
      have h5 := rank_union_add_rank_inter_le (S := S) (a \ b) b
      have h6 : rank S (a \ b) ≤ (a \ b).card :=
        (finrank_span_le_card _).trans ((Set.toFinset_card _).le.trans (by
          rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
          exact (Set.ncard_image_le (Finset.finite_toSet _)).trans (Set.ncard_coe_finset _).le))
      rw [h4]
      omega
    have h4 : (1 / 2 : ℝ) ^ (a \ b).card * (1 / 2) ^ rank S b ≤ (1 / 2) ^ rank S (a ∪ b) := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h3
    calc bernoulli t a * weight S p b = (bernoulli t (a ∩ b) * bernoulli p (a ∪ b)) *
          ((1 / 2) ^ (a \ b).card * (1 / 2) ^ rank S b) := by
          rw [weight, ← mul_assoc, h2]
          ring
      _ ≤ (bernoulli t (a ∩ b) * bernoulli p (a ∪ b)) * (1 / 2) ^ rank S (a ∪ b) :=
          mul_le_mul_of_nonneg_left h4 (mul_nonneg (hb _) (hbp _))
      _ = _ := by rw [weight]; ring
  rw [sum_bernoulli, one_mul] at h1
  rw [mean, le_div_iff₀ (sum_weight_pos_of_mem hp hp1)]
  simpa only [mul_comm (bernoulli t _)] using h1

/-- **A set of elements is open with at least the product of the smallest probabilities.** -/
theorem prod_le_mean (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (F : Finset E) :
    ∏ e ∈ F, p e / (2 - p e) ≤ mean S p fun O ↦ if F ⊆ O then 1 else 0 := by
  set t : E → ℝ := fun e ↦ p e / (2 - p e) with ht
  refine le_trans (le_of_eq ?_) (sum_bernoulli_le_mean hp hp1 (fun O ↦ by split_ifs <;> norm_num)
    fun O O' h ↦ ?_)
  · have h1 : ∏ e, ((if e ∈ F then t e else t e) + if e ∈ F then 0 else 1 - t e) =
        ∏ e ∈ F, t e := by
      rw [← prod_subset (subset_univ F) fun e _ he ↦ by simp [he]]
      exact prod_congr rfl fun e he ↦ by simp [he]
    rw [← h1, prod_add, powerset_univ]
    refine sum_congr rfl fun O _ ↦ ?_
    rw [bernoulli_eq]
    by_cases h2 : F ⊆ O
    · rw [ite_eq_left h2, mul_one]
      congr 1
      · exact prod_congr rfl fun e _ ↦ by simp [ht]
      · refine prod_congr rfl fun e he ↦ ?_
        rw [ite_eq_right fun h3 ↦ (Finset.mem_sdiff.1 he).2 (h2 h3)]
    · obtain ⟨e, he, heO⟩ := not_subset.1 h2
      have h3 : ∏ e ∈ univ \ O, (if e ∈ F then 0 else 1 - t e) = 0 :=
        prod_eq_zero (Finset.mem_sdiff.2 ⟨mem_univ e, heO⟩) (ite_eq_left he)
      rw [ite_eq_right h2, mul_zero, h3, mul_zero]
  · by_cases h2 : F ⊆ O
    · rw [ite_eq_left h2, ite_eq_left (h2.trans h)]
    · rw [ite_eq_right h2]
      split_ifs <;> norm_num

/-! ### Blocks -/

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Connected vertices differ by a sum of elements with two vertices. -/
theorem indicatorTwo_add_mem_of_reach (hS : ∀ e, ∃ x y, x ≠ y ∧ S e = {x, y}) {O : Finset E}
    {u v : V} (h : Reach S O {u} v) :
    indicatorTwo {u} + indicatorTwo {v} ∈ openSpan S O := by
  have hself : ∀ f : V → ZMod 2, f + f = 0 := fun f ↦ funext fun _ ↦ CharTwo.add_self_eq_zero _
  induction h with
  | start hv => rw [mem_singleton.1 hv, hself]; exact Submodule.zero_mem _
  | @step x z e _ he hx hz ih =>
    by_cases hxz : x = z
    · rw [← hxz]; exact ih
    have h1 : S e = {x, z} := by
      obtain ⟨x', y', hne, h2⟩ := hS e
      rw [h2] at hx hz ⊢
      simp only [mem_insert, mem_singleton] at hx hz
      rcases hx with rfl | rfl <;> rcases hz with rfl | rfl
      exacts [absurd rfl hxz, rfl, pair_comm _ _, absurd rfl hxz]
    have h2 : indicatorTwo {x} + indicatorTwo {z} = indicatorTwo (S e) := by
      rw [h1]
      funext w
      by_cases h3 : w = x
      · subst h3; simp [indicatorTwo, hxz]
      · by_cases h4 : w = z
        · subst h4; simp [indicatorTwo, h3]
        · simp [indicatorTwo, h3, h4]
    have h3 := Submodule.add_mem _ ih (h2 ▸ Submodule.subset_span ⟨e, he, rfl⟩ :
      indicatorTwo {x} + indicatorTwo {z} ∈ openSpan S O)
    rwa [add_assoc, ← add_assoc (indicatorTwo {x}), hself, zero_add] at h3

/-- An increasing event that connects `u` and `v` if the elements of `F` and `F'` are open. -/
private theorem sum_event_le (hS : ∀ e, ∃ x y, x ≠ y ∧ S e = {x, y}) (ha : ∀ e, 0 ≤ a e)
    {u v : V} (huv : u ≠ v) {F F' : Finset E} {A : Finset E → Prop} [DecidablePred A]
    (hAm : ∀ O O', O ⊆ O' → A O → A O') (hA : ∀ O, F ⊆ O → F' ⊆ O → A O → Reach S O {u} v)
    (D : Finset E) :
    (∏ e ∈ F, a e / (2 + a e)) * (∏ e ∈ F', a e / (2 + a e)) *
        ∑ O ∈ D.powerset with A O, clusterWeight S a O ≤
      coupledMean S (fun e ↦ a e / (2 + a e)) (spin {u, v}) *
        ∑ O ∈ D.powerset, clusterWeight S a O := by
  set p : E → ℝ := fun e ↦ a e / (1 + a e) with hp
  have hpu : probOn a univ = p := funext fun e ↦ by simp [probOn, hp]
  have hp0 : ∀ e, 0 ≤ p e := hpu ▸ probOn_nonneg ha univ
  have hp1 : ∀ e, p e ≤ 1 := fun e ↦ hpu ▸ (probOn_lt_one ha univ e).le
  have ht : ∀ e, p e / (2 - p e) = a e / (2 + a e) := fun e ↦ by
    have h1 := ha e
    have h2 : 1 + a e ≠ 0 := by linarith
    have h3 : 2 + a e ≠ 0 := by linarith
    have h4 : 2 - p e = (2 + a e) / (1 + a e) := by
      simp only [hp]
      field_simp
      ring
    rw [h4]
    simp only [hp]
    field_simp
  have h0 : ∀ (B : Finset E → Prop) [DecidablePred B], ∀ O, (0 : ℝ) ≤ if B O then 1 else 0 :=
    fun B _ O ↦ by split_ifs <;> norm_num
  have hm : ∀ (B : Finset E → Prop) [DecidablePred B], (∀ O O', O ⊆ O' → B O → B O') →
      Monotone fun O ↦ if B O then (1 : ℝ) else 0 := fun B _ hB O O' h ↦ by
    beta_reduce
    by_cases h2 : B O
    · simp only [h2, hB O O' h h2, ite_true, le_refl]
    · simp only [h2, ite_false]
      exact h0 B O'
  have hFm : ∀ F : Finset E, ∀ O O', O ⊆ O' → F ⊆ O → F ⊆ O' := fun F O O' h h1 ↦ h1.trans h
  set m := mean S p fun O ↦ if A O then 1 else 0 with hmdef
  have hm0 : 0 ≤ m := (mean_const (S := S) hp0 hp1 0).symm.le.trans (mean_mono hp0 hp1 (h0 A))
  -- positive association
  have h1 : (∏ e ∈ F, a e / (2 + a e)) * (∏ e ∈ F', a e / (2 + a e)) * m ≤
      coupledMean S (fun e ↦ a e / (2 + a e)) (spin {u, v}) := by
    have h2 := prod_le_mean (S := S) hp0 hp1 F
    have h3 := prod_le_mean (S := S) hp0 hp1 F'
    simp only [ht] at h2 h3
    have hP : ∀ F : Finset E, 0 ≤ ∏ e ∈ F, a e / (2 + a e) := fun F ↦ prod_nonneg fun e _ ↦
      div_nonneg (ha e) (by linarith [ha e])
    have h4 := mean_mul_le (S := S) hp0 hp1 (h0 (F ⊆ ·)) (hm (F ⊆ ·) (hFm F))
      (h0 (F' ⊆ ·)) (hm (F' ⊆ ·) (hFm F'))
    have h5 := mean_mul_le (S := S) hp0 hp1 (F := fun O ↦ (if F ⊆ O then 1 else 0) *
      if F' ⊆ O then 1 else 0) (fun O ↦ mul_nonneg (h0 (F ⊆ ·) O) (h0 (F' ⊆ ·) O))
      (fun O O' h ↦ mul_le_mul (hm (F ⊆ ·) (hFm F) h) (hm (F' ⊆ ·) (hFm F') h)
        (h0 (F' ⊆ ·) O) (h0 (F ⊆ ·) O')) (h0 A) (hm A hAm)
    have h6 := (mul_le_mul_of_nonneg_right ((mul_le_mul h2 h3 (hP F')
      ((hP F).trans h2)).trans h4) hm0).trans h5
    refine h6.trans ?_
    have h7 := coupledMean_eq (S := S) (t := fun e ↦ a e / (2 + a e))
      (fun e ↦ div_nonneg (ha e) (by linarith [ha e])) {u, v}
    have h8 : (fun e ↦ 2 * (a e / (2 + a e)) / (1 + a e / (2 + a e))) = p := funext fun e ↦ by
      have h1 := ha e
      have h2 : 1 + a e ≠ 0 := by linarith
      have h3 : 2 + a e ≠ 0 := by linarith
      have h4 : 1 + a e / (2 + a e) = 2 * (1 + a e) / (2 + a e) := by field_simp; ring
      rw [h4]
      simp only [hp]
      field_simp
    rw [h7, h8]
    refine mean_mono hp0 hp1 fun O ↦ ?_
    by_cases h9 : F ⊆ O ∧ F' ⊆ O ∧ A O
    · have h13 : Reach S O {u} v := hA O h9.1 h9.2.1 h9.2.2
      have h14 : indicatorTwo {u, v} = indicatorTwo {u} + indicatorTwo {v} := by
        funext w
        by_cases h3 : w = u
        · subst h3; simp [indicatorTwo, huv]
        · by_cases h4 : w = v
          · subst h4; simp [indicatorTwo, h3]
          · simp [indicatorTwo, h3, h4]
      have h15 : indicatorTwo {u, v} ∈ openSpan S O :=
        h14 ▸ indicatorTwo_add_mem_of_reach hS h13
      rw [ite_eq_left h15]
      split_ifs <;> norm_num
    · have h10 : ((if F ⊆ O then 1 else 0) * if F' ⊆ O then 1 else 0) *
          (if A O then 1 else 0) = (0 : ℝ) := by
        by_cases h1 : F ⊆ O <;> by_cases h2 : F' ⊆ O <;> by_cases h3 : A O <;>
          simp [h1, h2, h3] at h9 ⊢
      rw [h10]
      split_ifs <;> norm_num
  have h2 : ∑ O ∈ D.powerset with A O, clusterWeight S a O ≤
      m * ∑ O ∈ D.powerset, clusterWeight S a O := by
    have h3 := sum_powerset_le (S := S) ha hAm (subset_univ D)
    rw [hpu] at h3
    convert h3
  have hP : 0 ≤ (∏ e ∈ F, a e / (2 + a e)) * ∏ e ∈ F', a e / (2 + a e) :=
    mul_nonneg (prod_nonneg fun e _ ↦ div_nonneg (ha e) (by linarith [ha e]))
      (prod_nonneg fun e _ ↦ div_nonneg (ha e) (by linarith [ha e]))
  refine (mul_le_mul_of_nonneg_left h2 hP).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (sum_nonneg fun O _ ↦ clusterWeight_nonneg ha O)

open scoped Classical in
/-- **Two blocks of vertices.** See the module docstring. -/
theorem sum_blocks_le (hS : ∀ e, ∃ x y, x ≠ y ∧ S e = {x, y}) (ha : ∀ e, 0 ≤ a e)
    {b b' : Finset V} {u v : V} (huv : u ≠ v) {F F' : Finset E}
    (hF : ∀ x ∈ b, Reach S F {u} x) (hF' : ∀ y ∈ b', Reach S F' {v} y) (D : Finset E) :
    (∏ e ∈ F, a e / (2 + a e)) * (∏ e ∈ F', a e / (2 + a e)) *
        ∑ O ∈ D.powerset with ∃ x ∈ b, ∃ y ∈ b', Reach S O {x} y, clusterWeight S a O ≤
      coupledMean S (fun e ↦ a e / (2 + a e)) (spin {u, v}) *
        ∑ O ∈ D.powerset, clusterWeight S a O :=
  sum_event_le hS ha huv (fun _ _ h ⟨x, hx, y, hy, h1⟩ ↦ ⟨x, hx, y, hy, h1.mono h⟩)
    (fun _ h10 h11 ⟨x, hx, y, hy, h12⟩ ↦
      (((hF x hx).mono h10).trans h12).trans ((hF' y hy).mono h11).symm) D

end LGT.SpinClusters

end
