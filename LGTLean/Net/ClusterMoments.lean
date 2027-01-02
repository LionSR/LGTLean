/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import QICLean.Algebra.Combinatorics.ConnectedSetCount

/-!
# The connected components of a random set

Let `G` be a finite graph, and `K ω` a random set of its vertices, such that given vertices `A`
belong to it with at most the weight `Z u ^ #A`.

* `LGT.RandomClusters.clusters`: the connected components of a set of vertices. They are connected,
  disjoint, and cover the set.
* `LGT.RandomClusters.sum_prod_clusters_le`: **the mean of the product of `1 + a γ` over the
  components `γ`** is at most `Z exp (Σ_γ a γ u ^ #γ)`, the sum over all connected sets.
* `LGT.RandomClusters.sum_large_cluster_le`: a component with at least `m` vertices has at most the
  weight `2 |V| Z (Δ² u) ^ m`, if the degrees are at most `Δ` and `Δ² u ≤ 1/2`.
* `LGT.RandomClusters.sum_weight_clusters_le`: **a sum of weights `φ #γ` of the components has an
  exponential moment**, if `φ k ≤ A l k` and `φ k ≤ B ^ k`: it is at least `s` with at most the
  weight `Z exp (- s/l + 2 Δ² B e^A u |V| / l)`.
* `LGT.RandomClusters.sum_sq_clusters_le`: **the sum of the squares of the sizes of the components
  has an exponential moment.** If all components have at most `ℓ` vertices, this sum is at least `s`
  with at most the weight `Z exp (- s/ℓ + 8 e Δ² u |V| / ℓ)`.
-/

open Finset Relation

noncomputable section

namespace LGT.RandomClusters

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-! ### Components -/

open scoped Classical in
/-- The component of a vertex in a set. -/
def clusterAt (K : Finset V) (a : V) : Finset V :=
  K.filter (ReflTransGen (fun a b ↦ G.Adj a b ∧ b ∈ K) a)

/-- **The connected components of a set of vertices.** -/
def clusters (K : Finset V) : Finset (Finset V) := K.image (clusterAt G K)

/-- A nonempty connected set of vertices. -/
def IsCluster (γ : Finset V) : Prop := (G.induce (γ : Set V)).Connected

variable {G} {K : Finset V}

omit [Fintype V] [DecidableEq V] in
theorem mem_clusterAt {a b : V} : b ∈ clusterAt G K a ↔ b ∈ K ∧
    ReflTransGen (fun a b ↦ G.Adj a b ∧ b ∈ K) a b := by
  simp [clusterAt]

omit [Fintype V] [DecidableEq V] in
theorem clusterAt_eq {a b : V} (ha : a ∈ K) (h : b ∈ clusterAt G K a) :
    clusterAt G K b = clusterAt G K a := by
  obtain ⟨-, h1⟩ := mem_clusterAt.1 h
  have h2 : ReflTransGen (fun a b ↦ G.Adj a b ∧ b ∈ K) b a := by
    have key : b ∈ K ∧ ReflTransGen (fun a b ↦ G.Adj a b ∧ b ∈ K) b a := by
      clear h
      induction h1 with
      | refl => exact ⟨ha, .refl⟩
      | tail _ h2 ih => exact ⟨h2.2, .head ⟨h2.1.symm, ih.1⟩ ih.2⟩
    exact key.2
  ext c
  rw [mem_clusterAt, mem_clusterAt]
  exact and_congr_right fun _ ↦ ⟨h1.trans, h2.trans⟩

omit [Fintype V] in
theorem subset_of_mem_clusters {γ : Finset V} (hγ : γ ∈ clusters G K) : γ ⊆ K := by
  obtain ⟨a, -, rfl⟩ := mem_image.1 hγ
  exact fun b hb ↦ (mem_clusterAt.1 hb).1

omit [Fintype V] in
theorem eq_clusterAt {γ : Finset V} (hγ : γ ∈ clusters G K) {a : V} (ha : a ∈ γ) :
    γ = clusterAt G K a := by
  obtain ⟨b, h1, rfl⟩ := mem_image.1 hγ
  exact (clusterAt_eq h1 ha).symm

omit [Fintype V] in
theorem clusterAt_mem {a : V} (ha : a ∈ K) : clusterAt G K a ∈ clusters G K :=
  mem_image_of_mem _ ha

omit [Fintype V] [DecidableEq V] in
theorem self_mem_clusterAt {a : V} (ha : a ∈ K) : a ∈ clusterAt G K a :=
  mem_clusterAt.2 ⟨ha, .refl⟩

omit [Fintype V] in
/-- Different components are disjoint. -/
theorem disjoint_clusters {γ γ' : Finset V} (hγ : γ ∈ clusters G K) (hγ' : γ' ∈ clusters G K)
    (h : γ ≠ γ') : Disjoint γ γ' := disjoint_left.2 fun _ ha ha' ↦
  h ((eq_clusterAt hγ ha).trans (eq_clusterAt hγ' ha').symm)

omit [Fintype V] in
/-- A component contains the neighbours in the set. -/
theorem mem_of_adj {γ : Finset V} (hγ : γ ∈ clusters G K) {a b : V} (ha : a ∈ γ) (hb : b ∈ K)
    (hab : G.Adj a b) : b ∈ γ := by
  rw [eq_clusterAt hγ ha]
  exact mem_clusterAt.2 ⟨hb, .single ⟨hab, hb⟩⟩

omit [Fintype V] in
/-- Components are connected. -/
theorem isCluster_of_mem {γ : Finset V} (hγ : γ ∈ clusters G K) : IsCluster G γ := by
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hγ
  have h0 := self_mem_clusterAt (G := G) ha
  have h1 : ∀ b (hb : b ∈ clusterAt G K a), (G.induce
      (clusterAt G K a : Set V)).Reachable ⟨a, h0⟩ ⟨b, hb⟩ := fun b hb ↦ by
    have h2 := (mem_clusterAt.1 hb).2
    induction h2 with
    | refl => rfl
    | @tail b c h3 h4 ih =>
      have hb : b ∈ clusterAt G K a := by
        refine mem_clusterAt.2 ⟨?_, h3⟩
        rcases h3.cases_tail with h5 | ⟨d, -, h5⟩
        · rw [h5]; exact ha
        · exact h5.2
      exact (ih hb).trans (SimpleGraph.Adj.reachable (by exact h4.1))
  have : Nonempty (clusterAt G K a : Set V) := ⟨⟨a, h0⟩⟩
  exact ⟨fun a b ↦ (h1 a.val a.property).symm.trans (h1 b.val b.property)⟩

omit [Fintype V] in
/-- The sizes of the components add up. -/
theorem sum_card_clusters : ∑ γ ∈ clusters G K, #γ = #K := by
  have h1 : (clusters G K).biUnion id = K := by
    ext a
    simp only [mem_biUnion, id]
    exact ⟨fun ⟨γ, hγ, ha⟩ ↦ subset_of_mem_clusters hγ ha,
      fun ha ↦ ⟨_, clusterAt_mem ha, self_mem_clusterAt ha⟩⟩
  conv_rhs => rw [← h1]
  exact (card_biUnion fun γ hγ γ' hγ' h ↦ disjoint_clusters hγ hγ' h).symm

/-! ### Moments -/

section Moments

variable {Ω : Type*} [Fintype Ω] {W : Ω → ℝ} {R : Ω → Finset V} {Z u : ℝ}

open scoped Classical in
/-- **The mean of a product over the components.** -/
theorem sum_prod_clusters_le (hW : ∀ ω, 0 ≤ W ω) (hZ : 0 ≤ Z) (hu : 0 ≤ u)
    (hR : ∀ A : Finset V, (∑ ω, if A ⊆ R ω then W ω else 0) ≤ Z * u ^ #A) {a : Finset V → ℝ}
    (ha : ∀ γ, 0 ≤ a γ) : ∑ ω, W ω * ∏ γ ∈ clusters G (R ω), (1 + a γ) ≤
      Z * Real.exp (∑ γ with IsCluster G γ, a γ * u ^ #γ) := by
  set 𝒞 : Finset (Finset V) := univ.filter (IsCluster G) with h𝒞
  set D : Finset (Finset V) → Prop := fun F ↦ ∀ γ ∈ F, ∀ γ' ∈ F, γ ≠ γ' → Disjoint γ γ' with hD
  have h1 : ∀ ω, W ω * ∏ γ ∈ clusters G (R ω), (1 + a γ) ≤
      ∑ F ∈ 𝒞.powerset, (∏ γ ∈ F, a γ) *
        if D F then (if F.biUnion id ⊆ R ω then W ω else 0) else 0 := fun ω ↦ by
    simp only [add_comm (1 : ℝ)]
    rw [prod_add_one, mul_sum]
    have h2 : (clusters G (R ω)).powerset ⊆ 𝒞.powerset := powerset_mono.2 fun γ hγ ↦
      mem_filter.2 ⟨mem_univ _, isCluster_of_mem hγ⟩
    refine (sum_le_sum fun F hF ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg h2 fun F _ _ ↦ ?_)
    · have h3 := mem_powerset.1 hF
      rw [ite_eq_left (fun γ hγ γ' hγ' ↦ disjoint_clusters (h3 hγ) (h3 hγ') : D F),
        ite_eq_left (show F.biUnion id ⊆ R ω from
          biUnion_subset.2 fun γ hγ ↦ subset_of_mem_clusters (h3 hγ)), mul_comm]
    · refine mul_nonneg (prod_nonneg fun γ _ ↦ ha γ) ?_
      split_ifs
      · exact hW ω
      · exact le_rfl
      · exact le_rfl
  calc _ ≤ ∑ ω, ∑ F ∈ 𝒞.powerset, (∏ γ ∈ F, a γ) *
        (if D F then (if F.biUnion id ⊆ R ω then W ω else 0) else 0) := sum_le_sum fun ω _ ↦ h1 ω
    _ = ∑ F ∈ 𝒞.powerset, (∏ γ ∈ F, a γ) *
        ∑ ω, (if D F then (if F.biUnion id ⊆ R ω then W ω else 0) else 0) := by
        rw [sum_comm]
        exact sum_congr rfl fun F _ ↦ (mul_sum _ _ _).symm
    _ ≤ ∑ F ∈ 𝒞.powerset, Z * ∏ γ ∈ F, a γ * u ^ #γ := sum_le_sum fun F _ ↦ by
        by_cases h2 : D F
        · simp only [h2, ite_true]
          have h3 : #(F.biUnion id) = ∑ γ ∈ F, #γ :=
            card_biUnion fun γ hγ γ' hγ' h ↦ h2 γ hγ γ' hγ' h
          refine (mul_le_mul_of_nonneg_left (hR _) (prod_nonneg fun γ _ ↦ ha γ)).trans_eq ?_
          rw [h3, prod_mul_distrib, prod_pow_eq_pow_sum]
          ring
        · simp only [h2, ite_false, sum_const_zero, mul_zero]
          exact mul_nonneg hZ (prod_nonneg fun γ _ ↦ mul_nonneg (ha γ) (pow_nonneg hu _))
    _ = Z * ∏ γ ∈ 𝒞, (a γ * u ^ #γ + 1) := by rw [← mul_sum, prod_add_one]
    _ ≤ _ := by
        rw [Real.exp_sum]
        exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun γ _ ↦ by
          have := mul_nonneg (ha γ) (pow_nonneg hu #γ); linarith) fun γ _ ↦
            Real.add_one_le_exp _) hZ

open scoped Classical in
/-- The connected sets, sorted by their size. -/
theorem sum_isCluster_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (hΔ1 : 1 ≤ Δ) {f : ℕ → ℝ}
    (hf : ∀ k, 0 ≤ f k) : ∑ γ : Finset V with IsCluster G γ, f #γ ≤
      Fintype.card V * ∑ k ∈ Icc 1 (Fintype.card V), (Δ ^ 2 : ℝ) ^ k * f k := by
  have h1 : ∀ γ ∈ (univ.filter (IsCluster G) : Finset (Finset V)),
      #γ ∈ Icc 1 (Fintype.card V) := fun γ hγ ↦ by
    obtain ⟨⟨a, ha⟩⟩ := (mem_filter.1 hγ).2.nonempty
    exact mem_Icc.2 ⟨Finset.card_pos.2 ⟨a, ha⟩, card_le_univ _⟩
  rw [← sum_fiberwise_of_maps_to h1, mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  have h2 : #{γ : Finset V | #γ = k ∧ (G.induce (γ : Set V)).Connected} ≤
      Fintype.card V * (Δ ^ 2) ^ k := by
    refine (G.card_connected_induce_le hΔ k).trans (Nat.mul_le_mul_left _ ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hΔ1 (by omega)
  calc _ = ∑ γ ∈ (univ.filter (IsCluster G)).filter (fun γ ↦ #γ = k), f k :=
        sum_congr rfl fun γ hγ ↦ by rw [(mem_filter.1 hγ).2]
    _ = (#{γ : Finset V | #γ = k ∧ (G.induce (γ : Set V)).Connected} : ℝ) * f k := by
        rw [sum_const, nsmul_eq_mul, filter_filter]
        congr 3
        ext γ
        simp only [mem_filter, mem_univ, true_and, IsCluster, and_comm]
    _ ≤ (Fintype.card V * (Δ ^ 2) ^ k : ℝ) * f k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (hf k)
    _ = _ := mul_assoc _ _ _

/-- A geometric sum. -/
theorem sum_pow_le {w : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1 / 2) (m N : ℕ) :
    ∑ k ∈ Icc m N, w ^ k ≤ 2 * w ^ m := by
  have h1 : ∀ N, ∑ k ∈ Icc m N, w ^ k ≤ 2 * w ^ m - if m ≤ N then w ^ N else 0 := fun N ↦ by
    induction N with
    | zero =>
      rcases Nat.eq_zero_or_pos m with rfl | h
      · norm_num
      · rw [Icc_eq_empty (by omega), sum_empty, ite_eq_right (by omega)]
        have := pow_nonneg hw m
        linarith
    | succ N ih =>
      by_cases h : m ≤ N + 1
      · rw [sum_Icc_succ_top h, ite_eq_left h]
        rcases Nat.lt_or_ge N m with h2 | h2
        · obtain rfl : m = N + 1 := by omega
          rw [Icc_eq_empty (by omega), sum_empty]
          linarith
        · rw [ite_eq_left h2] at ih
          have h3 : w ^ (N + 1) ≤ w ^ N / 2 := by
            rw [pow_succ]
            nlinarith [pow_nonneg hw N]
          linarith
      · rw [Icc_eq_empty h, sum_empty, ite_eq_right h]
        have := pow_nonneg hw m
        linarith
  refine (h1 N).trans (sub_le_self _ ?_)
  split_ifs
  · exact pow_nonneg hw N
  · exact le_rfl

open scoped Classical in
/-- **A large component.** -/
theorem sum_large_cluster_le (hW : ∀ ω, 0 ≤ W ω) (hZ : 0 ≤ Z) (hu : 0 ≤ u)
    (hR : ∀ A : Finset V, (∑ ω, if A ⊆ R ω then W ω else 0) ≤ Z * u ^ #A) {Δ : ℕ}
    (hΔ : ∀ v, G.degree v ≤ Δ) (hΔ1 : 1 ≤ Δ) (hsmall : Δ ^ 2 * u ≤ 1 / 2) (m : ℕ) :
    (∑ ω, if ∃ γ ∈ clusters G (R ω), m ≤ #γ then W ω else 0) ≤
      2 * Fintype.card V * Z * (Δ ^ 2 * u) ^ m := by
  have hw : 0 ≤ (Δ : ℝ) ^ 2 * u := by positivity
  calc _ ≤ ∑ ω, ∑ γ : Finset V with IsCluster G γ,
        (if m ≤ #γ then (if γ ⊆ R ω then W ω else 0) else 0) := sum_le_sum fun ω _ ↦ by
        have h0 : ∀ γ : Finset V, 0 ≤ if m ≤ #γ then (if γ ⊆ R ω then W ω else 0) else 0 :=
          fun γ ↦ by split_ifs; exacts [hW ω, le_rfl, le_rfl]
        split_ifs with h
        · obtain ⟨γ, hγ, h1⟩ := h
          refine le_trans (le_of_eq ?_) (single_le_sum (fun γ _ ↦ h0 γ)
            (mem_filter.2 ⟨mem_univ γ, isCluster_of_mem hγ⟩))
          rw [ite_eq_left h1, ite_eq_left (subset_of_mem_clusters hγ)]
        · exact sum_nonneg fun γ _ ↦ h0 γ
    _ = ∑ γ : Finset V with IsCluster G γ,
        ∑ ω, (if m ≤ #γ then (if γ ⊆ R ω then W ω else 0) else 0) := sum_comm
    _ ≤ ∑ γ : Finset V with IsCluster G γ, if m ≤ #γ then Z * u ^ #γ else 0 :=
        sum_le_sum fun γ _ ↦ by
          split_ifs
          · exact hR γ
          · simp
    _ ≤ Fintype.card V * ∑ k ∈ Icc 1 (Fintype.card V),
        (Δ ^ 2 : ℝ) ^ k * (if m ≤ k then Z * u ^ k else 0) :=
        sum_isCluster_le (f := fun k ↦ if m ≤ k then Z * u ^ k else 0) hΔ hΔ1 fun k ↦ by
          split_ifs
          · positivity
          · exact le_rfl
    _ ≤ Fintype.card V * ∑ k ∈ Icc m (Fintype.card V), Z * (Δ ^ 2 * u) ^ k := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have h1 : ∀ k, (Δ ^ 2 : ℝ) ^ k * (if m ≤ k then Z * u ^ k else 0) =
            if m ≤ k then Z * (Δ ^ 2 * u) ^ k else 0 := fun k ↦ by
          split_ifs
          · rw [mul_pow]; ring
          · simp
        simp only [h1]
        rw [← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k _ _ ↦ by positivity
        obtain ⟨h2, h3⟩ := mem_filter.1 hk
        exact mem_Icc.2 ⟨h3, (mem_Icc.1 h2).2⟩
    _ ≤ Fintype.card V * (Z * (2 * (Δ ^ 2 * u) ^ m)) := by
        rw [← mul_sum]
        gcongr
        exact sum_pow_le hw hsmall m _
    _ = _ := by ring

open scoped Classical in
/-- **A sum of weights of the components**, for weights `φ k` of a component with `k` vertices that
are at most `A l k` and at most `B ^ k`. -/
theorem sum_weight_clusters_le (hW : ∀ ω, 0 ≤ W ω) (hZ : 0 ≤ Z) (hu : 0 ≤ u)
    (hR : ∀ A : Finset V, (∑ ω, if A ⊆ R ω then W ω else 0) ≤ Z * u ^ #A) {Δ : ℕ}
    (hΔ : ∀ v, G.degree v ≤ Δ) (hΔ1 : 1 ≤ Δ) {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k) {A B l : ℝ}
    (hB : 0 ≤ B) (hl0 : 0 < l) (hφA : ∀ k : ℕ, φ k ≤ A * l * k) (hφB : ∀ k : ℕ, 1 ≤ k → φ k ≤ B ^ k)
    (hsmall : Δ ^ 2 * (B * Real.exp A * u) ≤ 1 / 2) (s : ℝ) :
    (∑ ω, if s ≤ ∑ γ ∈ clusters G (R ω), φ #γ then W ω else 0) ≤
      Z * Real.exp (-(s / l) + Fintype.card V * (2 * (Δ ^ 2 * (B * Real.exp A * u))) / l) := by
  set a : Finset V → ℝ := fun γ ↦ Real.exp (φ #γ / l) - 1 with ha
  have ha0 : ∀ γ, 0 ≤ a γ := fun γ ↦
    sub_nonneg.2 (Real.one_le_exp (div_nonneg (hφ0 _) hl0.le))
  have h1 := sum_prod_clusters_le (G := G) hW hZ hu hR ha0
  have h2 : ∀ ω, (if s ≤ ∑ γ ∈ clusters G (R ω), φ #γ then W ω else 0) ≤
        Real.exp (-(s / l)) * (W ω * ∏ γ ∈ clusters G (R ω), (1 + a γ)) := fun ω ↦ by
    split_ifs with h
    · have h3 : ∏ γ ∈ clusters G (R ω), (1 + a γ) =
          Real.exp (∑ γ ∈ clusters G (R ω), φ #γ / l) := by
        rw [Real.exp_sum]
        exact prod_congr rfl fun γ _ ↦ by simp only [ha]; ring
      rw [h3, mul_left_comm, ← Real.exp_add]
      refine le_mul_of_one_le_right (hW ω) (Real.one_le_exp ?_)
      rw [← sum_div, neg_add_eq_sub, sub_nonneg]
      exact div_le_div_of_nonneg_right h hl0.le
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hW ω) (prod_nonneg fun γ _ ↦ by
        have := ha0 γ; linarith))
  have h3 : ∑ γ : Finset V with IsCluster G γ, a γ * u ^ #γ ≤
      Fintype.card V * (2 * (Δ ^ 2 * (B * Real.exp A * u))) / l := by
    have h4 : ∀ γ ∈ (univ.filter (IsCluster G) : Finset (Finset V)),
        a γ * u ^ #γ ≤ (B * Real.exp A * u) ^ #γ / l := fun γ hγ ↦ by
      have hk : 1 ≤ #γ := by
        obtain ⟨⟨v, hv⟩⟩ := (mem_filter.1 hγ).2.nonempty
        exact Finset.card_pos.2 ⟨v, hv⟩
      have h7 : φ #γ / l ≤ A * #γ := by
        rw [div_le_iff₀ hl0]
        exact (hφA _).trans_eq (by ring)
      have h8 : Real.exp (φ #γ / l) - 1 ≤ φ #γ / l * Real.exp (φ #γ / l) := by
        have h9 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(φ #γ / l)))
          (Real.exp_pos (φ #γ / l)).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h9
        linarith
      have h9 := hφB _ hk
      have h10 := hφ0 #γ
      calc _ ≤ (B ^ #γ / l * Real.exp (A * #γ)) * u ^ #γ := by
            refine mul_le_mul_of_nonneg_right (h8.trans ?_) (pow_nonneg hu _)
            gcongr
        _ = _ := by rw [mul_pow, mul_pow, ← Real.exp_natCast_mul, mul_comm A]; ring
    refine (sum_le_sum h4).trans ((sum_isCluster_le (G := G)
      (f := fun k ↦ (B * Real.exp A * u) ^ k / l) hΔ hΔ1 fun k ↦ by positivity).trans ?_)
    have h5 : ∀ k : ℕ, (Δ ^ 2 : ℝ) ^ k * ((B * Real.exp A * u) ^ k / l) =
        (Δ ^ 2 * (B * Real.exp A * u)) ^ k / l := fun k ↦ by
      rw [← mul_div_assoc, ← mul_pow]
    simp only [h5]
    rw [← sum_div, mul_div_assoc]
    have h6 := sum_pow_le (by positivity) hsmall 1 (Fintype.card V)
    rw [pow_one] at h6
    gcongr
  calc _ ≤ ∑ ω, Real.exp (-(s / l)) * (W ω * ∏ γ ∈ clusters G (R ω), (1 + a γ)) :=
        sum_le_sum fun ω _ ↦ h2 ω
    _ ≤ Real.exp (-(s / l)) * (Z * Real.exp
        (Fintype.card V * (2 * (Δ ^ 2 * (B * Real.exp A * u))) / l)) := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) hZ
    _ = _ := by rw [Real.exp_add]; ring

open scoped Classical in
/-- **The sum of the squares of the sizes of the components**, if all are small. -/
theorem sum_sq_clusters_le (hW : ∀ ω, 0 ≤ W ω) (hZ : 0 ≤ Z) (hu : 0 ≤ u)
    (hR : ∀ A : Finset V, (∑ ω, if A ⊆ R ω then W ω else 0) ≤ Z * u ^ #A) {Δ : ℕ}
    (hΔ : ∀ v, G.degree v ≤ Δ) (hΔ1 : 1 ≤ Δ) (hsmall : 4 * (Real.exp 1 * (Δ ^ 2 * u)) ≤ 1 / 2)
    {l : ℕ} (hl : 0 < l) (s : ℝ) :
    (∑ ω, if (∀ γ ∈ clusters G (R ω), #γ ≤ l) ∧ s ≤ ∑ γ ∈ clusters G (R ω), (#γ : ℝ) ^ 2 then
      W ω else 0) ≤
      Z * Real.exp (-(s / l) + Fintype.card V * (8 * (Real.exp 1 * (Δ ^ 2 * u))) / l) := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  set a : Finset V → ℝ := fun γ ↦ if #γ ≤ l then Real.exp ((#γ : ℝ) ^ 2 / l) - 1 else 0 with ha
  have ha0 : ∀ γ, 0 ≤ a γ := fun γ ↦ by
    simp only [ha]
    split_ifs
    · exact sub_nonneg.2 (Real.one_le_exp (by positivity))
    · exact le_rfl
  have h1 := sum_prod_clusters_le (G := G) hW hZ hu hR ha0
  have h2 : ∀ ω, (if (∀ γ ∈ clusters G (R ω), #γ ≤ l) ∧
      s ≤ ∑ γ ∈ clusters G (R ω), (#γ : ℝ) ^ 2 then W ω else 0) ≤
        Real.exp (-(s / l)) * (W ω * ∏ γ ∈ clusters G (R ω), (1 + a γ)) := fun ω ↦ by
    split_ifs with h
    · have h3 : ∏ γ ∈ clusters G (R ω), (1 + a γ) =
          Real.exp (∑ γ ∈ clusters G (R ω), (#γ : ℝ) ^ 2 / l) := by
        rw [Real.exp_sum]
        refine prod_congr rfl fun γ hγ ↦ ?_
        simp only [ha, ite_eq_left (h.1 γ hγ)]
        ring
      rw [h3, mul_left_comm, ← Real.exp_add]
      refine le_mul_of_one_le_right (hW ω) (Real.one_le_exp ?_)
      rw [← sum_div, neg_add_eq_sub, sub_nonneg]
      exact div_le_div_of_nonneg_right h.2 hl0.le
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hW ω) (prod_nonneg fun γ _ ↦ by
        have := ha0 γ; linarith))
  have h3 : ∑ γ : Finset V with IsCluster G γ, a γ * u ^ #γ ≤
      Fintype.card V * (8 * (Real.exp 1 * (Δ ^ 2 * u))) / l := by
    have h4 : ∀ γ : Finset V, a γ * u ^ #γ ≤ (4 * (Real.exp 1 * u)) ^ #γ / l := fun γ ↦ by
      have h5 : a γ ≤ (4 * Real.exp 1) ^ #γ / l := by
        simp only [ha]
        split_ifs with h6
        · have h7 : (#γ : ℝ) ^ 2 / l ≤ #γ := by
            rw [div_le_iff₀ hl0, sq]
            exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 h6) (Nat.cast_nonneg _)
          have h8 : ∀ y : ℝ, Real.exp y - 1 ≤ y * Real.exp y := fun y ↦ by
            have h9 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h9
            linarith
          have h9 : ((#γ : ℕ) : ℝ) ^ 2 ≤ 4 ^ #γ := by
            have h10 : (#γ) ^ 2 ≤ (2 ^ #γ) ^ 2 :=
              Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 2
            rw [← pow_mul, mul_comm, pow_mul] at h10
            exact_mod_cast h10
          calc _ ≤ (#γ : ℝ) ^ 2 / l * Real.exp ((#γ : ℝ) ^ 2 / l) := h8 _
            _ ≤ 4 ^ #γ / l * Real.exp #γ := by gcongr
            _ = _ := by
              rw [mul_pow, ← Real.exp_natCast_mul, mul_one]
              ring
        · positivity
      calc _ ≤ (4 * Real.exp 1) ^ #γ / l * u ^ #γ :=
            mul_le_mul_of_nonneg_right h5 (pow_nonneg hu _)
        _ = _ := by rw [← mul_assoc, mul_pow (4 * Real.exp 1)]; ring
    refine (sum_le_sum fun γ _ ↦ h4 γ).trans ((sum_isCluster_le (G := G)
      (f := fun k ↦ (4 * (Real.exp 1 * u)) ^ k / l) hΔ hΔ1 fun k ↦ by positivity).trans ?_)
    have h5 : ∀ k : ℕ, (Δ ^ 2 : ℝ) ^ k * ((4 * (Real.exp 1 * u)) ^ k / l) =
        (4 * (Real.exp 1 * (Δ ^ 2 * u))) ^ k / l := fun k ↦ by
      rw [← mul_div_assoc, ← mul_pow]
      congr 2
      ring
    simp only [h5]
    rw [← sum_div, mul_div_assoc]
    have h6 := sum_pow_le (by positivity) hsmall 1 (Fintype.card V)
    rw [pow_one] at h6
    gcongr
    linarith
  calc _ ≤ ∑ ω, Real.exp (-(s / l)) * (W ω * ∏ γ ∈ clusters G (R ω), (1 + a γ)) :=
        sum_le_sum fun ω _ ↦ h2 ω
    _ ≤ Real.exp (-(s / l)) * (Z * Real.exp
        (Fintype.card V * (8 * (Real.exp 1 * (Δ ^ 2 * u))) / l)) := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) hZ
    _ = _ := by rw [Real.exp_add]; ring

end Moments

end LGT.RandomClusters

end
