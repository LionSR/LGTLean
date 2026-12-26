/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

/-!
# Events in distinct clusters

Let the elements `e ∈ E` be sets `S e` of vertices, for example the edges of a graph, and let `w`
be a weight on the sets `O` of open elements with `w (O₁ ∪ O₂) = w O₁ w O₂` if no element of `O₁`
has a vertex in common with an element of `O₂`. Examples are independent elements, and the random
clusters of `LGTLean/Net/SpinClusters.lean`, both with the weight normalized by the one of the
empty set.

* `LGT.Clusters.cluster S O b` — the open elements that are connected with the set `b` of vertices.
* `LGT.Clusters.sum_cluster` — the sum over `O` as a sum over the cluster `C` of `b` and over the
  sets of elements that do not touch `C` or `b`.
* `LGT.Clusters.Successive` — given a list of pairs of a set `b` and an event `A`: the cluster of
  the first `b` satisfies the first `A`, and after its removal the rest of the list holds for the
  remaining open elements.
* `LGT.Clusters.sum_successive_le` — **if every single event has a probability of at most `g i`, for
  all subsets of a set of allowed elements, then the successive events have together a probability
  of at most `∏ g i`.** This is a substitute for the inequality of van den Berg and Kesten, for
  events that occur in distinct clusters; it does not need independent elements.
* `LGT.Clusters.successive_of_pairwise` — clusters such that each one is apart from the sets of the
  list before it give a list of successive events.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT.Clusters

variable {V E : Type*} [DecidableEq E] (S : E → Finset V)

/-- The vertices that are connected with `b` by the elements of `O`. -/
inductive Reach (O : Finset E) (b : Finset V) : V → Prop
  | start {v : V} : v ∈ b → Reach O b v
  | step {u v : V} {e : E} : Reach O b u → e ∈ O → u ∈ S e → v ∈ S e → Reach O b v

variable {S}

omit [DecidableEq E] in
theorem Reach.mono {O O' : Finset E} (h : O ⊆ O') {b : Finset V} {v : V} (hv : Reach S O b v) :
    Reach S O' b v := by
  induction hv with
  | start hv => exact .start hv
  | step _ he hu hv ih => exact .step ih (h he) hu hv

open scoped Classical in
variable (S) in
/-- **The open elements that are connected with `b`.** -/
def cluster (O : Finset E) (b : Finset V) : Finset E := O.filter fun e ↦ ∃ v ∈ S e, Reach S O b v

open scoped Classical in
variable (S) in
/-- The elements of `D` that do not touch the vertices connected with `b` by `C`. -/
def away (D C : Finset E) (b : Finset V) : Finset E := D.filter fun e ↦ ∀ v ∈ S e, ¬Reach S C b v

omit [DecidableEq E] in
theorem mem_cluster {O : Finset E} {b : Finset V} {e : E} :
    e ∈ cluster S O b ↔ e ∈ O ∧ ∃ v ∈ S e, Reach S O b v := by
  classical exact mem_filter

omit [DecidableEq E] in
theorem mem_away {D C : Finset E} {b : Finset V} {e : E} :
    e ∈ away S D C b ↔ e ∈ D ∧ ∀ v ∈ S e, ¬Reach S C b v := by
  classical exact mem_filter

omit [DecidableEq E] in
theorem cluster_subset (O : Finset E) (b : Finset V) : cluster S O b ⊆ O := fun _ he ↦
  (mem_cluster.1 he).1

omit [DecidableEq E] in
theorem reach_cluster {O : Finset E} {b : Finset V} {v : V} :
    Reach S (cluster S O b) b v ↔ Reach S O b v := by
  refine ⟨fun h ↦ h.mono (cluster_subset O b), fun h ↦ ?_⟩
  induction h with
  | start hv => exact .start hv
  | step hu he hu' hv ih => exact .step ih (mem_cluster.2 ⟨he, _, hu', hu⟩) hu' hv

omit [DecidableEq E] in
theorem cluster_cluster (O : Finset E) (b : Finset V) :
    cluster S (cluster S O b) b = cluster S O b := by
  ext e
  rw [mem_cluster]
  simp only [reach_cluster]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (mem_cluster.1 h).2⟩⟩

theorem sdiff_cluster_subset_away {D O : Finset E} (h : O ⊆ D) (b : Finset V) :
    O \ cluster S O b ⊆ away S D (cluster S O b) b := fun e he ↦ by
  rw [Finset.mem_sdiff] at he
  exact mem_away.2 ⟨h he.1, fun v hv h1 ↦ he.2 (mem_cluster.2 ⟨he.1, v, hv, reach_cluster.1 h1⟩)⟩

theorem reach_union {D C O : Finset E} {b : Finset V} (h : O ⊆ away S D C b) {v : V} :
    Reach S (C ∪ O) b v ↔ Reach S C b v := by
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ h1.mono subset_union_left⟩
  induction h1 with
  | start hv => exact .start hv
  | step hu he hu' hv ih =>
    rcases mem_union.1 he with h2 | h2
    · exact .step ih h2 hu' hv
    · exact absurd ih ((mem_away.1 (h h2)).2 _ hu')

theorem cluster_union {D C O : Finset E} {b : Finset V} (hC : cluster S C b = C)
    (h : O ⊆ away S D C b) : cluster S (C ∪ O) b = C := by
  ext e
  rw [mem_cluster]
  simp only [reach_union h]
  constructor
  · rintro ⟨h1, v, hv, h2⟩
    rcases mem_union.1 h1 with h3 | h3
    · exact h3
    · exact absurd h2 ((mem_away.1 (h h3)).2 v hv)
  · intro h1
    exact ⟨mem_union_left _ h1, (mem_cluster.1 (hC.symm ▸ h1)).2⟩

theorem union_sdiff_cluster {D C O : Finset E} {b : Finset V} (hC : cluster S C b = C)
    (h : O ⊆ away S D C b) : (C ∪ O) \ C = O := by
  ext e
  rw [Finset.mem_sdiff, mem_union]
  refine ⟨fun h1 ↦ h1.1.resolve_left h1.2, fun h1 ↦ ⟨Or.inr h1, fun h2 ↦ ?_⟩⟩
  obtain ⟨v, hv, h3⟩ := (mem_cluster.1 (hC.symm ▸ h2)).2
  exact (mem_away.1 (h h1)).2 v hv h3

open scoped Classical in
/-- **The sum over the open elements, cluster by cluster.** -/
theorem sum_cluster {M : Type*} [AddCommMonoid M] (D : Finset E) (b : Finset V)
    (f : Finset E → Finset E → M) :
    ∑ O ∈ D.powerset, f (cluster S O b) (O \ cluster S O b) =
      ∑ C ∈ D.powerset with cluster S C b = C, ∑ O ∈ (away S D C b).powerset, f C O := by
  rw [sum_sigma']
  refine sum_bij' (fun O _ ↦ ⟨cluster S O b, O \ cluster S O b⟩) (fun x _ ↦ x.1 ∪ x.2)
    ?_ ?_ ?_ ?_ ?_
  · intro O hO
    have hO' := mem_powerset.1 hO
    exact mem_sigma.2 ⟨mem_filter.2 ⟨mem_powerset.2 ((cluster_subset O b).trans hO'),
      cluster_cluster O b⟩, mem_powerset.2 (sdiff_cluster_subset_away hO' b)⟩
  · rintro ⟨C, O⟩ h
    obtain ⟨h1, h2⟩ := mem_sigma.1 h
    exact mem_powerset.2 (union_subset (mem_powerset.1 (mem_filter.1 h1).1)
      ((mem_powerset.1 h2).trans fun e he ↦ (mem_away.1 he).1))
  · intro O _
    exact union_sdiff_of_subset (cluster_subset O b)
  · rintro ⟨C, O⟩ h
    obtain ⟨h1, h2⟩ := mem_sigma.1 h
    have h3 := (mem_filter.1 h1).2
    have h4 := mem_powerset.1 h2
    simp only [cluster_union h3 h4, union_sdiff_cluster h3 h4]
  · intro O _
    rfl

variable (S) in
/-- **Successive events in distinct clusters.** The cluster of the first set satisfies the first
event, and after its removal the rest of the list holds for the remaining open elements. -/
def Successive (O : Finset E) : List (Finset V × (Finset E → Prop)) → Prop
  | [] => True
  | x :: l => x.2 (cluster S O x.1) ∧ Successive (O \ cluster S O x.1) l

omit [DecidableEq E] in
theorem away_subset (D C : Finset E) (b : Finset V) : away S D C b ⊆ D := fun _ he ↦
  (mem_away.1 he).1

/-- A weight that is a product for sets of elements without a common vertex. -/
def IsMultiplicative (S : E → Finset V) (w : Finset E → ℝ) : Prop :=
  ∀ O₁ O₂, (∀ e₁ ∈ O₁, ∀ e₂ ∈ O₂, Disjoint (S e₁) (S e₂)) → w (O₁ ∪ O₂) = w O₁ * w O₂

open scoped Classical in
/-- **One cluster removed.** If the event `B` for the remaining elements has a probability of at
most `P` for all sets of allowed elements that do not touch the cluster of `b`, the events `A` for
the cluster and `B` for the rest have together a probability of at most `P` times that of `A`. -/
theorem sum_cluster_and_le {w : Finset E → ℝ} (hw : ∀ O, 0 ≤ w O) (hmul : IsMultiplicative S w)
    {D : Finset E} {b : Finset V} (A : Finset E → Prop) {B : Finset E → Prop} {P : ℝ}
    (hB : ∀ C ⊆ D, ∑ O ∈ (away S D C b).powerset with B O, w O ≤
      P * ∑ O ∈ (away S D C b).powerset, w O) :
    ∑ O ∈ D.powerset with A (cluster S O b) ∧ B (O \ cluster S O b), w O ≤
      P * ∑ O ∈ D.powerset with A (cluster S O b), w O := by
  -- the weight is the product of the weights of the cluster and of the rest
  have hsplit : ∀ O, w O = w (cluster S O b) * w (O \ cluster S O b) := fun O ↦ by
    rw [← hmul, union_sdiff_of_subset (cluster_subset O b)]
    intro e₁ h1 e₂ h2
    rw [Finset.mem_sdiff] at h2
    obtain ⟨h3, v, hv, h4⟩ := mem_cluster.1 h1
    refine disjoint_left.2 fun u hu hu' ↦ h2.2 (mem_cluster.2 ⟨h2.1, u, hu', ?_⟩)
    exact .step h4 h3 hv hu
  have h1 : ∀ B : Finset E → Prop, ∑ O ∈ D.powerset with
      A (cluster S O b) ∧ B (O \ cluster S O b), w O =
      ∑ C ∈ D.powerset with cluster S C b = C, (if A C then w C else 0) *
        ∑ O ∈ (away S D C b).powerset with B O, w O := fun B ↦ by
    have h2 := sum_cluster (S := S) D b fun C O ↦
      (if A C then w C else 0) * if B O then w O else 0
    simp only [← mul_sum, ← sum_filter] at h2
    rw [← h2, sum_filter]
    refine sum_congr rfl fun O _ ↦ ?_
    by_cases h3 : A (cluster S O b) <;> by_cases h4 : B (O \ cluster S O b) <;>
      simp [h3, h4, ← hsplit]
  have h3 := h1 fun _ ↦ True
  simp only [and_true, filter_true] at h3
  rw [h1 B, h3, mul_sum]
  refine sum_le_sum fun C hC ↦ ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hB C (mem_powerset.1 (mem_filter.1 hC).1))
    (by split_ifs; exacts [hw C, le_rfl])

open scoped Classical in
/-- **Successive events in distinct clusters have at most the product of the probabilities.** The
hypothesis `hg` bounds the probability of the single events, for every subset `D` of the set `D₀`
of allowed elements. -/
theorem sum_successive_le {w : Finset E → ℝ} (hw : ∀ O, 0 ≤ w O) (hmul : IsMultiplicative S w)
    {D₀ : Finset E} (l : List ((Finset V × (Finset E → Prop)) × ℝ)) (hg0 : ∀ x ∈ l, 0 ≤ x.2)
    (hg : ∀ x ∈ l, ∀ D ⊆ D₀, ∑ O ∈ D.powerset with x.1.2 (cluster S O x.1.1), w O ≤
      x.2 * ∑ O ∈ D.powerset, w O) {D : Finset E} (hD : D ⊆ D₀) :
    ∑ O ∈ D.powerset with Successive S O (l.map Prod.fst), w O ≤
      (l.map Prod.snd).prod * ∑ O ∈ D.powerset, w O := by
  induction l generalizing D with
  | nil => simp [Successive]
  | cons x l ih =>
    have hP : 0 ≤ (l.map Prod.snd).prod := List.prod_nonneg fun a ha ↦ by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
      exact hg0 y (List.mem_cons_of_mem _ hy)
    have h1 := sum_cluster_and_le (S := S) hw hmul (D := D) (b := x.1.1) x.1.2
      (B := fun O ↦ Successive S O (l.map Prod.fst)) fun C _ ↦
        ih (fun y hy ↦ hg0 y (List.mem_cons_of_mem _ hy))
          (fun y hy ↦ hg y (List.mem_cons_of_mem _ hy)) ((away_subset D C _).trans hD)
    simp only [List.map_cons, List.prod_cons, Successive]
    refine h1.trans ((mul_le_mul_of_nonneg_left (hg x List.mem_cons_self D hD) hP).trans ?_)
    exact le_of_eq (by ring)

/-! ### Chains of distinct clusters -/

omit [DecidableEq E] in
theorem Reach.trans {O : Finset E} {b : Finset V} {u v : V} (h1 : Reach S O b u)
    (h2 : Reach S O {u} v) : Reach S O b v := by
  induction h2 with
  | start hv => rw [mem_singleton.1 hv]; exact h1
  | step _ he hu hv ih => exact .step ih he hu hv

omit [DecidableEq E] in
theorem Reach.symm {O : Finset E} {u v : V} (h : Reach S O {u} v) : Reach S O {v} u := by
  induction h with
  | start hv => rw [mem_singleton.1 hv]; exact .start (mem_singleton_self u)
  | step _ he hu hv ih => exact (Reach.step (.start (mem_singleton_self _)) he hv hu).trans ih

omit [DecidableEq E] in
theorem Reach.exists_mem {O : Finset E} {b : Finset V} {v : V} (h : Reach S O b v) :
    ∃ u ∈ b, Reach S O {u} v := by
  induction h with
  | start hv => exact ⟨_, hv, .start (mem_singleton_self _)⟩
  | step _ he hu hv ih =>
    obtain ⟨u, hu', h1⟩ := ih
    exact ⟨u, hu', .step h1 he hu hv⟩

omit [DecidableEq E] in
/-- Connected vertices have the same cluster. -/
theorem cluster_congr {O : Finset E} {u v : V} (h : Reach S O {u} v) :
    cluster S O {u} = cluster S O {v} := by
  ext e
  rw [mem_cluster, mem_cluster]
  exact and_congr_right fun _ ↦ exists_congr fun x ↦ and_congr_right fun _ ↦
    ⟨fun h1 ↦ h.symm.trans h1, fun h1 ↦ h.trans h1⟩

omit [DecidableEq E] in
/-- The cluster of a vertex of `b` in the cluster of `b`. -/
theorem cluster_cluster_of_mem {O : Finset E} {b : Finset V} {v : V} (hv : v ∈ b) :
    cluster S (cluster S O b) {v} = cluster S O {v} := by
  have h1 : ∀ {u}, Reach S O {v} u → Reach S (cluster S O b) {v} u := fun {u} h ↦ by
    induction h with
    | start hu => exact .start hu
    | step hu he hu' hx ih =>
      exact .step ih (mem_cluster.2 ⟨he, _, hu', (Reach.start hv).trans hu⟩) hu' hx
  ext e
  rw [mem_cluster, mem_cluster (O := O) (b := {v})]
  constructor
  · rintro ⟨h2, u, hu, h3⟩
    exact ⟨cluster_subset O b h2, u, hu, h3.mono (cluster_subset O b)⟩
  · rintro ⟨h2, u, hu, h3⟩
    exact ⟨mem_cluster.2 ⟨h2, u, hu, (Reach.start hv).trans h3⟩, u, hu, h1 h3⟩

/-- The cluster of a vertex that is not connected with `b` stays when the cluster of `b` is
removed. -/
theorem reach_sdiff_cluster {O : Finset E} {b : Finset V} {v : V} (hv : ¬Reach S O b v) {u : V} :
    Reach S (O \ cluster S O b) {v} u ↔ Reach S O {v} u := by
  refine ⟨fun h ↦ h.mono sdiff_subset, fun h ↦ ?_⟩
  induction h with
  | start hu => exact .start hu
  | step hu he hu' hx ih =>
    refine .step ih (Finset.mem_sdiff.2 ⟨he, fun h1 ↦ hv ?_⟩) hu' hx
    obtain ⟨_, y, hy, h2⟩ := mem_cluster.1 h1
    exact (Reach.step h2 he hy hu').trans hu.symm

theorem cluster_sdiff_cluster {O : Finset E} {b : Finset V} {v : V} (hv : ¬Reach S O b v) :
    cluster S (O \ cluster S O b) {v} = cluster S O {v} := by
  ext e
  rw [mem_cluster, mem_cluster]
  simp only [reach_sdiff_cluster hv, Finset.mem_sdiff]
  refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, fun h1 ↦ hv ?_⟩, h.2⟩⟩
  obtain ⟨h2, u, hu, h3⟩ := h
  obtain ⟨_, y, hy, h4⟩ := mem_cluster.1 h1
  exact (Reach.step h4 h2 hy hu).trans h3.symm

/-- A vertex that is connected with `b` has no cluster after the removal of the cluster of `b`. -/
theorem cluster_sdiff_cluster_eq_empty {O : Finset E} {b : Finset V} {v : V} (hv : Reach S O b v) :
    cluster S (O \ cluster S O b) {v} = ∅ := by
  refine eq_empty_of_forall_notMem fun e he ↦ ?_
  obtain ⟨h1, u, hu, h2⟩ := mem_cluster.1 he
  rw [Finset.mem_sdiff] at h1
  exact h1.2 (mem_cluster.2 ⟨h1.1, u, hu, hv.trans (h2.mono sdiff_subset)⟩)

variable (S) in
/-- One of the clusters that meet `b` satisfies `P`. -/
def Meets (b : Finset V) (P : Finset E → Prop) (O : Finset E) : Prop :=
  ∃ v ∈ b, P (cluster S O {v})

variable (S) in
/-- No cluster that meets the second set and satisfies the second event is connected with the first
set. -/
def Apart (O : Finset E) (x y : Finset V × (Finset E → Prop)) : Prop :=
  ∀ v ∈ y.1, y.2 (cluster S O {v}) → ¬Reach S O x.1 v

/-- **A chain of clusters, each apart from the sets before, is a list of successive events.** -/
theorem successive_of_pairwise {O : Finset E} {l : List (Finset V × (Finset E → Prop))}
    (h0 : ∀ x ∈ l, ¬x.2 ∅) (h1 : ∀ x ∈ l, Meets S x.1 x.2 O) (h2 : l.Pairwise (Apart S O)) :
    Successive S O (l.map fun x ↦ (x.1, Meets S x.1 x.2)) := by
  induction l generalizing O with
  | nil => trivial
  | cons x l ih =>
    rw [List.pairwise_cons] at h2
    refine ⟨?_, ih (fun y hy ↦ h0 y (List.mem_cons_of_mem _ hy)) (fun y hy ↦ ?_) ?_⟩
    · obtain ⟨v, hv, h3⟩ := h1 x List.mem_cons_self
      exact ⟨v, hv, by rwa [cluster_cluster_of_mem hv]⟩
    · obtain ⟨v, hv, h3⟩ := h1 y (List.mem_cons_of_mem _ hy)
      exact ⟨v, hv, by rwa [cluster_sdiff_cluster (h2.1 y hy v hv h3)]⟩
    · refine h2.2.imp_of_mem fun {y z} _ hz h3 v hv h4 h5 ↦ ?_
      by_cases h6 : Reach S O x.1 v
      · rw [cluster_sdiff_cluster_eq_empty h6] at h4
        exact h0 z (List.mem_cons_of_mem _ hz) h4
      · rw [cluster_sdiff_cluster h6] at h4
        exact h3 v hv h4 (h5.mono sdiff_subset)

end LGT.Clusters

end
