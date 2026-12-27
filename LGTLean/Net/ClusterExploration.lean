/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DecisionTree
import LGTLean.Net.DisjointClusters

/-!
# The exploration of the clusters of a set

Let `S e`, `e ∈ E`, be the vertices of the element `e`, `O` the set of the open elements, `b` a set
of vertices and `D` a set of elements. The decision tree `LGT.DecisionTree.explore S b D` asks for
the elements of `D` that have a vertex that is already known to be joined to `b`, one after the
other, until there is none left.

* `LGT.DecisionTree.asks_explore`: it asks for `e` only if a vertex of `e` is joined to `b` by open
  elements.
* `LGT.DecisionTree.determines_explore`: it determines every function that depends on the open
  elements of `D` in the clusters of `b` only.
* `LGT.DecisionTree.variance_le_explore`: so by `LGT.DecisionTree.variance_le` the variance of such
  a function, if it is increasing with values in `[0, 1]`, is at most the sum over `e ∈ D` of the
  probability that a vertex of `e` is joined to `b`, times the covariance with `1{e ∈ O}`.

* `LGT.DecisionTree.card_mul_variance_le`: the mean over several sets `b`.

This is the exploration in the proof of Lemma `cor:OSSS` of H. Duminil-Copin, A. Raoufi, V. Tassion,
arXiv:1705.03104v2, without the choice of a box.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/DecisionTree.lean`.
-/

open Finset LGT.Clusters

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.DecisionTree

variable {V E : Type*} [Fintype E] [DecidableEq E] (S : E → Finset V) (b : Finset V) (D : Finset E)

/-- The next element: one of `D` that was not asked for, with a vertex that is joined to `b`. -/
def IsNext (A η : Finset E) (e : E) : Prop := e ∈ D ∧ e ∉ A ∧ ∃ v ∈ S e, Reach S η b v

open scoped Classical in
/-- The exploration with at most `n` questions, after the questions `A` with the open elements
`η`. -/
def exploreFrom : ℕ → Finset E → Finset E → DecisionTree E
  | 0, _, _ => leaf
  | n + 1, A, η =>
    if h : ∃ e, IsNext S b D A η e then
      query h.choose (exploreFrom n (insert h.choose A) η)
        (exploreFrom n (insert h.choose A) (insert h.choose η))
    else leaf

/-- **The exploration of the clusters of `b` in `D`.** -/
def explore : DecisionTree E := exploreFrom S b D D.card ∅ ∅

variable {S b D}

theorem isFresh_exploreFrom : ∀ (n : ℕ) (A η : Finset E), (exploreFrom S b D n A η).IsFresh A
  | 0, _, _ => trivial
  | n + 1, A, η => by
    rw [exploreFrom]
    split_ifs with h
    · exact ⟨h.choose_spec.2.1, isFresh_exploreFrom n _ _, isFresh_exploreFrom n _ _⟩
    · trivial

theorem asks_exploreFrom {O : Finset E} {e : E} : ∀ (n : ℕ) (A η : Finset E), η ⊆ O →
    (exploreFrom S b D n A η).Asks O e → e ∈ D ∧ ∃ v ∈ S e, Reach S O b v
  | 0, _, _, _, h => h.elim
  | n + 1, A, η, hη, h => by
    rw [exploreFrom] at h
    split_ifs at h with h1
    · obtain ⟨hD, -, v, hv, hr⟩ := h1.choose_spec
      rcases h with rfl | h
      · exact ⟨hD, v, hv, hr.mono hη⟩
      · split_ifs at h with h2
        · exact asks_exploreFrom n _ _ (insert_subset h2 hη) h
        · exact asks_exploreFrom n _ _ hη h
    · exact h.elim

/-- The exploration asks only for elements at the clusters of `b`. -/
theorem asks_explore {O : Finset E} {e : E} (h : (explore S b D).Asks O e) :
    e ∈ D ∧ ∃ v ∈ S e, Reach S O b v := asks_exploreFrom _ _ _ (empty_subset O) h

/-- If no element is left, the clusters are known. -/
theorem cluster_eq_of_forall {A η O : Finset E} (hA : A ⊆ D) (hO : O ∩ A = η)
    (h : ∀ e, ¬IsNext S b D A η e) : cluster S (O ∩ D) b = cluster S η b := by
  have h1 : η ⊆ O ∩ D := hO ▸ inter_subset_inter_left hA
  have hstep : ∀ e ∈ O ∩ D, ∀ v ∈ S e, Reach S η b v → e ∈ η := fun e he v hv hr ↦ by
    obtain ⟨heO, heD⟩ := mem_inter.1 he
    rw [← hO]
    exact mem_inter.2 ⟨heO, by_contra fun h2 ↦ h e ⟨heD, h2, v, hv, hr⟩⟩
  have hreach : ∀ v, Reach S (O ∩ D) b v → Reach S η b v := fun v hv ↦ by
    induction hv with
    | start hv => exact .start hv
    | step _ he hu hv ih => exact .step ih (hstep _ he _ hu ih) hu hv
  ext e
  rw [mem_cluster, mem_cluster]
  exact ⟨fun ⟨he, v, hv, hr⟩ ↦ ⟨hstep e he v hv (hreach v hr), v, hv, hreach v hr⟩,
    fun ⟨he, v, hv, hr⟩ ↦ ⟨h1 he, v, hv, hr.mono h1⟩⟩

theorem determines_exploreFrom {f : Finset E → ℝ}
    (hf : ∀ O O', cluster S (O ∩ D) b = cluster S (O' ∩ D) b → f O = f O') :
    ∀ (n : ℕ) (A η : Finset E), A ⊆ D → (D \ A).card ≤ n →
      (exploreFrom S b D n A η).Determines f A η
  | 0, A, η, hA, hn => fun O O' hO hO' ↦ by
    have h1 : ∀ e, ¬IsNext S b D A η e := fun e he ↦ by
      have h2 := card_pos.2 ⟨e, mem_sdiff.2 ⟨he.1, he.2.1⟩⟩
      omega
    exact hf _ _ ((cluster_eq_of_forall hA hO h1).trans (cluster_eq_of_forall hA hO' h1).symm)
  | n + 1, A, η, hA, hn => by
    rw [exploreFrom]
    split_ifs with h
    · obtain ⟨hD, hA', -⟩ := h.choose_spec
      have h1 : insert h.choose A ⊆ D := insert_subset hD hA
      have h2 : (D \ insert h.choose A).card ≤ n := by
        have h3 : (D \ insert h.choose A).card < (D \ A).card := card_lt_card
          ((ssubset_iff_of_subset (sdiff_subset_sdiff (subset_refl D) (subset_insert _ A))).2
            ⟨_, mem_sdiff.2 ⟨hD, hA'⟩, fun h4 ↦ (mem_sdiff.1 h4).2 (mem_insert_self _ _)⟩)
        omega
      exact ⟨determines_exploreFrom hf n _ _ h1 h2, determines_exploreFrom hf n _ _ h1 h2⟩
    · have h1 : ∀ e, ¬IsNext S b D A η e := fun e he ↦ h ⟨e, he⟩
      exact fun O O' hO hO' ↦ hf _ _
        ((cluster_eq_of_forall hA hO h1).trans (cluster_eq_of_forall hA hO' h1).symm)

/-- **The exploration determines the functions of the clusters.** -/
theorem determines_explore {f : Finset E → ℝ}
    (hf : ∀ O O', cluster S (O ∩ D) b = cluster S (O' ∩ D) b → f O = f O') :
    (explore S b D).Determines f ∅ ∅ :=
  determines_exploreFrom hf _ _ _ (empty_subset D) (by rw [sdiff_empty])

theorem mean_mono {μ : Finset E → ℝ} (hμ : ∀ O, 0 < μ O) {f f' : Finset E → ℝ}
    (h : ∀ O, f O ≤ f' O) : mean μ f ≤ mean μ f' := by
  rw [← cond_empty, ← cond_empty]
  exact cond_mono hμ (subset_refl ∅) h

/-- The covariance of increasing functions is not negative. -/
theorem cov_nonneg {μ : Finset E → ℝ} (H : IsMonotoneWeight μ) {f f' : Finset E → ℝ}
    (hf : Monotone f) (hf' : Monotone f') : 0 ≤ cov μ f f' := by
  have h1 := sum_mass_mul_condCov_le H hf hf' univ
  have h2 : ∑ η ∈ univ.powerset, mass μ univ η * condCov μ univ η f f' = 0 :=
    sum_eq_zero fun η _ ↦ by
      rw [condCov, cond_univ H.pos, cond_univ H.pos, cond_univ H.pos, sub_self, mul_zero]
  rw [h2] at h1
  have h3 := nonneg_of_mul_nonneg_right h1 (mass_pos H.pos (subset_refl ∅))
  simp only [condCov, cond_empty] at h3
  exact h3

theorem monotone_mem (e : E) : Monotone fun O : Finset E ↦ if e ∈ O then (1 : ℝ) else 0 :=
  fun O O' hO ↦ by
    beta_reduce
    split_ifs with h2 h3
    exacts [le_rfl, (h3 (hO h2)).elim, zero_le_one, le_rfl]

open scoped Classical in
/-- **The variance of a function of the clusters of `b`.** Let `f` be increasing with values in
`[0, 1]`, and let it depend only on the open elements of `D` in the clusters of `b`. Then its
variance is at most the sum over `e ∈ D` of the probability that a vertex of `e` is joined to `b`,
times the covariance of `f` and `1{e ∈ O}`. -/
theorem variance_le_explore {μ : Finset E → ℝ} (H : IsMonotoneWeight μ) {f : Finset E → ℝ}
    (hf : Monotone f) (h0 : ∀ O, 0 ≤ f O) (h1 : ∀ O, f O ≤ 1)
    (hfb : ∀ O O', cluster S (O ∩ D) b = cluster S (O' ∩ D) b → f O = f O') :
    cov μ f f ≤ ∑ e ∈ D, mean μ (fun O ↦ if ∃ v ∈ S e, Reach S O b v then 1 else 0) *
      cov μ f fun O ↦ if e ∈ O then 1 else 0 := by
  refine (variance_le H hf h0 h1 (explore S b D) (isFresh_exploreFrom _ _ _)
    (determines_explore hfb)).trans ?_
  have h2 : ∀ e ∉ D, (explore S b D).revealment μ e = 0 := fun e he ↦ by
    rw [revealment, ← cond_empty]
    refine (cond_congr H.pos fun O _ ↦ ite_eq_right fun h ↦ he (asks_explore h).1).trans
      (cond_const H.pos (subset_refl ∅) 0)
  rw [← sum_subset (subset_univ D) fun e _ he ↦ by rw [h2 e he, zero_mul]]
  refine sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right ?_ (cov_nonneg H hf (monotone_mem e))
  refine mean_mono H.pos fun O ↦ ?_
  split_ifs with h3 h4
  exacts [le_rfl, (h4 (asks_explore h3).2).elim, zero_le_one, le_rfl]

open scoped Classical in
/-- **The mean over several starting sets.** If `f` depends only on the clusters of `b k` in `D` for
each `k ∈ K`, and the probabilities that a vertex of `e` is joined to `b k` have for every `e ∈ D`
at most the sum `M` over `k`, then `|K| Var(f) ≤ M Σ_{e ∈ D} Cov(f, 1{e ∈ O})`. -/
theorem card_mul_variance_le {μ : Finset E → ℝ} (H : IsMonotoneWeight μ) {f : Finset E → ℝ}
    (hf : Monotone f) (h0 : ∀ O, 0 ≤ f O) (h1 : ∀ O, f O ≤ 1) {ι : Type*} (K : Finset ι)
    (b : ι → Finset V) {M : ℝ}
    (hfb : ∀ k ∈ K, ∀ O O', cluster S (O ∩ D) (b k) = cluster S (O' ∩ D) (b k) → f O = f O')
    (hM : ∀ e ∈ D, ∑ k ∈ K, mean μ (fun O ↦ if ∃ v ∈ S e, Reach S O (b k) v then 1 else 0) ≤ M) :
    K.card * cov μ f f ≤ M * ∑ e ∈ D, cov μ f fun O ↦ if e ∈ O then 1 else 0 := by
  have h2 := sum_le_sum fun k hk ↦ variance_le_explore H hf h0 h1 (hfb k hk)
  rw [sum_const, nsmul_eq_mul, sum_comm] at h2
  refine h2.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun e he ↦ ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hM e he) (cov_nonneg H hf (monotone_mem e))

end LGT.DecisionTree

end
