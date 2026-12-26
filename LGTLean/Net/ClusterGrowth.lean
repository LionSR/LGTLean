/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpinClusters
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Exponential moments of clusters of independent links

A finite graph with independent edges, the edge `e` open with the probability `p e`. The cluster of
a set `U` of vertices is explored edge by edge. If a function `h v f`, for a vertex `v` that is
reached through the edge `f`, satisfies

`w v * ∏_{e ≠ f at v} (1 - p e + p e * u e * h (other end of e) e) ≤ h v f`,

then the mean of `∏ w` over the vertices and `∏ u` over the open edges of the cluster of `U` is at
most the product of `w` over `U` and of `1 - p e + p e * u e * h (other end) e` over the edges at
`U`.

* `LGT.ClusterGrowth.sum_growth_le`: this bound.

The edge `f` through which a vertex is reached is not counted again. So the bound also applies to
edges that are open with a probability near one, if these form paths.

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset LGT.SpinClusters

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

namespace ClusterGrowth

open Relation

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (s t : E → V)

/-- Two vertices are joined by an edge in `O`. -/
def Step (O : Finset E) (x y : V) : Prop := ∃ e ∈ O, s e = x ∧ t e = y ∨ s e = y ∧ t e = x

open scoped Classical in
/-- The vertices that are connected with `U` by the edges in `O`. -/
def cluster (U : Finset V) (O : Finset E) : Finset V :=
  {x | ∃ y ∈ U, ReflTransGen (Step s t O) y x}

variable {s t}

theorem mem_cluster {U : Finset V} {O : Finset E} {x : V} :
    x ∈ cluster s t U O ↔ ∃ y ∈ U, ReflTransGen (Step s t O) y x := by simp [cluster]

theorem subset_cluster (U : Finset V) (O : Finset E) : U ⊆ cluster s t U O := fun x hx ↦
  mem_cluster.2 ⟨x, hx, .refl⟩

theorem mem_cluster_of_step {U : Finset V} {O : Finset E} {x y : V} (hx : x ∈ cluster s t U O)
    (h : Step s t O x y) : y ∈ cluster s t U O := by
  obtain ⟨z, hz, h1⟩ := mem_cluster.1 hx
  exact mem_cluster.2 ⟨z, hz, h1.tail h⟩

/-- A set that contains `U` and is closed under steps contains the cluster. -/
theorem cluster_subset {U : Finset V} {O : Finset E} {A : Finset V} (hU : U ⊆ A)
    (hA : ∀ x ∈ A, ∀ y, Step s t O x y → y ∈ A) : cluster s t U O ⊆ A := fun x hx ↦ by
  obtain ⟨y, hy, h⟩ := mem_cluster.1 hx
  induction h with
  | refl => exact hU hy
  | tail _ h ih => exact hA _ (ih (mem_cluster.2 ⟨y, hy, by assumption⟩)) _ h

theorem Step.mono {O O' : Finset E} (h : O ⊆ O') {x y : V} (hx : Step s t O x y) :
    Step s t O' x y := by
  obtain ⟨e, he, h1⟩ := hx
  exact ⟨e, h he, h1⟩

/-- An open edge from `U` to `v` adds `v`. -/
theorem cluster_insert {U : Finset V} {O : Finset E} {f : E} {x v : V} (hx : x ∈ U)
    (hf : s f = x ∧ t f = v ∨ s f = v ∧ t f = x) :
    cluster s t U (insert f O) = cluster s t (insert v U) O := by
  refine Subset.antisymm (cluster_subset ((subset_insert _ _).trans (subset_cluster _ _)) ?_)
    (cluster_subset (insert_subset ?_ (subset_cluster _ _)) fun y hy z h ↦
      mem_cluster_of_step hy (h.mono (subset_insert _ _)))
  · rintro y hy z ⟨e, he, h⟩
    rcases mem_insert.1 he with rfl | he
    · have h1 : x ∈ cluster s t (insert v U) O := subset_cluster _ _ (mem_insert_of_mem hx)
      have h2 : v ∈ cluster s t (insert v U) O := subset_cluster _ _ (mem_insert_self _ _)
      rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with ⟨h, rfl⟩ | ⟨rfl, h⟩ <;> assumption
    · exact mem_cluster_of_step hy ⟨e, he, h⟩
  · exact mem_cluster_of_step (subset_cluster _ _ hx) ⟨f, mem_insert_self _ _, hf⟩

variable (s t) in
open scoped Classical in
/-- The weight of a cluster: a factor for each vertex and for each open edge. -/
def growth (w : V → ℝ) (u : E → ℝ) (U : Finset V) (O : Finset E) : ℝ :=
  (∏ x ∈ cluster s t U O, w x) *
    ∏ e ∈ O with s e ∈ cluster s t U O ∨ t e ∈ cluster s t U O, u e

variable {w : V → ℝ} {u : E → ℝ}

theorem growth_insert {U : Finset V} {O : Finset E} {f : E} {x v : V} (hfO : f ∉ O) (hx : x ∈ U)
    (hf : s f = x ∧ t f = v ∨ s f = v ∧ t f = x) :
    growth s t w u U (insert f O) = u f * growth s t w u (insert v U) O := by
  have h1 : s f ∈ cluster s t (insert v U) O ∨ t f ∈ cluster s t (insert v U) O := by
    have h1 := subset_cluster (s := s) (t := t) (insert v U) O (mem_insert_of_mem hx)
    rcases hf with ⟨rfl, -⟩ | ⟨-, rfl⟩
    exacts [.inl h1, .inr h1]
  rw [growth, growth, cluster_insert hx hf, filter_insert, ite_eq_left h1,
    prod_insert (fun h ↦ hfO (mem_filter.1 h).1)]
  ring

theorem growth_of_isolated {U : Finset V} {O : Finset E} (h : ∀ e ∈ O, s e ∉ U ∧ t e ∉ U) :
    growth s t w u U O = ∏ x ∈ U, w x := by
  have h1 : cluster s t U O = U := by
    refine Subset.antisymm (cluster_subset subset_rfl ?_) (subset_cluster _ _)
    rintro x hx y ⟨e, he, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩
    exacts [((h e he).1 hx).elim, ((h e he).2 hx).elim]
  rw [growth, h1, filter_eq_empty_iff.2 fun {e} he g ↦ g.elim (h e he).1 (h e he).2, prod_empty,
    mul_one]

/-! ### The exploration -/

variable (s t) in
/-- The mean of the weight for the edges in `R`. -/
def meanOn (p : E → ℝ) (w : V → ℝ) (u : E → ℝ) (U : Finset V) (R : Finset E) : ℝ :=
  ∑ O ∈ R.powerset, (∏ e ∈ R, if e ∈ O then p e else 1 - p e) * growth s t w u U O

variable {p : E → ℝ}

/-- **One edge is explored.** -/
theorem meanOn_insert {U : Finset V} {R : Finset E} {f : E} {x v : V} (hfR : f ∉ R) (hx : x ∈ U)
    (hf : s f = x ∧ t f = v ∨ s f = v ∧ t f = x) :
    meanOn s t p w u U (insert f R) =
      (1 - p f) * meanOn s t p w u U R + p f * u f * meanOn s t p w u (insert v U) R := by
  rw [meanOn, sum_powerset_insert hfR, meanOn, meanOn, mul_sum, mul_sum]
  refine congrArg₂ _ (sum_congr rfl fun O hO ↦ ?_) (sum_congr rfl fun O hO ↦ ?_)
  · have h1 : f ∉ O := fun h ↦ hfR (mem_powerset.1 hO h)
    rw [prod_insert hfR, ite_eq_right h1, mul_assoc]
  · have h1 : f ∉ O := fun h ↦ hfR (mem_powerset.1 hO h)
    have h2 : (∏ e ∈ R, if e ∈ insert f O then p e else 1 - p e) =
        ∏ e ∈ R, if e ∈ O then p e else 1 - p e := prod_congr rfl fun e he ↦
      if_congr ⟨fun h ↦ (mem_insert.1 h).resolve_left fun g ↦ hfR (g ▸ he), mem_insert_of_mem⟩
        rfl rfl
    rw [prod_insert hfR, ite_eq_left (mem_insert_self _ _), growth_insert h1 hx hf, h2]
    ring

variable (s t) in
/-- The factor of an edge that is not explored, if the vertices in `U` are explored. -/
def edgeFactor (p : E → ℝ) (u : E → ℝ) (h : V → E → ℝ) (U : Finset V) (e : E) : ℝ :=
  if s e ∈ U then (if t e ∈ U then 1 - p e + p e * u e else 1 - p e + p e * u e * h (t e) e)
  else if t e ∈ U then 1 - p e + p e * u e * h (s e) e else 1

variable {h : V → E → ℝ}

section

variable (hp : ∀ e, 0 ≤ p e) (hu : ∀ e, 1 ≤ u e) (hh : ∀ v e, 1 ≤ h v e)
include hp hu hh

theorem one_le_mix (e : E) (v : V) :
    1 ≤ 1 - p e + p e * u e ∧ 1 - p e + p e * u e ≤ 1 - p e + p e * u e * h v e := by
  have h1 := mul_le_mul_of_nonneg_left (hu e) (hp e)
  have h2 := mul_le_mul_of_nonneg_left (hh v e) ((hp e).trans ((mul_one _).symm.trans_le h1))
  constructor <;> linarith

theorem one_le_edgeFactor (U : Finset V) (e : E) : 1 ≤ edgeFactor s t p u h U e := by
  have h1 := one_le_mix hp hu hh e
  unfold edgeFactor
  split_ifs
  exacts [(h1 (t e)).1, (h1 (t e)).1.trans (h1 _).2, (h1 (t e)).1.trans (h1 _).2, le_rfl]

/-- A new vertex. -/
theorem edgeFactor_insert_le (hst : ∀ e, s e ≠ t e) {U : Finset V} {v : V} (hv : v ∉ U) (e : E) :
    edgeFactor s t p u h (insert v U) e ≤
      edgeFactor s t p u h U e * edgeFactor s t p u h {v} e := by
  have h1 := one_le_mix hp hu hh e
  have h2 := fun x ↦ (h1 x).1.trans (h1 x).2
  by_cases hs : s e = v
  · have ht : t e ≠ v := fun g ↦ hst e (hs.trans g.symm)
    by_cases htU : t e ∈ U
    · simp only [edgeFactor, mem_insert, mem_singleton, hs, ht, hv, htU, true_or, or_true, ite_true,
        ite_false]
      exact (h1 (t e)).2.trans (le_mul_of_one_le_left (zero_le_one.trans (h2 _)) (h2 _))
    · simp only [edgeFactor, mem_insert, mem_singleton, hs, ht, hv, htU, or_false,
        ite_true, ite_false, one_mul, le_refl]
  · by_cases ht : t e = v
    · by_cases hsU : s e ∈ U
      · simp only [edgeFactor, mem_insert, mem_singleton, hs, ht, hv, hsU, true_or, or_true,
          ite_true, ite_false]
        exact (h1 (s e)).2.trans (le_mul_of_one_le_left (zero_le_one.trans (h2 _)) (h2 _))
      · simp only [edgeFactor, mem_insert, mem_singleton, hs, ht, hv, hsU, or_false,
          ite_true, ite_false, one_mul, le_refl]
    · simp only [edgeFactor, mem_insert, mem_singleton, hs, ht, false_or, ite_false, mul_one,
        le_refl]

/-- **The bound for the exploration.** -/
theorem meanOn_le (hp1 : ∀ e, p e ≤ 1) (hw : ∀ v, 1 ≤ w v) (hst : ∀ e, s e ≠ t e)
    (hhw : ∀ v f, s f = v ∨ t f = v →
      w v * ∏ e ∈ univ.erase f, edgeFactor s t p u h {v} e ≤ h v f) (R : Finset E) :
    ∀ U : Finset V, meanOn s t p w u U R ≤
      (∏ x ∈ U, w x) * ∏ e ∈ R, edgeFactor s t p u h U e := by
  induction R using Finset.strongInduction with
  | H R ih =>
    intro U
    have hF := one_le_edgeFactor (s := s) (t := t) hp hu hh
    have hw0 : ∀ U : Finset V, 0 ≤ ∏ x ∈ U, w x := fun U ↦
      prod_nonneg fun x _ ↦ zero_le_one.trans (hw x)
    by_cases hR : ∀ e ∈ R, s e ∉ U ∧ t e ∉ U
    · have h1 : meanOn s t p w u U R = ∏ x ∈ U, w x := by
        rw [meanOn, sum_congr rfl fun O hO ↦ by
          rw [growth_of_isolated fun e he ↦ hR e (mem_powerset.1 hO he)], ← sum_mul]
        have h2 := prod_add p (fun e ↦ 1 - p e) R
        simp only [add_sub_cancel, prod_const_one] at h2
        have h3 : ∑ O ∈ R.powerset, ∏ e ∈ R, (if e ∈ O then p e else 1 - p e) = 1 := by
          refine Eq.trans ?_ h2.symm
          refine sum_congr rfl fun O hO ↦ ?_
          rw [prod_ite, filter_mem_eq_inter, inter_eq_right.2 (mem_powerset.1 hO),
            filter_notMem_eq_sdiff]
        rw [h3, one_mul]
      rw [h1]
      exact le_mul_of_one_le_right (hw0 U) (one_le_prod₀ fun e _ ↦ hF U e)
    · push Not at hR
      obtain ⟨f, hfR, hf⟩ := hR
      -- the explored end `x` and the other end `v`
      obtain ⟨x, v, hx, hxv⟩ : ∃ x v, x ∈ U ∧ (s f = x ∧ t f = v ∨ s f = v ∧ t f = x) := by
        by_cases hs : s f ∈ U
        · exact ⟨_, _, hs, .inl ⟨rfl, rfl⟩⟩
        · exact ⟨_, _, hf hs, .inr ⟨rfl, rfl⟩⟩
      set R' := R.erase f with hR'
      have hfR' : f ∉ R' := notMem_erase f R
      have hRi : insert f R' = R := insert_erase hfR
      have hss : R' ⊂ R := erase_ssubset hfR
      rw [← hRi, meanOn_insert hfR' hx hxv, prod_insert hfR']
      have ih1 := ih R' hss U
      have ih2 := ih R' hss (insert v U)
      set A := (∏ x ∈ U, w x) * ∏ e ∈ R', edgeFactor s t p u h U e with hA
      have hA0 : 0 ≤ A := mul_nonneg (hw0 U) (prod_nonneg fun e _ ↦ zero_le_one.trans (hF U e))
      have hpu : 0 ≤ p f * u f := mul_nonneg (hp f) (zero_le_one.trans (hu f))
      have key : meanOn s t p w u (insert v U) R' * (p f * u f) + (1 - p f) * A ≤
          edgeFactor s t p u h U f * A := by
        by_cases hv : v ∈ U
        · rw [insert_eq_of_mem hv] at ih2 ⊢
          have h1 : edgeFactor s t p u h U f = 1 - p f + p f * u f := by
            rcases hxv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              rw [edgeFactor, h1, h2, ite_eq_left ‹_›, ite_eq_left ‹_›]
          rw [h1]
          have := mul_le_mul_of_nonneg_right ih1 hpu
          linarith
        · have h1 : edgeFactor s t p u h U f = 1 - p f + p f * u f * h v f := by
            rcases hxv with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [edgeFactor, h1, h2, ite_eq_left hx, ite_eq_right hv]
            · rw [edgeFactor, h1, h2, ite_eq_right hv, ite_eq_left hx]
          have h2 : (∏ x ∈ insert v U, w x) * ∏ e ∈ R', edgeFactor s t p u h (insert v U) e ≤
              A * h v f := by
            have h3 : ∏ e ∈ R', edgeFactor s t p u h (insert v U) e ≤
                (∏ e ∈ R', edgeFactor s t p u h U e) *
                  ∏ e ∈ univ.erase f, edgeFactor s t p u h {v} e := by
              refine (prod_le_prod₀ (fun e _ ↦ zero_le_one.trans (hF _ e)) fun e _ ↦
                edgeFactor_insert_le hp hu hh hst hv e).trans ?_
              rw [prod_mul_distrib]
              refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun e _ ↦ zero_le_one.trans (hF U e))
              exact prod_le_prod_of_subset_of_one_le₀ (erase_subset_erase f (subset_univ R))
                (fun e _ ↦ zero_le_one.trans (hF _ e)) fun e _ _ ↦ hF _ e
            have h4 := hhw v f (by rcases hxv with ⟨-, h⟩ | ⟨h, -⟩; exacts [.inr h, .inl h])
            rw [prod_insert hv]
            calc _ ≤ w v * (∏ x ∈ U, w x) * ((∏ e ∈ R', edgeFactor s t p u h U e) *
                  ∏ e ∈ univ.erase f, edgeFactor s t p u h {v} e) :=
                  mul_le_mul_of_nonneg_left h3 (mul_nonneg (zero_le_one.trans (hw v)) (hw0 U))
              _ = A * (w v * ∏ e ∈ univ.erase f, edgeFactor s t p u h {v} e) := by
                  rw [hA]; ring
              _ ≤ _ := mul_le_mul_of_nonneg_left h4 hA0
          rw [h1]
          have := mul_le_mul_of_nonneg_right (ih2.trans h2) hpu
          linarith
      have h1 := mul_le_mul_of_nonneg_left ih1 (sub_nonneg.2 (hp1 f))
      calc _ ≤ meanOn s t p w u (insert v U) R' * (p f * u f) + (1 - p f) * A := by linarith
        _ ≤ _ := key
        _ = _ := by rw [hA]; ring

/-- **The exponential moments of a cluster of independent edges.** -/
theorem sum_growth_le (hp1 : ∀ e, p e ≤ 1) (hw : ∀ v, 1 ≤ w v) (hst : ∀ e, s e ≠ t e)
    (hhw : ∀ v f, s f = v ∨ t f = v →
      w v * ∏ e ∈ univ.erase f, edgeFactor s t p u h {v} e ≤ h v f) (U : Finset V) :
    ∑ O, bernoulli p O * growth s t w u U O ≤
      (∏ x ∈ U, w x) * ∏ e, edgeFactor s t p u h U e := by
  have h1 := meanOn_le hp hu hh hp1 hw hst hhw univ U
  rwa [meanOn, powerset_univ] at h1

end

/-- The probabilities have the sum one. -/
theorem sum_bernoulli (p : E → ℝ) : ∑ O, bernoulli p O = 1 := by
  have h1 := prod_add p (fun e ↦ 1 - p e) univ
  simp only [add_sub_cancel, prod_const_one, powerset_univ] at h1
  rw [h1]
  exact sum_congr rfl fun O _ ↦ bernoulli_eq p O

end ClusterGrowth

end LGT
