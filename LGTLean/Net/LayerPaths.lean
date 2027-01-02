/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ChainCount
import LGTLean.Net.SurfaceLayers

/-!
# Paths with few good cells, and sums over them

* `LGT.ChainCount.exists_path_of_within`: a cell in the slab `N` or later that is reached with at
  most `k` good cells (`LGT.Surface.Within`) gives a path of `N + 1` different cells from the first
  slab, each a neighbour of the next one, with at most `k + 1` good cells.
* `LGT.ChainCount.sum_paths_le`: **the weight of the configurations with such a path.** For each
  cell that is not good let there be a bad site near it, and let each site be near to at most `μ`
  cells. If for each set `A` of sites the configurations in which all sites of `A` are bad have at
  most the weight `Z v ^ (μ #A)`, `v ≤ 1`, then the configurations with a path that begins in `I₀`
  have at most the weight `#I₀ D (Δ D) ^ N Z v ^ (N - k)`, where `Δ` bounds the number of the
  neighbours of a cell and `D - 1` that of the sites near a cell.
-/

open Finset

namespace LGT.ChainCount

open Surface

section Path

variable {P : Type*} {n : ℕ} {near : P → P → Prop} {good : P × Fin (n + 1) → Prop}

/-- The graph of the neighbours. -/
def cellGraph (near : P → P → Prop) (hs : ∀ p q, near p q → near q p) (n : ℕ) :
    SimpleGraph (P × Fin (n + 1)) where
  Adj a b := a ≠ b ∧ Adj near a b
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm hs⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

open scoped Classical in
/-- **A path with few good cells.** -/
theorem exists_path_of_within (hs : ∀ p q, near p q → near q p) {k : ℕ} {c : P × Fin (n + 1)}
    (h : Within near good k c) {N : ℕ} (hN : N ≤ c.2) :
    ∃ γ : Fin (N + 1) → P × Fin (n + 1), ((γ 0).2 : ℕ) = 0 ∧ Function.Injective γ ∧
      (∀ i : Fin N, Adj near (γ i.castSucc) (γ i.succ)) ∧ #{i | good (γ i)} ≤ k + 1 := by
  have key : ∃ (p : P) (w : (cellGraph near hs n).Walk (p, 0) c),
      #(w.support.toFinset.filter good) ≤ k + 1 := by
    clear hN
    induction h with
    | start k p =>
      refine ⟨p, .nil, (card_filter_le _ _).trans ?_⟩
      simp
    | @step k a b _ hab hb ih =>
      obtain ⟨p, w, hw⟩ := ih
      by_cases hne : a = b
      · exact hne ▸ ⟨p, w, hw⟩
      · have hadj : (cellGraph near hs n).Adj a b := ⟨hne, hab⟩
        refine ⟨p, w.concat hadj, le_trans (card_le_card fun x hx ↦ ?_) hw⟩
        obtain ⟨h1, h2⟩ := mem_filter.1 hx
        refine mem_filter.2 ⟨?_, h2⟩
        rw [SimpleGraph.Walk.support_concat, List.toFinset_append,
          mem_union] at h1
        refine h1.resolve_right fun h3 ↦ hb ?_
        have h4 : x = b := by simpa using h3
        exact h4 ▸ h2
    | @pass k a b _ hab ih =>
      obtain ⟨p, w, hw⟩ := ih
      by_cases hne : a = b
      · exact hne ▸ ⟨p, w, hw.trans (Nat.le_succ _)⟩
      · have hadj : (cellGraph near hs n).Adj a b := ⟨hne, hab⟩
        refine ⟨p, w.concat hadj, le_trans (card_le_card (t := insert b
          (w.support.toFinset.filter good)) fun x hx ↦ ?_)
            ((card_insert_le _ _).trans (Nat.succ_le_succ hw))⟩
        obtain ⟨h1, h2⟩ := mem_filter.1 hx
        rw [SimpleGraph.Walk.support_concat, List.toFinset_append,
          mem_union] at h1
        rcases h1 with h1 | h1
        · exact mem_insert_of_mem (mem_filter.2 ⟨h1, h2⟩)
        · have h4 : x = b := by simpa using h1
          exact h4 ▸ mem_insert_self _ _
  obtain ⟨p, w, hw⟩ := key
  set q := w.toPath with hq
  have h2 : ∀ {a b : P × Fin (n + 1)} (w : (cellGraph near hs n).Walk a b),
      (b.2 : ℕ) ≤ a.2 + w.length := fun w ↦ by
    induction w with
    | nil => simp
    | cons hadj w ih =>
      have h3 := hadj.2.2.2
      rw [SimpleGraph.Walk.length_cons]
      omega
  have h3 : N ≤ q.val.length := by
    have h4 := h2 q.val
    simp only [Fin.val_zero, zero_add] at h4
    omega
  have hinj : Function.Injective fun i : Fin (N + 1) ↦ q.val.getVert i := fun i j hij ↦
    Fin.ext (q.property.getVert_injOn (show (i : ℕ) ≤ q.val.length by omega)
      (show (j : ℕ) ≤ q.val.length by omega) hij)
  refine ⟨fun i ↦ q.val.getVert i, by simp, hinj,
    fun i ↦ (q.val.adj_getVert_succ (i := i) (by omega)).2, le_trans ?_ hw⟩
  refine card_le_card_of_injOn (fun i : Fin (N + 1) ↦ q.val.getVert i) (fun i hi ↦ ?_)
    hinj.injOn
  refine mem_coe.2 (mem_filter.2 ⟨List.mem_toFinset.2 (w.support_toPath_subset_support
    (q.val.getVert_mem_support i)), (mem_filter.1 (mem_coe.1 hi)).2⟩)

end Path

section Sum

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {R : I → I → Prop}
  {Near : I → J → Prop} {Δ D μ : ℕ}

open scoped Classical in
/-- **The weight of the configurations with a path with few good cells.** -/
theorem sum_paths_le {Ω : Type*} [Fintype Ω] {W : Ω → ℝ} (hW : ∀ ω, 0 ≤ W ω)
    {bad : Ω → J → Prop} {good : Ω → I → Prop} (hgood : ∀ ω i, ¬ good ω i → ∃ j, Near i j ∧ bad ω j)
    {Z v : ℝ} (hZ : 0 ≤ Z) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hbad : ∀ A : Finset J, (∑ ω, if ∀ j ∈ A, bad ω j then W ω else 0) ≤ Z * v ^ (μ * #A))
    (hΔ : ∀ i, #{j | R i j} ≤ Δ) (hD : ∀ i, #{j | Near i j} + 1 ≤ D) (hμ : ∀ j, #{i | Near i j} ≤ μ)
    (I₀ : Finset I) (N k : ℕ) :
    (∑ ω, if ∃ γ : Fin (N + 1) → I, γ 0 ∈ I₀ ∧ Function.Injective γ ∧
        (∀ i : Fin N, R (γ i.castSucc) (γ i.succ)) ∧ #{i | good ω (γ i)} ≤ k + 1 then W ω else 0) ≤
      (#I₀ * D : ℕ) * ((Δ * D : ℕ) : ℝ) ^ N * (Z * v ^ (N - k)) := by
  -- a path together with a site near each cell, or none
  let R' : I × Option J → I × Option J → Prop := fun a b ↦ R a.1 b.1 ∧ ∀ j ∈ b.2, Near b.1 j
  have hO : ∀ i, #{o : Option J | ∀ j ∈ o, Near i j} ≤ D := fun i ↦ by
    refine le_trans ?_ (hD i)
    have h1 : ({o : Option J | ∀ j ∈ o, Near i j} : Finset (Option J)) ⊆
        insertNone (univ.filter fun j ↦ Near i j) := fun o ho ↦ by
      rw [mem_insertNone]
      exact fun j hj ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 ho).2 j hj⟩
    exact (card_le_card h1).trans (card_insertNone _).le
  have hR' : ∀ a, #{b | R' a b} ≤ Δ * D := fun a ↦ by
    have h1 : ({b | R' a b} : Finset (I × Option J)) ⊆ (univ.filter fun i ↦ R a.1 i).biUnion
        fun i ↦ (univ.filter fun o : Option J ↦ ∀ j ∈ o, Near i j).image fun o ↦ (i, o) :=
      fun b hb ↦ by
        obtain ⟨-, h2, h3⟩ := mem_filter.1 hb
        exact mem_biUnion.2 ⟨b.1, mem_filter.2 ⟨mem_univ _, h2⟩,
          mem_image.2 ⟨b.2, mem_filter.2 ⟨mem_univ _, h3⟩, rfl⟩⟩
    refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ D fun i _ ↦
      card_image_le.trans (hO i)).trans (Nat.mul_le_mul_right _ (hΔ _)))
  let I₁ : Finset (I × Option J) := I₀.biUnion fun i ↦
    (univ.filter fun o : Option J ↦ ∀ j ∈ o, Near i j).image fun o ↦ (i, o)
  have hI₁ : #I₁ ≤ #I₀ * D := card_biUnion_le_card_mul _ _ D fun i _ ↦ card_image_le.trans (hO i)
  let S := univ.filter fun γ : Fin (N + 1) → I × Option J ↦
    γ 0 ∈ I₁ ∧ ∀ i : Fin N, R' (γ i.castSucc) (γ i.succ)
  let sites : (Fin (N + 1) → I × Option J) → Finset J := fun γ ↦ univ.filter fun j ↦
    ∃ i, j ∈ (γ i).2
  let S' := S.filter fun γ ↦ N - k ≤ μ * #(sites γ)
  calc _ ≤ ∑ ω, ∑ γ ∈ S', if ∀ j ∈ sites γ, bad ω j then W ω else 0 := by
        refine sum_le_sum fun ω _ ↦ ?_
        have h0 : ∀ γ ∈ S', 0 ≤ if ∀ j ∈ sites γ, bad ω j then W ω else 0 := fun γ _ ↦ by
          split_ifs
          exacts [hW ω, le_rfl]
        split_ifs with h
        swap
        · exact sum_nonneg h0
        obtain ⟨γ, h1, h2, h3, h4⟩ := h
        -- the chosen sites
        have h5 : ∀ i, ∃ o : Option J, (∀ j ∈ o, Near i j ∧ bad ω j) ∧ (¬ good ω i → o.isSome) :=
          fun i ↦ by
            by_cases hi : good ω i
            · exact ⟨none, by simp, fun h ↦ (h hi).elim⟩
            · obtain ⟨j, hj⟩ := hgood ω i hi
              exact ⟨some j, by simpa using hj, fun _ ↦ rfl⟩
        choose o ho1 ho2 using h5
        let γ' : Fin (N + 1) → I × Option J := fun i ↦ (γ i, o (γ i))
        have h6 : γ' ∈ S := by
          refine mem_filter.2 ⟨mem_univ _, mem_biUnion.2 ⟨γ 0, h1, mem_image.2 ⟨o (γ 0),
            mem_filter.2 ⟨mem_univ _, fun j hj ↦ (ho1 _ j hj).1⟩, rfl⟩⟩, fun i ↦ ⟨h3 i,
              fun j hj ↦ (ho1 _ j hj).1⟩⟩
        have h7 : N - k ≤ μ * #(sites γ') := by
          have h8 : #(univ.filter fun i : Fin (N + 1) ↦ ¬ good ω (γ i)) ≤ μ * #(sites γ') := by
            rw [mul_comm]
            have h9 : (univ.filter fun i : Fin (N + 1) ↦ ¬ good ω (γ i)).image γ ⊆
                (sites γ').biUnion fun j ↦ univ.filter fun i ↦ Near i j := fun c hc ↦ by
              obtain ⟨i, hi, rfl⟩ := mem_image.1 hc
              obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (ho2 _ (mem_filter.1 hi).2)
              exact mem_biUnion.2 ⟨j, mem_filter.2 ⟨mem_univ _, i, hj⟩,
                mem_filter.2 ⟨mem_univ _, (ho1 _ j hj).1⟩⟩
            rw [← card_image_of_injective _ h2]
            exact (card_le_card h9).trans (card_biUnion_le_card_mul _ _ μ fun j _ ↦ hμ j)
          have h10 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (N + 1))))
            fun i ↦ good ω (γ i)
          rw [card_univ, Fintype.card_fin] at h10
          omega
        have h11 : ∀ j ∈ sites γ', bad ω j := fun j hj ↦ by
          obtain ⟨i, hi⟩ := (mem_filter.1 hj).2
          exact (ho1 _ j hi).2
        refine le_trans (le_of_eq ?_) (single_le_sum h0 (mem_filter.2 ⟨h6, h7⟩))
        rw [ite_eq_left h11]
    _ = ∑ γ ∈ S', ∑ ω, if ∀ j ∈ sites γ, bad ω j then W ω else 0 := sum_comm
    _ ≤ ∑ γ ∈ S', Z * v ^ (N - k) := sum_le_sum fun γ hγ ↦ (hbad _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hv hv1 (mem_filter.1 hγ).2) hZ)
    _ = #S' * (Z * v ^ (N - k)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hZ (pow_nonneg hv _))
        have h2 : #S ≤ #I₁ * (Δ * D) ^ N := by
          convert card_related_le (R := R') (Δ := Δ * D) (fun a ↦ by convert hR' a) I₁ N
        have h1 := (card_filter_le S fun γ ↦ N - k ≤ μ * #(sites γ)).trans
          (h2.trans (Nat.mul_le_mul_right _ hI₁))
        exact_mod_cast h1

end Sum

end LGT.ChainCount
