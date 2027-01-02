/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SeparatingSurface
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Pi

/-!
# Chains of improbable sites

Let `I` be a finite set of sites with a relation `R` such that each site has at most `Δ` related
ones. A *chain* with `N` steps (`LGT.ChainCount.IsChain`) is a sequence of `N + 1` different sites,
each related to the next one.

* `LGT.ChainCount.card_chains_le`: there are at most `#I₀ Δ ^ N` chains that begin in `I₀`.
* `LGT.ChainCount.sum_chains_le`: **if for each set `A` of sites the configurations in which all
  sites of `A` are bad have at most the weight `Z u ^ #A`, then those with a chain of bad sites with
  `N` steps that begins in `I₀` have at most the weight `#I₀ Δ ^ N Z u ^ (N + 1)`.**
* `LGT.ChainCount.exists_isChain_of_reflTransGen`: two sites that are connected by related bad sites
  are connected by a chain of bad sites, which has at least `N` steps if a height that changes by at
  most `κ` in a step differs by more than `κ (N - 1)` at the ends.
* `LGT.ChainCount.exists_isChain_of_below`: **if a cell in the slab `n` is below the surface**
  (`LGT.Surface.Below`), and for each cell that is not good there is a bad site near it, then there
  is a chain of bad sites that begins near the slab `1` or below it, with a number of steps that
  grows with `n`.
-/

open Finset

namespace LGT.ChainCount

variable {I : Type*} {R : I → I → Prop}

/-- **A chain**: different sites, each related to the next one. -/
def IsChain (R : I → I → Prop) {N : ℕ} (γ : Fin (N + 1) → I) : Prop :=
  Function.Injective γ ∧ ∀ k : Fin N, R (γ k.castSucc) (γ k.succ)

section Count

variable [Fintype I] [DecidableEq I] {Δ : ℕ}

open scoped Classical in
/-- The number of the sequences of related sites that begin in `I₀`. -/
theorem card_related_le (hΔ : ∀ i, #{j | R i j} ≤ Δ) (I₀ : Finset I) : ∀ N : ℕ,
    #{γ : Fin (N + 1) → I | γ 0 ∈ I₀ ∧ ∀ k : Fin N, R (γ k.castSucc) (γ k.succ)} ≤
      #I₀ * Δ ^ N := fun N ↦ by
  induction N with
  | zero =>
    rw [pow_zero, mul_one]
    refine card_le_card_of_injOn (fun γ ↦ γ 0) (fun γ hγ ↦ ?_) fun γ _ γ' _ h ↦ ?_
    · have h1 := mem_filter.1 (mem_coe.1 hγ)
      exact mem_coe.2 h1.2.1
    · funext k
      have h1 : k = 0 := Fin.ext (by omega)
      rw [h1]
      exact h
  | succ N ih =>
    set S := (univ.filter fun γ : Fin (N + 1) → I ↦
      γ 0 ∈ I₀ ∧ ∀ k : Fin N, R (γ k.castSucc) (γ k.succ)) with hS
    have h1 : #(S.sigma fun γ ↦ univ.filter fun j ↦ R (γ (Fin.last N)) j) ≤ #S * Δ := by
      rw [card_sigma]
      exact sum_le_card_nsmul _ _ _ fun γ _ ↦ hΔ _
    have h2 : #{γ : Fin (N + 1 + 1) → I | γ 0 ∈ I₀ ∧ ∀ k : Fin (N + 1),
        R (γ k.castSucc) (γ k.succ)} ≤
          #(S.sigma fun γ ↦ univ.filter fun j ↦ R (γ (Fin.last N)) j) := by
      refine card_le_card_of_injOn (fun γ ↦ ⟨fun k ↦ γ k.castSucc, γ (Fin.last _)⟩)
        (fun γ hγ ↦ ?_) fun γ _ γ' _ h ↦ ?_
      · obtain ⟨-, h3, h4⟩ := mem_filter.1 (mem_coe.1 hγ)
        refine mem_coe.2 (mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, h3, fun k ↦ h4 k.castSucc⟩,
          mem_filter.2 ⟨mem_univ _, h4 (Fin.last N)⟩⟩)
      · simp only [Sigma.mk.injEq, heq_eq_eq] at h
        funext k
        refine Fin.lastCases h.2 (fun k ↦ ?_) k
        exact congrFun h.1 k
    calc _ ≤ #S * Δ := h2.trans h1
      _ ≤ #I₀ * Δ ^ N * Δ := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ, mul_assoc]

open scoped Classical in
/-- **The number of the chains.** -/
theorem card_chains_le (hΔ : ∀ i, #{j | R i j} ≤ Δ) (I₀ : Finset I) (N : ℕ) :
    #{γ : Fin (N + 1) → I | γ 0 ∈ I₀ ∧ IsChain R γ} ≤ #I₀ * Δ ^ N :=
  (card_le_card fun γ hγ ↦ by
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hγ
    exact mem_filter.2 ⟨mem_univ _, h1, h2.2⟩).trans (card_related_le hΔ I₀ N)

open scoped Classical in
/-- **The weight of the configurations with a chain of bad sites.** -/
theorem sum_chains_le {Ω : Type*} [Fintype Ω] {W : Ω → ℝ} (hW : ∀ ω, 0 ≤ W ω)
    {bad : Ω → I → Prop} {Z u : ℝ} (hZ : 0 ≤ Z) (hu : 0 ≤ u)
    (hbad : ∀ A : Finset I, (∑ ω, if ∀ i ∈ A, bad ω i then W ω else 0) ≤ Z * u ^ #A)
    (hΔ : ∀ i, #{j | R i j} ≤ Δ) (I₀ : Finset I) (N : ℕ) :
    (∑ ω, if ∃ γ : Fin (N + 1) → I, γ 0 ∈ I₀ ∧ IsChain R γ ∧ ∀ k, bad ω (γ k) then W ω else 0) ≤
      #I₀ * (Δ : ℝ) ^ N * (Z * u ^ (N + 1)) := by
  set S := (univ.filter fun γ : Fin (N + 1) → I ↦ γ 0 ∈ I₀ ∧ IsChain R γ) with hS
  calc _ ≤ ∑ ω, ∑ γ ∈ S, if ∀ k, bad ω (γ k) then W ω else 0 := by
        refine sum_le_sum fun ω _ ↦ ?_
        have h0 : ∀ γ ∈ S, 0 ≤ if ∀ k, bad ω (γ k) then W ω else 0 := fun γ _ ↦ by
          split_ifs
          exacts [hW ω, le_rfl]
        split_ifs with h
        · obtain ⟨γ, h1, h2, h3⟩ := h
          refine le_trans (le_of_eq ?_) (single_le_sum h0 (mem_filter.2 ⟨mem_univ γ, h1, h2⟩))
          rw [ite_eq_left h3]
        · exact sum_nonneg h0
    _ = ∑ γ ∈ S, ∑ ω, if ∀ k, bad ω (γ k) then W ω else 0 := sum_comm
    _ ≤ ∑ γ ∈ S, Z * u ^ (N + 1) := by
        refine sum_le_sum fun γ hγ ↦ ?_
        have h1 := hbad (univ.image γ)
        rw [card_image_of_injective _ (mem_filter.1 hγ).2.2.1, card_univ, Fintype.card_fin] at h1
        simpa only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
          using h1
    _ = #S * (Z * u ^ (N + 1)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hZ (pow_nonneg hu _))
        exact_mod_cast card_chains_le hΔ I₀ N

end Count

/-! ### The existence of chains -/

/-- **A chain between two sites** that are connected by bad sites. -/
theorem exists_isChain_of_reflTransGen (hs : ∀ i j, R i j → R j i) {bad : I → Prop} {ht : I → ℕ}
    {κ : ℕ} (hht : ∀ i j, R i j → ht j ≤ ht i + κ) {i j : I} (hi : bad i)
    (h : Relation.ReflTransGen (fun i j ↦ bad i ∧ bad j ∧ (i = j ∨ R i j)) i j) {N : ℕ}
    (hN : ht i + κ * N ≤ ht j + κ - 1) (hκ : 0 < κ) :
    ∃ γ : Fin (N + 1) → I, γ 0 = i ∧ IsChain R γ ∧ ∀ k, bad (γ k) := by
  classical
  let H : SimpleGraph I :=
    { Adj := fun i j ↦ i ≠ j ∧ bad i ∧ bad j ∧ R i j
      symm := ⟨fun i j h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, hs _ _ h.2.2.2⟩⟩
      loopless := ⟨fun i h ↦ h.1 rfl⟩ }
  have h1 : H.Reachable i j := by
    clear hN
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail b c _ hbc ih =>
      by_cases hne : b = c
      · exact hne ▸ ih
      · exact ih.trans (SimpleGraph.Adj.reachable
          ⟨hne, hbc.1, hbc.2.1, hbc.2.2.resolve_left hne⟩)
  obtain ⟨p, hp⟩ := h1.exists_isPath
  have h2 : ∀ {a b : I} (p : H.Walk a b), ht b ≤ ht a + κ * p.length := fun p ↦ by
    induction p with
    | nil => simp
    | cons hadj p ih =>
      have h3 := hht _ _ hadj.2.2.2
      rw [SimpleGraph.Walk.length_cons, mul_add]
      omega
  have h3 : N ≤ p.length := by
    have h4 := h2 p
    by_contra! h5
    have h6 : κ * (p.length + 1) ≤ κ * N := Nat.mul_le_mul_left _ h5
    rw [mul_add] at h6
    omega
  refine ⟨fun k ↦ p.getVert k, p.getVert_zero, ⟨fun k k' hk ↦ ?_, fun k ↦ ?_⟩, fun k ↦ ?_⟩
  · exact Fin.ext (hp.getVert_injOn (show (k : ℕ) ≤ p.length by omega)
      (show (k' : ℕ) ≤ p.length by omega) hk)
  · exact (p.adj_getVert_succ (i := k) (by omega)).2.2.2
  · rcases Nat.eq_zero_or_pos k with h4 | h4
    · simp only [h4, p.getVert_zero]
      exact hi
    · have h5 := (p.adj_getVert_succ (i := k - 1) (by omega)).2.2.1
      rwa [Nat.sub_add_cancel h4] at h5

open Surface in
/-- **A chain of bad sites below the surface**, with a bad site `f b` for each cell `b` that is not
good. `ht` is the time of a site. -/
theorem exists_isChain_of_below {P : Type*} {n : ℕ} {near : P → P → Prop}
    {good : P × Fin (n + 1) → Prop} {c : P × Fin (n + 1)} (h : Below near good c)
    (hc : 1 ≤ (c.2 : ℕ)) (hs : ∀ i j, R i j → R j i) {bad : I → Prop} {f : P × Fin (n + 1) → I}
    (hf : ∀ b, ¬ good b → bad (f b))
    (hR : ∀ a b, ¬ good a → ¬ good b → Adj near a b → f a = f b ∨ R (f a) (f b)) {ht : I → ℕ}
    {κ h₀ : ℕ} (hκ : 0 < κ) (hht : ∀ i j, R i j → ht j ≤ ht i + κ)
    (h0 : ∀ b, ¬ good b → (b.2 : ℕ) ≤ 1 → ht (f b) ≤ h₀) {N : ℕ}
    (hN : h₀ + κ * N ≤ ht (f c) + κ - 1) :
    ∃ b, ¬ good b ∧ (b.2 : ℕ) ≤ 1 ∧
      ∃ γ : Fin (N + 1) → I, γ 0 = f b ∧ IsChain R γ ∧ ∀ k, bad (γ k) := by
  have key : ∀ c, Below near good c → 1 ≤ (c.2 : ℕ) → ¬ good c ∧ ∃ b, ¬ good b ∧ (b.2 : ℕ) ≤ 1 ∧
      Relation.ReflTransGen (fun i j ↦ bad i ∧ bad j ∧ (i = j ∨ R i j)) (f b) (f c) := by
    intro c h
    induction h with
    | start p => exact fun h1 ↦ absurd h1 (by simp)
    | @step a b _ hab hb ih =>
      intro _
      refine ⟨hb, ?_⟩
      by_cases h1 : 1 ≤ (a.2 : ℕ)
      · obtain ⟨h2, b₀, h3, h4, h5⟩ := ih h1
        exact ⟨b₀, h3, h4, h5.tail ⟨hf a h2, hf b hb, hR a b h2 hb hab⟩⟩
      · exact ⟨b, hb, by have := hab.2.2; omega, .refl⟩
  obtain ⟨-, b, h1, h2, h3⟩ := key c h hc
  have h4 := h0 b h1 h2
  obtain ⟨γ, h5, h6, h7⟩ := exists_isChain_of_reflTransGen hs hht (hf b h1) h3 (N := N)
    (by omega) hκ
  exact ⟨b, h1, h2, γ, h5, h6, h7⟩

end LGT.ChainCount
