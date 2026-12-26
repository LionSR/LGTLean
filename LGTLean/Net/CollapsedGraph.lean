/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.JoinedExcess

/-!
# Fixed spins as one vertex

An Ising model on `X` with the spins `+1` on `B` is an Ising model on the graph in which `B` is one
vertex `o` (`LGT.Ising.plusMean_eq_mean`): the mean of the spin at `x` is the correlation with `o`.
The map `π : X → W` collapses `B` to `o` and is a bijection from the other vertices to those of `W`
that are not `o`. The bonds of `W` are bonds of `X` by an embedding, and all other bonds of `X` have
no coupling.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.RandomCluster

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

variable {X W E P : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] [Fintype E]
  [DecidableEq E] [Fintype P] [DecidableEq P]

open scoped Classical in
/-- The sum of an even function of the spins is twice that over the spins with `σ_o = 1`. -/
theorem sum_even_eq (o : W) {g : (W → ℤˣ) → ℝ} (hg : ∀ s, g (-s) = g s) :
    ∑ s, g s = 2 * ∑ s with s ∈ plus {o}, g s := by
  have h1 : ∀ s : W → ℤˣ, g s = (if s ∈ plus {o} then g s else 0) +
      if -s ∈ plus {o} then g (-s) else 0 := fun s ↦ by
    have h2 : s ∈ plus {o} ↔ s o = 1 := by simp [mem_plus]
    have h3 : -s ∈ plus {o} ↔ s o = -1 := by
      simp only [mem_plus, mem_singleton, forall_eq, Pi.neg_apply]
      exact neg_eq_iff_eq_neg
    rw [hg]
    rcases Int.units_eq_one_or (s o) with h | h
    · rw [ite_eq_left (h2.2 h), ite_eq_right (fun h4 ↦ by
        rw [h3, h] at h4
        exact absurd h4 (by decide)), add_zero]
    · rw [ite_eq_right (fun h4 ↦ by
        rw [h2, h] at h4
        exact absurd h4 (by decide)), ite_eq_left (h3.2 h), zero_add]
  have h2 : ∑ s : W → ℤˣ, (if -s ∈ plus {o} then g (-s) else 0) =
      ∑ s, if s ∈ plus {o} then g s else 0 :=
    Equiv.sum_comp (Equiv.neg (W → ℤˣ)) fun s ↦ if s ∈ plus {o} then g s else 0
  rw [sum_congr rfl fun s _ ↦ h1 s, sum_add_distrib, h2, ← sum_filter, two_mul]

/-- **Fixed spins as one vertex.** -/
theorem plusMean_eq_mean {srcX dstX : E → X} {src dst : P → W} {π : X → W} {o : W} {j : P ↪ E}
    (hsrc : ∀ p, π (srcX (j p)) = src p) (hdst : ∀ p, π (dstX (j p)) = dst p)
    (hπ : ∀ x y, π x ≠ o → π x = π y → x = y) (hπs : ∀ w ≠ o, ∃ x, π x = w)
    {t' : E → ℝ} (ht' : ∀ e, (∀ p, j p ≠ e) → t' e = 0) {B : Finset X}
    (hB : ∀ x, x ∈ B ↔ π x = o) (x : X) :
    plusMean srcX dstX t' B x =
      mean src dst (t' ∘ j) fun s ↦ spin {π x} s * spin {o} s := by
  classical
  -- the weights
  have hw : ∀ s : W → ℤˣ, Ising.weight srcX dstX t' (s ∘ π) = Ising.weight src dst (t' ∘ j) s :=
    fun s ↦ by
      rw [weight_apply, weight_apply]
      have h1 : ∏ p, (1 + (t' ∘ j) p * bond src dst p s) =
          ∏ e ∈ univ.map j, (1 + t' e * bond srcX dstX e (s ∘ π)) := by
        rw [prod_map]
        refine prod_congr rfl fun p _ ↦ ?_
        rw [bond_apply, bond_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply,
          hsrc, hdst]
      rw [h1]
      refine (prod_subset (subset_univ _) fun e _ he ↦ ?_).symm
      rw [ht' e fun p hp ↦ he (mem_map.2 ⟨p, mem_univ p, hp⟩), zero_mul, add_zero]
  have hneg : ∀ s : W → ℤˣ, Ising.weight src dst (t' ∘ j) (-s) = Ising.weight src dst (t' ∘ j) s :=
    fun s ↦ by
      rw [weight_apply, weight_apply]
      refine prod_congr rfl fun p _ ↦ ?_
      rw [bond_apply, bond_apply]
      simp
  -- the configurations
  have hsum : ∀ g : (X → ℤˣ) → ℝ, ∑ σ with σ ∈ plus B, g σ = ∑ s with s ∈ plus {o}, g (s ∘ π) :=
    fun g ↦ by
      let r : W → X := fun w ↦ if h : ∃ x, π x = w then h.choose else x
      have hr : ∀ y, π y ≠ o → r (π y) = y := fun y hy ↦ by
        have h : ∃ x, π x = π y := ⟨y, rfl⟩
        change (if h : ∃ x, π x = π y then h.choose else x) = y
        rw [dite_eq_left h]
        exact hπ _ _ (by rwa [h.choose_spec]) h.choose_spec
      refine sum_bij' (fun σ _ ↦ fun w ↦ if w = o then 1 else σ (r w)) (fun s _ ↦ s ∘ π)
        (fun σ _ ↦ mem_filter.2 ⟨mem_univ _, fun b hb ↦ ite_eq_left (mem_singleton.1 hb)⟩)
        (fun s hs ↦ mem_filter.2 ⟨mem_univ _, fun b hb ↦ ?_⟩) (fun σ hσ ↦ ?_) (fun s hs ↦ ?_)
        fun σ hσ ↦ ?_
      · rw [Function.comp_apply, (hB b).1 hb]
        exact (mem_filter.1 hs).2 o (mem_singleton_self o)
      · funext y
        rw [Function.comp_apply]
        split_ifs with h
        · exact ((mem_filter.1 hσ).2 y ((hB y).2 h)).symm
        · rw [hr y h]
      · funext w
        split_ifs with h
        · rw [h]
          exact ((mem_filter.1 hs).2 o (mem_singleton_self o)).symm
        · obtain ⟨y, rfl⟩ := hπs w h
          rw [hr y h, Function.comp_apply]
      · congr 1
        funext y
        rw [Function.comp_apply]
        split_ifs with h
        · exact (mem_filter.1 hσ).2 y ((hB y).2 h)
        · rw [hr y h]
  have h2 := sum_even_eq o (g := fun s ↦ spin {π x} s * spin {o} s *
    Ising.weight src dst (t' ∘ j) s) fun s ↦ by
      rw [hneg]
      simp [spin]
  have h3 := sum_even_eq o (g := Ising.weight src dst (t' ∘ j)) hneg
  rw [plusMean, hsum, hsum, mean_eq, h2, h3, mul_div_mul_left _ _ two_ne_zero]
  simp only [hw]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  have h4 : s o = 1 := (mem_filter.1 hs).2 o (mem_singleton_self o)
  simp [spin, h4]

end LGT.Ising

end
