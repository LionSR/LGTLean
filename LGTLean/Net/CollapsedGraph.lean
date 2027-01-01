/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BoxMeans
import LGTLean.Net.JoinedExcess

/-!
# Fixed spins as one vertex

An Ising model on `X` with the spins `+1` on `B` is an Ising model on the graph in which `B` is one
vertex `o` (`LGT.Ising.plusMean_eq_mean`): the mean of the spin at `x` is the correlation with `o`.
The map `π : X → W` collapses `B` to `o` and is injective on the other vertices. The bonds of `W`
are bonds of `X` by an embedding, and all other bonds of `X` have no coupling.

The mean of a spin increases if more spins are fixed to be `+1` (`LGT.Ising.plusMean_mono`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.RandomCluster LGT.SpinClusters
open scoped symmDiff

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

private theorem plusMean_eq_mean_of_surjective {srcX dstX : E → X} {src dst : P → W}
    {π : X → W} {o : W} {j : P ↪ E}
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

/-- A correlation in a graph is that in a larger graph with the same bonds. -/
theorem mean_embedding {W' : Type*} [Fintype W'] [DecidableEq W'] (ι : W' ↪ W) {src dst : P → W}
    {src' dst' : P → W'} (hs : ∀ p, src p = ι (src' p)) (hd : ∀ p, dst p = ι (dst' p)) (t : P → ℝ)
    (x y : W') : mean src dst t (fun s ↦ spin {ι x} s * spin {ι y} s) =
      mean src' dst' t fun s ↦ spin {x} s * spin {y} s := by
  have hbox : IsBox (fun p ↦ {src' p} ∆ {dst' p}) (fun p ↦ {src p} ∆ {dst p}) ι
      (Function.Embedding.refl P) := ⟨fun p ↦ by
    rw [Function.Embedding.refl_apply, hs, hd, map_eq_image, image_symmDiff _ _ ι.injective,
      image_singleton, image_singleton]⟩
  have h1 := hbox.coupledMean_free (t := t) (fun p hp ↦ (hp p rfl).elim) ({x} ∆ {y})
  rw [map_eq_image, image_symmDiff _ _ ι.injective, image_singleton, image_singleton] at h1
  have h2 : ∀ s : W → ℤˣ, spin ({ι x} ∆ {ι y}) s = spin {ι x} s * spin {ι y} s := fun s ↦
    (spin_mul_spin _ _ s).symm
  have h3 : ∀ s : W' → ℤˣ, spin ({x} ∆ {y}) s = spin {x} s * spin {y} s := fun s ↦
    (spin_mul_spin _ _ s).symm
  simp only [funext h2, funext h3] at h1
  exact h1

/-- **Fixed spins as one vertex.** -/
theorem plusMean_eq_mean {srcX dstX : E → X} {src dst : P → W} {π : X → W} {o : W} {j : P ↪ E}
    (hsrc : ∀ p, π (srcX (j p)) = src p) (hdst : ∀ p, π (dstX (j p)) = dst p)
    (hπ : ∀ x y, π x ≠ o → π x = π y → x = y)
    {t' : E → ℝ} (ht' : ∀ e, (∀ p, j p ≠ e) → t' e = 0) {B : Finset X}
    (hB : ∀ x, x ∈ B ↔ π x = o) (x : X) :
    plusMean srcX dstX t' B x =
      mean src dst (t' ∘ j) fun s ↦ spin {π x} s * spin {o} s := by
  classical
  -- the vertices that are reached
  let W' := {w : W // w = o ∨ ∃ x, π x = w}
  let π' : X → W' := fun x ↦ ⟨π x, .inr ⟨x, rfl⟩⟩
  have h1 := plusMean_eq_mean_of_surjective (π := π') (o := (⟨o, .inl rfl⟩ : W'))
    (src := fun p ↦ π' (srcX (j p))) (dst := fun p ↦ π' (dstX (j p))) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun x y h h' ↦ hπ x y (fun h2 ↦ h (Subtype.ext h2)) (congrArg Subtype.val h'))
    (fun ⟨w, hw⟩ hwo ↦ by
      rcases hw with rfl | ⟨x, rfl⟩
      exacts [(hwo rfl).elim, ⟨x, rfl⟩]) ht'
    (fun x ↦ (hB x).trans ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩) x
  rw [h1]
  exact (mean_embedding (Function.Embedding.subtype _) (fun p ↦ (hsrc p).symm)
    (fun p ↦ (hdst p).symm) (t' ∘ j) (π' x) ⟨o, .inl rfl⟩).symm

/-- Fixed spins as single couplings equal to one. -/
theorem plusMean_eq_coupledMean (srcX dstX : E → X) (t : E → ℝ) (B : Finset X) (x : X) :
    plusMean srcX dstX t B x = coupledMean
      (Sum.elim (fun e ↦ {srcX e} ∆ {dstX e}) fun v : X ↦ {v})
        (Sum.elim t fun v ↦ if v ∈ B then 1 else 0) (spin {x}) := by
  classical
  have h1 : ∀ σ : X → ℤˣ, coupledWeight (Sum.elim (fun e ↦ {srcX e} ∆ {dstX e}) fun v : X ↦ {v})
      (Sum.elim t fun v ↦ if v ∈ B then 1 else 0) σ =
        2 ^ B.card * if σ ∈ plus B then Ising.weight srcX dstX t σ else 0 := fun σ ↦ by
    rw [coupledWeight, Fintype.prod_sum_type]
    have h2 : ∀ v : X, 1 + Sum.elim t (fun v ↦ if v ∈ B then (1 : ℝ) else 0) (.inr v) *
        spin (Sum.elim (fun e ↦ {srcX e} ∆ {dstX e}) (fun v : X ↦ {v}) (.inr v)) σ =
          (if v ∈ B then 2 else 1) * if v ∈ B → σ v = 1 then 1 else 0 := fun v ↦ by
      simp only [Sum.elim_inr, spin, prod_singleton]
      by_cases hv : v ∈ B
      · rcases Int.units_eq_one_or (σ v) with h | h <;> simp [hv, h]
        norm_num
      · simp [hv]
    rw [prod_congr rfl fun v _ ↦ h2 v, prod_mul_distrib, prod_boole, prod_ite, prod_const,
      prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]
    have h3 : (∀ v ∈ univ, v ∈ B → σ v = 1) ↔ σ ∈ plus B := by simp [mem_plus]
    simp only [h3]
    by_cases h4 : σ ∈ plus B
    · rw [ite_eq_left h4, ite_eq_left h4, mul_one, mul_comm]
      rfl
    · rw [ite_eq_right h4, ite_eq_right h4, mul_zero, mul_zero]
  have h2 : (2 : ℝ) ^ B.card ≠ 0 := by positivity
  rw [plusMean, coupledMean]
  simp only [h1, mul_left_comm _ ((2 : ℝ) ^ B.card), ← mul_sum]
  rw [mul_div_mul_left _ _ h2, sum_filter, sum_filter]
  refine congrArg₂ _ (sum_congr rfl fun σ _ ↦ ?_) rfl
  rw [mul_ite, mul_zero]
  simp [spin]

/-- **More fixed spins `+1` increase the mean of a spin.** -/
theorem plusMean_mono {srcX dstX : E → X} {t : E → ℝ} (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1)
    {B B' : Finset X} (h : B ⊆ B') (x : X) :
    plusMean srcX dstX t B x ≤ plusMean srcX dstX t B' x := by
  rw [plusMean_eq_coupledMean, plusMean_eq_coupledMean]
  refine SpinClusters.coupledMean_spin_mono (fun e ↦ ?_) (fun e ↦ ?_) (fun e ↦ ?_) _ <;>
    rcases e with e | v
  · exact ht e
  · simp only [Sum.elim_inr]
    split_ifs <;> norm_num
  · exact le_rfl
  · simp only [Sum.elim_inr]
    by_cases hv : v ∈ B
    · rw [ite_eq_left hv, ite_eq_left (h hv)]
    · rw [ite_eq_right hv]
      split_ifs <;> norm_num
  · exact ht1 e
  · simp only [Sum.elim_inr]
    split_ifs <;> norm_num

end LGT.Ising

end
