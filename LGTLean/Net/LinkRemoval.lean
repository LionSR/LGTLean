/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpinChains
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.CharP.Two
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# Couplings that can be taken away at a small price

Ferromagnetic couplings `0 ≤ t_e ≤ 1` of products of spins, `Π_e (1 + t_e σ_{S e})`. The mean of a
product `σ_A` is a quotient of two sums over chains `f`, sets of elements, with the weight
`Π_{e ∈ f} t_e`: those with the boundary `A` and those without boundary.

* `LGT.Ising.sum_chains_containing_le`: the chains with any given boundary that contain a set `L`
  have at most the weight `Π_{e ∈ L} t_e` of all chains without boundary.
* `LGT.Ising.coupledMean_le_of_contains`: if every chain with the boundary `A` contains one of the
  sets `L i`, the mean of `σ_A` is at most `Σ_i Π_{e ∈ L i} t_e`.
* `LGT.Ising.coupledMean_le_removal`: if every chain with the boundary `A` that has an element in
  `B` contains one of the sets `L i`, the mean of `σ_A` is at most that without the couplings of
  `B`, plus the same sum.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {S : E → Finset V} {t : E → ℝ}

theorem prod_chainWeight_nonneg (ht : ∀ e, 0 ≤ t e) (f : E → ZMod 2) :
    0 ≤ ∏ e, chainWeight (t e) (f e) := prod_nonneg fun e _ ↦ chainWeight_nonneg (ht e) _

theorem chainSum_nonneg (ht : ∀ e, 0 ≤ t e) (α : V → ZMod 2) : 0 ≤ chainSum S t α :=
  sum_nonneg fun f _ ↦ prod_chainWeight_nonneg ht f

theorem abs_chi (α : V → ZMod 2) (σ : V → ℤˣ) : |chi α σ| = 1 := by
  have h1 : α = indicatorTwo (univ.filter fun v ↦ α v ≠ 0) := funext fun v ↦ by
    rcases Hypercube.zmod_two_eq_zero_or_one (α v) with h | h <;> simp [indicatorTwo, h]
  rw [h1, chi_indicatorTwo, abs_spin]

/-- The chains without boundary have the largest weight. -/
theorem chainSum_le_chainSum_zero (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (α : V → ZMod 2) :
    chainSum S t α ≤ chainSum S t 0 := by
  have hV : (0 : ℝ) < Fintype.card (V → ℤˣ) := Nat.cast_pos.2 Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hV
  rw [← sum_chi_mul_coupledWeight, ← sum_coupledWeight_eq_chainSum]
  refine sum_le_sum fun σ _ ↦ (le_abs_self _).trans ?_
  rw [abs_mul, abs_chi, one_mul, abs_of_nonneg (coupledWeight_nonneg ht ht1 σ)]

/-- **The mean of a product of spins as a quotient of two sums over chains.** -/
theorem coupledMean_eq_chainSum (A : Finset V) :
    coupledMean S t (spin A) = chainSum S t (indicatorTwo A) / chainSum S t 0 := by
  have hV : (Fintype.card (V → ℤˣ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 := sum_chi_mul_coupledWeight S t (indicatorTwo A)
  simp only [chi_indicatorTwo] at h1
  rw [coupledMean, sum_coupledWeight_eq_chainSum, h1, mul_div_mul_left _ _ hV]

theorem chainSum_zero_pos (ht : ∀ e, 0 ≤ t e) : 0 < chainSum S t 0 := by
  have h1 : (0 : E → ZMod 2) ∈ univ.filter fun f ↦ chainBoundary S f = 0 :=
    mem_filter.2 ⟨mem_univ _, by simp [chainBoundary]⟩
  refine lt_of_lt_of_le ?_ (single_le_sum (fun f _ ↦ prod_chainWeight_nonneg ht f) h1)
  simp [chainWeight]

/-- The couplings without those of `B`. -/
def without (B : Finset E) (t : E → ℝ) (e : E) : ℝ := if e ∈ B then 0 else t e

theorem without_nonneg (ht : ∀ e, 0 ≤ t e) (B : Finset E) (e : E) : 0 ≤ without B t e := by
  unfold without
  split_ifs
  exacts [le_rfl, ht e]

theorem without_le (ht : ∀ e, 0 ≤ t e) (B : Finset E) (e : E) : without B t e ≤ t e := by
  unfold without
  split_ifs
  exacts [ht e, le_rfl]

theorem prod_without (B : Finset E) (f : E → ZMod 2) :
    ∏ e, chainWeight (without B t e) (f e) =
      if ∀ e ∈ B, f e = 0 then ∏ e, chainWeight (t e) (f e) else 0 := by
  split_ifs with h
  · refine prod_congr rfl fun e _ ↦ ?_
    by_cases he : e ∈ B
    · rw [h e he, chainWeight, chainWeight, ite_eq_left rfl, ite_eq_left rfl]
    · rw [without, ite_eq_right he]
  · push Not at h
    obtain ⟨e, he, h1⟩ := h
    exact prod_eq_zero (mem_univ e) (by rw [without, ite_eq_left he, chainWeight, ite_eq_right h1])

theorem chainSum_without (B : Finset E) (α : V → ZMod 2) : chainSum S (without B t) α =
    ∑ f with chainBoundary S f = α, if ∀ e ∈ B, f e = 0 then ∏ e, chainWeight (t e) (f e)
      else 0 := sum_congr rfl fun f _ ↦ prod_without B f

theorem chainSum_without_le (ht : ∀ e, 0 ≤ t e) (B : Finset E) (α : V → ZMod 2) :
    chainSum S (without B t) α ≤ chainSum S t α := by
  rw [chainSum_without]
  refine sum_le_sum fun f _ ↦ ?_
  split_ifs
  exacts [le_rfl, prod_chainWeight_nonneg ht f]

/-- **The chains that contain a given set.** -/
theorem sum_chains_containing_le (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (α : V → ZMod 2)
    (L : Finset E) : ∑ f with chainBoundary S f = α,
      (if ∀ e ∈ L, f e ≠ 0 then ∏ e, chainWeight (t e) (f e) else 0) ≤
        (∏ e ∈ L, t e) * chainSum S t 0 := by
  classical
  -- the chain `L`
  set ℓ : E → ZMod 2 := indicatorTwo L with hℓ
  have hℓ2 : ∀ f : E → ZMod 2, f + ℓ + ℓ = f := fun f ↦ by
    rw [add_assoc, show ℓ + ℓ = 0 from funext fun _ ↦ CharTwo.add_self_eq_zero _, add_zero]
  have hadd : ∀ f, chainBoundary S (f + ℓ) = chainBoundary S f + chainBoundary S ℓ := fun f ↦ by
    rw [chainBoundary, chainBoundary, chainBoundary, ← sum_add_distrib]
    exact sum_congr rfl fun e _ ↦ add_smul (f e) (ℓ e) (indicatorTwo (S e))
  have hP : 0 ≤ ∏ e ∈ L, t e := prod_nonneg fun e _ ↦ ht e
  have h1 : ∑ f with chainBoundary S f = α,
      (if ∀ e ∈ L, f e ≠ 0 then ∏ e, chainWeight (t e) (f e) else 0) =
        (∏ e ∈ L, t e) * chainSum S (without L t) (α + chainBoundary S ℓ) := by
    rw [chainSum_without, mul_sum]
    refine sum_bij' (fun f _ ↦ f + ℓ) (fun f _ ↦ f + ℓ)
      (fun f hf ↦ mem_filter.2 ⟨mem_univ _, by rw [hadd, (mem_filter.1 hf).2]⟩)
      (fun f hf ↦ mem_filter.2 ⟨mem_univ _, by
        rw [hadd, (mem_filter.1 hf).2, add_assoc,
          show chainBoundary S ℓ + chainBoundary S ℓ = 0 from
            funext fun _ ↦ CharTwo.add_self_eq_zero _, add_zero]⟩)
      (fun f _ ↦ hℓ2 f) (fun f _ ↦ hℓ2 f) fun f _ ↦ ?_
    have h2 : (∀ e ∈ L, (f + ℓ) e = 0) ↔ ∀ e ∈ L, f e ≠ 0 := by
      refine forall₂_congr fun e he ↦ ?_
      rw [Pi.add_apply, hℓ, indicatorTwo, ite_eq_left he]
      generalize f e = a
      revert a
      decide
    by_cases h3 : ∀ e ∈ L, f e ≠ 0
    · rw [ite_eq_left h3, ite_eq_left (h2.2 h3), ← prod_mul_prod_compl L,
        ← prod_mul_prod_compl L fun e ↦ chainWeight (t e) ((f + ℓ) e), ← mul_assoc]
      congr 1
      · rw [← prod_mul_distrib]
        refine prod_congr rfl fun e he ↦ ?_
        rw [h2.2 h3 e he, chainWeight, chainWeight, ite_eq_right (h3 e he), ite_eq_left rfl,
          mul_one]
      · refine prod_congr rfl fun e he ↦ ?_
        rw [Pi.add_apply, hℓ, indicatorTwo, ite_eq_right (mem_compl.1 he), add_zero]
    · rw [ite_eq_right h3, ite_eq_right (mt h2.1 h3), mul_zero]
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ hP
  exact (chainSum_le_chainSum_zero (without_nonneg ht L)
    (fun e ↦ (without_le ht L e).trans (ht1 e)) _).trans (chainSum_without_le ht L 0)

/-- **Means that need long chains are small.** -/
theorem coupledMean_le_of_contains (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) {A : Finset V}
    {ι : Type*} (𝓛 : Finset ι) (L : ι → Finset E) (h : ∀ f : E → ZMod 2,
      chainBoundary S f = indicatorTwo A → (∀ e, t e = 0 → f e = 0) → ∃ i ∈ 𝓛, ∀ e ∈ L i, f e ≠ 0) :
    coupledMean S t (spin A) ≤ ∑ i ∈ 𝓛, ∏ e ∈ L i, t e := by
  classical
  rw [coupledMean_eq_chainSum, div_le_iff₀ (chainSum_zero_pos ht), sum_mul]
  refine le_trans ?_ (sum_le_sum fun i _ ↦ sum_chains_containing_le ht ht1 (indicatorTwo A) (L i))
  rw [sum_comm]
  refine sum_le_sum fun f hf ↦ ?_
  have h0 : ∀ i ∈ 𝓛, 0 ≤ if ∀ e ∈ L i, f e ≠ 0 then ∏ e, chainWeight (t e) (f e) else 0 :=
    fun i _ ↦ by
      split_ifs
      exacts [prod_chainWeight_nonneg ht f, le_rfl]
  by_cases h1 : ∀ e, t e = 0 → f e = 0
  · obtain ⟨i, hi, h2⟩ := h f (mem_filter.1 hf).2 h1
    refine le_trans (le_of_eq ?_) (single_le_sum h0 hi)
    rw [ite_eq_left h2]
  · push Not at h1
    obtain ⟨e, he, h2⟩ := h1
    rw [prod_eq_zero (mem_univ e) (by rw [he, chainWeight, ite_eq_right h2])]
    simp

/-- **Couplings that can be taken away.** -/
theorem coupledMean_le_removal (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) {A : Finset V}
    (B : Finset E) {ι : Type*} (𝓛 : Finset ι) (L : ι → Finset E) (h : ∀ f : E → ZMod 2,
      chainBoundary S f = indicatorTwo A → (∃ e ∈ B, f e ≠ 0) → ∃ i ∈ 𝓛, ∀ e ∈ L i, f e ≠ 0) :
    coupledMean S t (spin A) ≤ coupledMean S (without B t) (spin A) +
      ∑ i ∈ 𝓛, ∏ e ∈ L i, t e := by
  classical
  have hD := chainSum_zero_pos (S := S) ht
  have hD' := chainSum_zero_pos (S := S) (without_nonneg ht B)
  have h1 : chainSum S t (indicatorTwo A) ≤ chainSum S (without B t) (indicatorTwo A) +
      (∑ i ∈ 𝓛, ∏ e ∈ L i, t e) * chainSum S t 0 := by
    rw [sum_mul]
    refine le_trans ?_ (add_le_add le_rfl (sum_le_sum fun i _ ↦
      sum_chains_containing_le ht ht1 (indicatorTwo A) (L i)))
    rw [sum_comm, chainSum_without, ← sum_add_distrib]
    refine sum_le_sum fun f hf ↦ ?_
    have h0 : ∀ i ∈ 𝓛, 0 ≤ if ∀ e ∈ L i, f e ≠ 0 then ∏ e, chainWeight (t e) (f e) else 0 :=
      fun i _ ↦ by
        split_ifs
        exacts [prod_chainWeight_nonneg ht f, le_rfl]
    by_cases h1 : ∀ e ∈ B, f e = 0
    · rw [ite_eq_left h1]
      exact le_add_of_nonneg_right (sum_nonneg h0)
    · rw [ite_eq_right h1, zero_add]
      push Not at h1
      obtain ⟨i, hi, h2⟩ := h f (mem_filter.1 hf).2 h1
      refine le_trans (le_of_eq ?_) (single_le_sum h0 hi)
      rw [ite_eq_left h2]
  rw [coupledMean_eq_chainSum, coupledMean_eq_chainSum, div_le_iff₀ hD, add_mul]
  refine h1.trans (add_le_add ?_ le_rfl)
  rw [div_mul_eq_mul_div, le_div_iff₀ hD']
  exact mul_le_mul_of_nonneg_left (chainSum_without_le ht B 0) (chainSum_nonneg
    (without_nonneg ht B) _)

/-! ### Fixed spins -/

section Fixed

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- **Fixed spins as smaller sets.** If the spins in `D` have single couplings equal to one, and the
others have no single coupling, the mean of `σ_A` is that for the sets without the elements
of `D`. -/
theorem coupledMean_fixed_eq (S : P → Finset V) (D : Finset V) (t : P → ℝ) (A : Finset V) :
    coupledMean (Sum.elim S fun v ↦ {v}) (Sum.elim t fun v ↦ if v ∈ D then 1 else 0) (spin A) =
      coupledMean (fun p ↦ S p \ D) t (spin (A \ D)) := by
  have hself : ∀ x : V → ZMod 2, x + x = 0 := fun x ↦ funext fun _ ↦ CharTwo.add_self_eq_zero _
  have hsd : ∀ (B : Finset V) (v : V), indicatorTwo (B \ D) v =
      if v ∈ D then 0 else indicatorTwo B v := fun B v ↦ by
    simp only [indicatorTwo, mem_sdiff]
    by_cases h : v ∈ D <;> simp [h]
  have hbd : ∀ (g : P → ZMod 2) (v : V), chainBoundary (fun p ↦ S p \ D) g v =
      if v ∈ D then 0 else chainBoundary S g v := fun g v ↦ by
    simp only [chainBoundary, Finset.sum_apply, Pi.smul_apply, hsd]
    split_ifs <;> simp
  have hel : ∀ f : P ⊕ V → ZMod 2, chainBoundary (Sum.elim S fun v ↦ {v}) f =
      chainBoundary S (f ∘ .inl) + f ∘ .inr := fun f ↦ by
    rw [chainBoundary, Fintype.sum_sum_type]
    congr 1
    funext v
    rw [Finset.sum_apply]
    simp [indicatorTwo]
  have key : ∀ α β : V → ZMod 2, (∀ v, β v = if v ∈ D then 0 else α v) →
      chainSum (Sum.elim S fun v ↦ {v}) (Sum.elim t fun v ↦ if v ∈ D then 1 else 0) α =
        chainSum (fun p ↦ S p \ D) t β := fun α β hβ ↦ by
    have h1 : chainSum (Sum.elim S fun v ↦ {v}) (Sum.elim t fun v ↦ if v ∈ D then 1 else 0) α =
        ∑ g : P → ZMod 2, (∏ p, chainWeight (t p) (g p)) *
          ∏ v, chainWeight (if v ∈ D then 1 else 0) ((chainBoundary S g + α) v) := by
      rw [chainSum]
      refine sum_bij' (fun f _ ↦ f ∘ .inl) (fun g _ ↦ Sum.elim g (chainBoundary S g + α))
        (fun _ _ ↦ mem_univ _) (fun g _ ↦ mem_filter.2 ⟨mem_univ _, ?_⟩) (fun f hf ↦ ?_)
        (fun g _ ↦ rfl) fun f hf ↦ ?_
      · rw [hel, Sum.elim_comp_inl, Sum.elim_comp_inr, ← add_assoc, hself, zero_add]
      · have h2 := (mem_filter.1 hf).2
        rw [hel] at h2
        funext x
        rcases x with p | v
        · rfl
        · change (chainBoundary S (f ∘ .inl) + α) v = f (.inr v)
          rw [← h2, ← add_assoc, hself, zero_add]
          rfl
      · have h2 := (mem_filter.1 hf).2
        rw [hel] at h2
        rw [Fintype.prod_sum_type]
        refine congrArg₂ _ rfl (prod_congr rfl fun v _ ↦ ?_)
        rw [← h2, ← add_assoc, hself, zero_add]
        rfl
    rw [h1, chainSum, sum_filter]
    refine sum_congr rfl fun g _ ↦ ?_
    have h3 : ∀ v, chainWeight (if v ∈ D then 1 else 0) ((chainBoundary S g + α) v) =
        if v ∈ D ∨ chainBoundary S g v = α v then 1 else 0 := fun v ↦ by
      have h4 : (chainBoundary S g + α) v = 0 ↔ chainBoundary S g v = α v := by
        rw [Pi.add_apply]
        generalize chainBoundary S g v = x
        generalize α v = y
        revert x y
        decide
      simp only [chainWeight, h4]
      by_cases h : v ∈ D <;> by_cases h5 : chainBoundary S g v = α v <;> simp [h, h5]
    rw [prod_congr rfl fun v _ ↦ h3 v, prod_boole]
    have h4 : chainBoundary (fun p ↦ S p \ D) g = β ↔
        ∀ v ∈ univ, v ∈ D ∨ chainBoundary S g v = α v := by
      rw [funext_iff]
      refine forall_congr' fun v ↦ ?_
      rw [hbd, hβ]
      by_cases h : v ∈ D <;> simp [h]
    simp only [h4, mul_ite, mul_one, mul_zero]
  rw [coupledMean_eq_chainSum, coupledMean_eq_chainSum, key _ _ (hsd A),
    key 0 0 fun v ↦ by simp]

end Fixed

end LGT.Ising

end
