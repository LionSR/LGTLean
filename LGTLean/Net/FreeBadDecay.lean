/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FreeBadChains
import LGTLean.Net.UniformDecay

/-!
# Exponential decay of bad chains in free boxes from one small number

* `LGT.UniformSharpness.exists_decay_of_small`: for sequences with the differential inequality of
  `LGTLean/Net/UniformDecay.lean`, **one small number at `t₁` gives exponential decay at
  `t₁ - 2 δ`**. How small it has to be does not depend on its place in the sequence. It joins
  `LGT.UniformSharpness.exists_decay` and `LGT.UniformSharpness.exists_forall_ge`.
* `LGT.BadChains.exists_farProb_decay`: **let the probability of a bad chain to one distance `n₀`,
  in the free box with the radius `2 n₀`, be at most `ε₀` at the coupling `t`. Then at `t + 2 δ`
  the probability of a bad chain to the distance `n`, in the free box with the radius `2 n`, is at
  most `e^{-c n}` for all `n`.** The number `ε₀` depends only on `δ`, on the numbers of the
  neighbours and of the blocks, and on a lower bound for the probability that a cell is good, and
  `c` on these and on `n₀`. The system does not enter otherwise: not its size, and not the numbers
  of the elements of the blocks.
* `LGT.BadChains.exists_farProb_decay_of_half`: the same without the lower bound for one cell, if
  the probability of a bad chain to some distance `n₁` is at most `1/2`.

So for chains of bad cells there is no region of couplings between "no small number at any distance"
and exponential decay with the worst boundary. The hypothesis is that all cells are equivalent.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/DecisionTree.lean`.
-/

open Finset LGT.DecisionTree LGT.RandomCluster

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.UniformSharpness

/-- **Exponential decay from one small number**, at any place of the sequence. -/
theorem exists_decay_of_small {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ n₀ : ℕ,
    ∃ c' : ℝ, 0 < c' ∧ ∀ (f : ℕ → ℝ → ℝ) (t₁ : ℝ),
      (∀ k, ∀ t ∈ Set.Icc (t₁ - 2 * δ) t₁, 0 ≤ f k t) →
      (∀ k, ∀ t ∈ Set.Icc (t₁ - 2 * δ) t₁, f k t ≤ 1) →
      (∀ t ∈ Set.Icc (t₁ - 2 * δ) t₁, f 0 t = 1) →
      (∀ t ∈ Set.Icc (t₁ - 2 * δ) t₁, Antitone fun k ↦ f k t) →
      (∀ i : ℕ, 1 ≤ i → ∀ t ∈ Set.Icc (t₁ - 2 * δ) t₁, ∃ f', HasDerivAt (f i) f' t ∧
        c * (i / ∑ k ∈ range i, f k t) * f i t ≤ f') →
      f n₀ t₁ ≤ ε₀ → ∀ n : ℕ, f n (t₁ - 2 * δ) ≤ Real.exp (-(c' * n)) := by
  obtain ⟨K, hK, H⟩ := exists_decay hc hδ
  have hcδ : 0 < c * δ := mul_pos hc hδ
  refine ⟨c * δ / 4, by positivity, fun n₀ ↦ ?_⟩
  obtain ⟨N, hN, -, H'⟩ := exists_forall_ge hδ hc (one_div_pos.2 hK) 1 n₀
    (show 0 < c * δ / 2 by positivity)
  obtain ⟨c', hc', H⟩ := H N hN
  refine ⟨c', hc', fun f t₁ h0 h1 hf0 hanti hd hsmall ↦ ?_⟩
  have hsub : ∀ t ∈ Set.Icc (t₁ - δ - δ) (t₁ - δ), t ∈ Set.Icc (t₁ - 2 * δ) t₁ := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub' : ∀ t ∈ Set.Icc 0 δ, t + (t₁ - δ) ∈ Set.Icc (t₁ - 2 * δ) t₁ := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the number at `t₁ - δ`
  have h2 : f N (t₁ - δ) ≤ 1 / (K * N) := by
    by_contra! h2
    have h3 := H' (fun k t ↦ f k (t + (t₁ - δ))) (fun k _ t ht ↦ h0 k _ (hsub' t ht))
      (fun k _ t ht ↦ h1 k _ (hsub' t ht)) (fun t ht ↦ hf0 _ (hsub' t ht))
      (fun t ht k k' hk _ ↦ hanti _ (hsub' t ht) hk) (fun i hi _ t ht ↦ by
        obtain ⟨f', h3, h4⟩ := hd i hi _ (hsub' t ht)
        exact ⟨f', h3.comp_add_const t (t₁ - δ), h4⟩) (by
        rw [zero_add, pow_one, div_div]
        exact h2.le)
    rw [show δ + (t₁ - δ) = t₁ by ring, sub_zero] at h3
    linarith
  have h3 := H f (t₁ - δ) (fun k t ht ↦ h0 k t (hsub t ht)) (fun k t ht ↦ h1 k t (hsub t ht))
    (fun t ht ↦ hf0 t (hsub t ht)) (fun t ht ↦ hanti t (hsub t ht))
    (fun i hi t ht ↦ hd i hi t (hsub t ht)) h2
  intro n
  have h4 := h3 n
  rwa [show t₁ - δ - δ = t₁ - 2 * δ by ring] at h4

end LGT.UniformSharpness

namespace LGT.BadChains

variable {E X : Type*} [Fintype E] [DecidableEq E] [Fintype X]

open scoped Classical in
/-- **A system of cells.** A cell is bad by a decreasing condition on its block, neighbours have at
most the distance one, a cell has at most `κ` neighbours, and an element is in at most `κ'`
blocks. -/
structure IsSystem (Bl : X → Finset E) (Bad : X → Finset E → Prop) (Adj : X → X → Prop)
    (ρ : X → X → ℕ) (κ κ' : ℕ) : Prop where
  bad_iff : ∀ x O, Bad x O ↔ Bad x (O ∩ Bl x)
  bad_anti : ∀ x O O', O ⊆ O' → Bad x O' → Bad x O
  dist_self : ∀ x, ρ x x = 0
  dist_symm : ∀ x y, ρ x y = ρ y x
  dist_triangle : ∀ x y z, ρ x z ≤ ρ x y + ρ y z
  dist_adj : ∀ x y, Adj x y → ρ x y ≤ 1
  adj_symm : ∀ x y, Adj x y → Adj y x
  card_adj : ∀ x, #(univ.filter fun y ↦ Adj y x) ≤ κ
  card_block : ∀ e, #(univ.filter fun x ↦ e ∈ Bl x) ≤ κ'

variable {𝒢 : Type*} [CommGroup 𝒢] [Finite 𝒢] {K : E → Subgroup 𝒢} {D : Subgroup 𝒢}
  {Bl : X → Finset E} {Bad : X → Finset E → Prop} {Adj : X → X → Prop} {ρ : X → X → ℕ} {κ κ' : ℕ}

/-- **Larger couplings give fewer bad chains.** -/
theorem IsSystem.antitone_farProb (H : IsSystem Bl Bad Adj ρ κ κ') {w : E → ℝ} (hw : ∀ e, 0 < w e)
    (n : ℕ) (x : X) : Antitone fun t ↦ farProb Bl Bad Adj ρ K D (expOdds w t) n x := by
  classical
  intro s t hst
  have h1 := mean_expOdds_mono (K := boxSub K (ball Bl ρ x (2 * n))) hw D
    (monotone_not_farBad (Adj := Adj) (ρ := ρ) H.bad_anti x n) hst
  beta_reduce at h1
  rw [mean_not (weight_pos (expOdds_pos hw s)), mean_not (weight_pos (expOdds_pos hw t))] at h1
  simp only [farProb, freeBox]
  linarith

/-- **Exponential decay of bad chains from one small number.** See the module docstring. -/
theorem exists_farProb_decay (κ κ' : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ n₀ : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ {E X : Type*} [Fintype E] [DecidableEq E] [Fintype X] {𝒢 : Type*} [CommGroup 𝒢] [Finite 𝒢]
        {K : E → Subgroup 𝒢} {D : Subgroup 𝒢} {Bl : X → Finset E} {Bad : X → Finset E → Prop}
        {Adj : X → X → Prop} {ρ : X → X → ℕ} (_ : IsSystem Bl Bad Adj ρ κ κ') {w : E → ℝ}
        (_ : ∀ e, 0 < w e) (_ : ∀ t n x y, farProb Bl Bad Adj ρ K D (expOdds w t) n x =
          farProb Bl Bad Adj ρ K D (expOdds w t) n y) (x : X) (t : ℝ),
        farProb Bl Bad Adj ρ K D (expOdds w t) 1 x ≤ 1 - η →
        farProb Bl Bad Adj ρ K D (expOdds w t) n₀ x ≤ ε₀ → ∀ n : ℕ,
          farProb Bl Bad Adj ρ K D (expOdds w (t + 2 * δ)) n x ≤ Real.exp (-(c * n)) := by
  set c₁ : ℝ := η / ((κ' + 1) * (1 + 9 * κ)) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  obtain ⟨ε₀, hε₀, H⟩ := UniformSharpness.exists_decay_of_small hc₁0 hδ
  refine ⟨ε₀, hε₀, fun n₀ ↦ ?_⟩
  obtain ⟨c, hc, H⟩ := H n₀
  refine ⟨c, hc, ?_⟩
  intro E X _ _ _ 𝒢 _ _ K D Bl Bad Adj ρ hS w hw hhom x t hgood hsmall
  have hpos := fun t ↦ expOdds_pos hw t
  have h01 := fun t n ↦ farProb_mem_Icc (K := K) (D := D) hS.bad_iff hS.bad_anti hS.dist_self
    hS.dist_symm hS.dist_triangle hS.dist_adj hS.adj_symm (hpos t) n x
  have hanti := fun t ↦ farProb_antitone (K := K) (D := D) hS.bad_iff hS.bad_anti hS.dist_self
    hS.dist_symm hS.dist_triangle hS.dist_adj hS.adj_symm (hpos t) x
  have h := H (fun n s ↦ farProb Bl Bad Adj ρ K D (expOdds w (-s)) n x) (-t)
    (fun n s _ ↦ (h01 (-s) n).1) (fun n s _ ↦ (h01 (-s) n).2)
    (fun s _ ↦ farProb_zero hS.bad_iff hS.bad_anti hS.dist_self hS.dist_symm hS.dist_triangle
      hS.dist_adj hS.adj_symm (hpos (-s)) x) (fun s _ ↦ hanti (-s)) (fun n hn s hs ↦ ?_)
    (by rwa [neg_neg])
  · intro n
    have h1 := h n
    rwa [show -(-t - 2 * δ) = t + 2 * δ by ring] at h1
  obtain ⟨θ', h1, h2⟩ := exists_deriv_farBad (K := K) (D := D) hS.bad_iff hS.bad_anti hS.dist_self
    hS.dist_symm hS.dist_triangle hS.dist_adj hS.adj_symm hw hS.card_adj hS.card_block (t := -s)
    (θ := fun n ↦ farProb Bl Bad Adj ρ K D (expOdds w (-s)) n x) (fun n y ↦ hhom (-s) n y x) x hn
  refine ⟨-θ', ?_, le_trans ?_ (le_neg_of_le_neg h2)⟩
  · have h3 := h1.comp s (hasDerivAt_neg s)
    rwa [mul_neg_one] at h3
  -- the cell is good with some probability
  have h3 : farProb Bl Bad Adj ρ K D (expOdds w (-s)) n x ≤ 1 - η :=
    ((hanti (-s) hn).trans (hS.antitone_farProb hw 1 x (by linarith [hs.2]))).trans hgood
  have h4 := (h01 (-s) n).1
  have h5 : 0 ≤ ∑ k ∈ range n, farProb Bl Bad Adj ρ K D (expOdds w (-s)) k x :=
    sum_nonneg fun k _ ↦ (h01 (-s) k).1
  set θn := farProb Bl Bad Adj ρ K D (expOdds w (-s)) n x
  set Θ := ∑ k ∈ range n, farProb Bl Bad Adj ρ K D (expOdds w (-s)) k x
  calc c₁ * (n / Θ) * θn = n / ((κ' + 1) * ((1 + 9 * κ) * Θ)) * (θn * η) := by
        rw [hc₁, ← mul_assoc ((κ' : ℝ) + 1), div_mul_div_comm, mul_comm η, mul_div_assoc]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) h4)
        (by positivity)

/-- The shifted sequence: `1` at `0`, and the numbers after `n₁`. -/
theorem sum_range_shift_le {θ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ θ n) (h1 : ∀ n, θ n ≤ 1) (n₁ : ℕ) {n : ℕ}
    (hn : 1 ≤ n) : ∑ k ∈ range (n + n₁), θ k ≤
      (n₁ + 1) * ∑ k ∈ range n, if k = 0 then 1 else θ (k + n₁) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ' _ n, ite_eq_left rfl]
  have h2 : ∑ k ∈ range n, (if k + 1 = 0 then (1 : ℝ) else θ (k + 1 + n₁)) =
      ∑ k ∈ range n, θ (n₁ + 1 + k) :=
    sum_congr rfl fun k _ ↦ by rw [ite_eq_right (Nat.succ_ne_zero k)]; congr 1; omega
  rw [h2, show n + 1 + n₁ = n₁ + 1 + n by omega, sum_range_add]
  have h3 : ∑ k ∈ range (n₁ + 1), θ k ≤ n₁ + 1 := by
    refine (sum_le_sum fun k _ ↦ h1 k).trans (le_of_eq ?_)
    simp
  have h4 : 0 ≤ ∑ k ∈ range n, θ (n₁ + 1 + k) := sum_nonneg fun k _ ↦ h0 _
  have h5 : (0 : ℝ) ≤ n₁ * ∑ k ∈ range n, θ (n₁ + 1 + k) := by positivity
  linarith

/-- **Exponential decay of bad chains from two numbers.** In place of a lower bound for the
probability that a cell is good, as in `LGT.BadChains.exists_farProb_decay`, let the probability of
a bad chain to the distance `n₁` be at most `1/2`. Then `ε₀` depends on `n₁`. -/
theorem exists_farProb_decay_of_half (κ κ' : ℕ) {δ : ℝ} (hδ : 0 < δ) (n₁ : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ n₀ : ℕ, ∃ C c : ℝ, 0 < c ∧
      ∀ {E X : Type*} [Fintype E] [DecidableEq E] [Fintype X] {𝒢 : Type*} [CommGroup 𝒢] [Finite 𝒢]
        {K : E → Subgroup 𝒢} {D : Subgroup 𝒢} {Bl : X → Finset E} {Bad : X → Finset E → Prop}
        {Adj : X → X → Prop} {ρ : X → X → ℕ} (_ : IsSystem Bl Bad Adj ρ κ κ') {w : E → ℝ}
        (_ : ∀ e, 0 < w e) (_ : ∀ t n x y, farProb Bl Bad Adj ρ K D (expOdds w t) n x =
          farProb Bl Bad Adj ρ K D (expOdds w t) n y) (x : X) (t : ℝ),
        farProb Bl Bad Adj ρ K D (expOdds w t) n₁ x ≤ 1 / 2 →
        farProb Bl Bad Adj ρ K D (expOdds w t) n₀ x ≤ ε₀ → ∀ n : ℕ,
          farProb Bl Bad Adj ρ K D (expOdds w (t + 2 * δ)) n x ≤ C * Real.exp (-(c * n)) := by
  set c₁ : ℝ := 1 / 2 / ((κ' + 1) * (1 + 9 * κ) * (n₁ + 1)) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  obtain ⟨ε₀, hε₀, H⟩ := UniformSharpness.exists_decay_of_small hc₁0 hδ
  refine ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num), fun n₀ ↦ ?_⟩
  obtain ⟨c, hc, H⟩ := H (n₀ + 1)
  refine ⟨Real.exp (c * n₁), c, hc, ?_⟩
  intro E X _ _ _ 𝒢 _ _ K D Bl Bad Adj ρ hS w hw hhom x t hhalf hsmall
  have hpos := fun t ↦ expOdds_pos hw t
  have h01 := fun t n ↦ farProb_mem_Icc (K := K) (D := D) hS.bad_iff hS.bad_anti hS.dist_self
    hS.dist_symm hS.dist_triangle hS.dist_adj hS.adj_symm (hpos t) n x
  have hanti := fun t ↦ farProb_antitone (K := K) (D := D) hS.bad_iff hS.bad_anti hS.dist_self
    hS.dist_symm hS.dist_triangle hS.dist_adj hS.adj_symm (hpos t) x
  have h := H (fun n s ↦ if n = 0 then 1 else farProb Bl Bad Adj ρ K D (expOdds w (-s)) (n + n₁) x)
    (-t) (fun n s _ ↦ by split_ifs <;> [exact zero_le_one; exact (h01 (-s) _).1])
    (fun n s _ ↦ by split_ifs <;> [exact le_rfl; exact (h01 (-s) _).2]) (fun s _ ↦ rfl)
    (fun s _ k n hkn ↦ by
      beta_reduce
      split_ifs with h1 h2 h2
      · exact le_rfl
      · omega
      · exact (h01 (-s) _).2
      · exact hanti (-s) (by omega)) (fun n hn s hs ↦ ?_)
    (by
      rw [ite_eq_right (Nat.succ_ne_zero n₀), neg_neg]
      exact (hanti t (by omega : n₀ ≤ n₀ + 1 + n₁)).trans (hsmall.trans (min_le_left _ _)))
  · intro n
    rcases Nat.lt_or_ge n₁ n with hn | hn
    · have h1 := h (n - n₁)
      rw [ite_eq_right (by omega), show -(-t - 2 * δ) = t + 2 * δ by ring,
        Nat.sub_add_cancel hn.le] at h1
      refine h1.trans (le_of_eq ?_)
      rw [← Real.exp_add, Nat.cast_sub hn.le]
      congr 1
      ring
    · refine (h01 _ n).2.trans ?_
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h1 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 hn) hc.le
      linarith
  have hn0 : n ≠ 0 := by omega
  obtain ⟨θ', h1, h2⟩ := exists_deriv_farBad (K := K) (D := D) hS.bad_iff hS.bad_anti hS.dist_self
    hS.dist_symm hS.dist_triangle hS.dist_adj hS.adj_symm hw hS.card_adj hS.card_block (t := -s)
    (θ := fun n ↦ farProb Bl Bad Adj ρ K D (expOdds w (-s)) n x) (fun n y ↦ hhom (-s) n y x) x
      (n := n + n₁) (by omega)
  simp only [ite_eq_right hn0]
  refine ⟨-θ', ?_, le_trans ?_ (le_neg_of_le_neg h2)⟩
  · have h3 := h1.comp s (hasDerivAt_neg s)
    rwa [mul_neg_one] at h3
  have h3 : farProb Bl Bad Adj ρ K D (expOdds w (-s)) (n + n₁) x ≤ 1 / 2 :=
    ((hanti (-s) (by omega : n₁ ≤ n + n₁)).trans
      (hS.antitone_farProb hw n₁ x (by linarith [hs.2]))).trans hhalf
  have h4 := (h01 (-s) (n + n₁)).1
  have h5 := sum_range_shift_le (θ := fun n ↦ farProb Bl Bad Adj ρ K D (expOdds w (-s)) n x)
    (fun k ↦ (h01 (-s) k).1) (fun k ↦ (h01 (-s) k).2) n₁ hn
  have h6 : (0 : ℝ) < ∑ k ∈ range (n + n₁), farProb Bl Bad Adj ρ K D (expOdds w (-s)) k x := by
    refine lt_of_lt_of_le one_pos (le_trans (le_of_eq ?_)
      (single_le_sum (fun k _ ↦ (h01 (-s) k).1) (mem_range.2 (by omega : 0 < n + n₁))))
    exact (farProb_zero hS.bad_iff hS.bad_anti hS.dist_self hS.dist_symm hS.dist_triangle
      hS.dist_adj hS.adj_symm (hpos (-s)) x).symm
  beta_reduce at h5
  set θn := farProb Bl Bad Adj ρ K D (expOdds w (-s)) (n + n₁) x
  set Θ := ∑ k ∈ range (n + n₁), farProb Bl Bad Adj ρ K D (expOdds w (-s)) k x
  set Θ' := ∑ k ∈ range n, if k = 0 then 1 else
    farProb Bl Bad Adj ρ K D (expOdds w (-s)) (k + n₁) x
  have h7 : 0 < Θ' := by
    by_contra! h7
    nlinarith [(Nat.cast_nonneg n₁ : (0 : ℝ) ≤ n₁)]
  calc c₁ * (n / Θ') * θn = n / ((κ' + 1) * ((1 + 9 * κ) * ((n₁ + 1) * Θ'))) * (θn * (1 / 2)) := by
        rw [hc₁]
        field_simp
    _ ≤ (n + n₁ : ℕ) / ((κ' + 1) * ((1 + 9 * κ) * Θ)) * (θn * (1 / 2)) := by
        refine mul_le_mul_of_nonneg_right (div_le_div₀ (Nat.cast_nonneg _)
          (Nat.cast_le.2 (Nat.le_add_right n n₁)) (by positivity) ?_) (by positivity)
        gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) h4)
        (by positivity)

end LGT.BadChains

end
