/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.RandomCluster
import LGTLean.Net.SpinChains
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Random clusters for products of spins

Let `S : E → Finset V` be arbitrary sets, for instance the links of the plaquettes of a lattice
gauge theory together with single links. A set `O` of open elements of `E` has the weight

`Π_{e ∈ O} p_e Π_{e ∉ O} (1 - p_e) 2^{-rk O}` (`LGT.SpinClusters.weight`),

`rk O` the rank over `ℤ₂` of the indicator vectors of the sets `S e`, `e ∈ O`. The values `p = 0`
and `p = 1` are allowed.

**Representation** (`LGT.SpinClusters.sum_spin_mul_coupledWeight`): with `p = 2t/(1 + t)`, that is
`p = 1 - e^{-2K}` for `t = tanh K`, the mean of `σ_A` with the weight `Π_e (1 + t_e σ_{S e})` is the
probability that the indicator vector of `A` is in the span of the open sets.

**One element** (`LGT.SpinClusters.one_sub_mul_weight_insert`): given all other elements, `e` is
open with the probability `p` if `S e` is in the span of the open ones, and `p/(2 - p)` if not.

**Comparison** (`LGT.SpinClusters.holley`): if `p ≤ p'` and `A(a) B(b) ≤ A(a ∩ b) B(a ∪ b)`, the
mean of an increasing function with the weight `A · w_p` is at most that with `B · w_{p'}`. This
contains, for revealed elements `R` and a set `K` of elements (the links):

* `LGT.SpinClusters.sum_mul_le_of_values` — the conditional laws given the values on `R` increase in
  these values, also with a decreasing condition for the smaller values;
* `LGT.SpinClusters.sum_mul_le_independent` (B1) — on `K`, given values on `R` and any decreasing
  condition, the law is dominated by independent elements;
* `LGT.SpinClusters.sum_closed_mul_le` (B2) — given values on `R` outside `K` and any condition on
  the elements of `K`, the law is above the one with `K` closed and smaller values on `R`.

`(∑ F f) (∑ g) ≤ (∑ f) (∑ F g)` is used in place of conditional means, so that no positive
probability has to be assumed.

**Relation to `LGT.RandomCluster.weight`.** With the subgroups `K_e = {σ | σ_{S e} = 1}` and
`a = p/(1 - p)` the two weights agree up to a factor
(`LGT.SpinClusters.weight_eq_randomCluster`). The form here is needed for `p = 1`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Ising

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpinClusters

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-! ### Span and rank -/

/-- The span over `ℤ₂` of the indicator vectors of the open sets. -/
def openSpan (S : E → Finset V) (O : Finset E) : Submodule (ZMod 2) (V → ZMod 2) :=
  Submodule.span (ZMod 2) ((fun e ↦ indicatorTwo (S e)) '' (O : Set E))

/-- The rank of the open sets. -/
def rank (S : E → Finset V) (O : Finset E) : ℕ := Module.finrank (ZMod 2) (openSpan S O)

variable (S : E → Finset V)

theorem openSpan_mono {O O' : Finset E} (h : O ⊆ O') : openSpan S O ≤ openSpan S O' :=
  Submodule.span_mono (Set.image_mono (coe_subset.2 h))

theorem openSpan_union (O O' : Finset E) : openSpan S (O ∪ O') = openSpan S O ⊔ openSpan S O' := by
  rw [openSpan, coe_union, Set.image_union, Submodule.span_union]
  rfl

theorem openSpan_insert (e : E) (O : Finset E) :
    openSpan S (insert e O) = Submodule.span (ZMod 2) {indicatorTwo (S e)} ⊔ openSpan S O := by
  rw [openSpan, coe_insert, Set.image_insert_eq, Submodule.span_insert]
  rfl

theorem rank_mono {O O' : Finset E} (h : O ⊆ O') : rank S O ≤ rank S O' :=
  Submodule.finrank_mono (openSpan_mono S h)

/-- **The rank is submodular.** -/
theorem rank_union_add_rank_inter_le (O O' : Finset E) :
    rank S (O ∪ O') + rank S (O ∩ O') ≤ rank S O + rank S O' := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (K := ZMod 2) (V := V → ZMod 2)
    (openSpan S O) (openSpan S O')
  have h2 : rank S (O ∩ O') ≤ Module.finrank (ZMod 2) ↥(openSpan S O ⊓ openSpan S O') :=
    Submodule.finrank_mono (le_inf (openSpan_mono S inter_subset_left)
      (openSpan_mono S inter_subset_right))
  rw [← openSpan_union] at h1
  simp only [rank] at h2 ⊢
  omega

theorem rank_insert_of_mem {e : E} {O : Finset E} (h : indicatorTwo (S e) ∈ openSpan S O) :
    rank S (insert e O) = rank S O := by
  rw [rank, openSpan_insert, sup_eq_right.2 ((Submodule.span_singleton_le_iff_mem _ _).2 h)]
  rfl

theorem rank_insert_of_notMem {e : E} {O : Finset E} (h : indicatorTwo (S e) ∉ openSpan S O) :
    rank S (insert e O) = rank S O + 1 := by
  have h0 : indicatorTwo (S e) ≠ 0 := fun h1 ↦ h (h1 ▸ Submodule.zero_mem _)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (K := ZMod 2) (V := V → ZMod 2)
    (Submodule.span (ZMod 2) {indicatorTwo (S e)}) (openSpan S O)
  have h2 : Submodule.span (ZMod 2) {indicatorTwo (S e)} ⊓ openSpan S O = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hx1, hx2⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx1
    rcases zmod_two c with rfl | rfl
    · rw [zero_smul]
    · rw [one_smul] at hx2
      exact (h hx2).elim
  rw [← openSpan_insert, h2, finrank_bot, add_zero, finrank_span_singleton h0] at h1
  rw [rank, h1, add_comm]
  rfl

/-! ### The weight -/

variable (p : E → ℝ)

/-- The product of the probabilities. -/
def bernoulli (O : Finset E) : ℝ := ∏ e, if e ∈ O then p e else 1 - p e

/-- **The weight of a set of open elements.** -/
def weight (O : Finset E) : ℝ := bernoulli p O * (1 / 2) ^ rank S O

variable {S p} {p' : E → ℝ}

theorem bernoulli_nonneg (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (O : Finset E) :
    0 ≤ bernoulli p O := prod_nonneg fun e _ ↦ by
  split_ifs
  exacts [hp e, sub_nonneg.2 (hp1 e)]

theorem weight_nonneg (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (O : Finset E) :
    0 ≤ weight S p O := mul_nonneg (bernoulli_nonneg hp hp1 O) (by positivity)

theorem weight_le_bernoulli (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (O : Finset E) :
    weight S p O ≤ bernoulli p O :=
  mul_le_of_le_one_right (bernoulli_nonneg hp hp1 O) (pow_le_one₀ (by norm_num) (by norm_num))

/-- **One element**: the weights with and without `e`. So `e` is open given the others with the
probability `p` if `S e` is in the span of the open ones, and `(p/2)/(p/2 + 1 - p)` if not. -/
theorem one_sub_mul_weight_insert {e : E} {O : Finset E} (he : e ∉ O) [Decidable
    (indicatorTwo (S e) ∈ openSpan S O)] : (1 - p e) * weight S p (insert e O) =
      p e * (if indicatorTwo (S e) ∈ openSpan S O then 1 else 1 / 2) * weight S p O := by
  have h1 : (1 - p e) * bernoulli p (insert e O) = p e * bernoulli p O := by
    rw [bernoulli, bernoulli, ← mul_prod_erase _ _ (mem_univ e), ← mul_prod_erase _ _ (mem_univ e),
      ite_eq_left (mem_insert_self e O), ite_eq_right he, prod_congr rfl (g := fun i ↦
        if i ∈ O then p i else 1 - p i) fun i hi ↦ by
          simp only [mem_insert, ne_of_mem_erase hi, false_or]]
    ring
  rw [weight, weight, ← mul_assoc, h1]
  split_ifs with h
  · rw [rank_insert_of_mem S h]
    ring
  · rw [rank_insert_of_notMem S h, pow_succ]
    ring

/-! ### The comparison -/

theorem bernoulli_mul_le (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e)
    (a b : Finset E) :
    bernoulli p a * bernoulli p' b ≤ bernoulli p (a ∩ b) * bernoulli p' (a ∪ b) := by
  simp only [bernoulli, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun e _ ↦ ?_) fun e _ ↦ ?_
  · have h1 := hp e
    have h2 := hp1 e
    have h3 := h e
    split_ifs <;> apply mul_nonneg <;> linarith
  · have h1 := hp e
    have h2 := hp1 e
    have h3 := h e
    by_cases ha : e ∈ a <;> by_cases hb : e ∈ b <;> simp only [mem_inter, mem_union, ha, hb,
      and_true, and_false, or_true, or_false, ite_true, ite_false, and_self, or_self, le_refl]
    linarith

theorem half_pow_rank_mul_le (a b : Finset E) : (1 / 2 : ℝ) ^ rank S a * (1 / 2) ^ rank S b ≤
    (1 / 2) ^ rank S (a ∩ b) * (1 / 2) ^ rank S (a ∪ b) := by
  rw [← pow_add, ← pow_add]
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
  have := rank_union_add_rank_inter_le S a b
  omega

/-- **The lattice condition**, for two sets of probabilities. -/
theorem weight_mul_weight_le (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e)
    (a b : Finset E) :
    weight S p a * weight S p' b ≤ weight S p (a ∩ b) * weight S p' (a ∪ b) := by
  have h1 := bernoulli_mul_le hp hp1 h a b
  have h2 := half_pow_rank_mul_le (S := S) a b
  have h3 : 0 ≤ bernoulli p (a ∩ b) * bernoulli p' (a ∪ b) :=
    mul_nonneg (bernoulli_nonneg hp (fun e ↦ (h e).trans (hp1 e)) _)
      (bernoulli_nonneg (fun e ↦ (hp e).trans (h e)) hp1 _)
  have h4 := mul_le_mul h1 h2 (by positivity) h3
  simp only [weight]
  linarith

/-- The inequality of Holley without normalisation. -/
theorem sum_mul_sum_le {F f g : Finset E → ℝ} (hF0 : ∀ O, 0 ≤ F O) (hF : Monotone F)
    (hf : ∀ O, 0 ≤ f O) (hg : ∀ O, 0 ≤ g O) (h : ∀ a b, f a * g b ≤ f (a ∩ b) * g (a ∪ b)) :
    (∑ O, F O * f O) * ∑ O, g O ≤ (∑ O, f O) * ∑ O, F O * g O := by
  refine four_functions_theorem_univ (fun O ↦ F O * f O) g f (fun O ↦ F O * g O)
    (fun O ↦ mul_nonneg (hF0 O) (hf O)) hg hf (fun O ↦ mul_nonneg (hF0 O) (hg O)) fun a b ↦ ?_
  have h1 : F a ≤ F (a ∪ b) := hF subset_union_left
  calc F a * f a * g b = F a * (f a * g b) := by ring
    _ ≤ F (a ∪ b) * (f (a ∩ b) * g (a ∪ b)) :=
      mul_le_mul h1 (h a b) (mul_nonneg (hf a) (hg b)) (hF0 _)
    _ = f (a ∩ b) * (F (a ∪ b) * g (a ∪ b)) := by ring

/-- **Comparison of random clusters** with the factors `A`, `B`. -/
theorem holley {F A B : Finset E → ℝ} (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1)
    (h : ∀ e, p e ≤ p' e) (hF0 : ∀ O, 0 ≤ F O) (hF : Monotone F) (hA : ∀ O, 0 ≤ A O)
    (hB : ∀ O, 0 ≤ B O) (hAB : ∀ a b, A a * B b ≤ A (a ∩ b) * B (a ∪ b)) :
    (∑ O, F O * (A O * weight S p O)) * ∑ O, B O * weight S p' O ≤
      (∑ O, A O * weight S p O) * ∑ O, F O * (B O * weight S p' O) := by
  have hw := weight_nonneg (S := S) hp fun e ↦ (h e).trans (hp1 e)
  have hw' := weight_nonneg (S := S) (fun e ↦ (hp e).trans (h e)) hp1
  refine sum_mul_sum_le hF0 hF (fun O ↦ mul_nonneg (hA O) (hw O))
    (fun O ↦ mul_nonneg (hB O) (hw' O)) fun a b ↦ ?_
  calc _ = (A a * B b) * (weight S p a * weight S p' b) := by ring
    _ ≤ (A (a ∩ b) * B (a ∪ b)) * (weight S p (a ∩ b) * weight S p' (a ∪ b)) :=
      mul_le_mul (hAB a b) (weight_mul_weight_le hp hp1 h a b) (mul_nonneg (hw a) (hw' b))
        (mul_nonneg (hA _) (hB _))
    _ = _ := by ring

/-! ### Revealed elements -/

/-- The condition that the open elements of `R` are those of `η`. -/
def valuesOn (R η : Finset E) (O : Finset E) : ℝ := if O ∩ R = η then 1 else 0

theorem valuesOn_nonneg (R η O : Finset E) : 0 ≤ valuesOn R η O := by
  unfold valuesOn
  split_ifs <;> norm_num

theorem valuesOn_mul_le {R η η' : Finset E} (h : η ⊆ η') (a b : Finset E) :
    valuesOn R η a * valuesOn R η' b ≤ valuesOn R η (a ∩ b) * valuesOn R η' (a ∪ b) := by
  by_cases ha : a ∩ R = η
  · by_cases hb : b ∩ R = η'
    · have h1 : a ∩ b ∩ R = η := by
        rw [inter_inter_distrib_right, ha, hb, inter_eq_left.2 h]
      have h2 : (a ∪ b) ∩ R = η' := by rw [union_inter_distrib_right, ha, hb, union_eq_right.2 h]
      simp only [valuesOn, ha, hb, h1, h2, ite_true, le_refl]
    · simp only [valuesOn, hb, ite_false, mul_zero]
      exact mul_nonneg (valuesOn_nonneg R η _) (valuesOn_nonneg R η' _)
  · simp only [valuesOn, ha, ite_false, zero_mul]
    exact mul_nonneg (valuesOn_nonneg R η _) (valuesOn_nonneg R η' _)

/-- **Conditional laws increase in the revealed values.** `N` is a decreasing condition. -/
theorem sum_mul_le_of_values (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e)
    {R η η' : Finset E} (hη : η ⊆ η') {F N : Finset E → ℝ} (hF0 : ∀ O, 0 ≤ F O) (hF : Monotone F)
    (hN0 : ∀ O, 0 ≤ N O) (hN : Antitone N) :
    (∑ O, F O * (valuesOn R η O * N O * weight S p O)) * ∑ O, valuesOn R η' O * weight S p' O ≤
      (∑ O, valuesOn R η O * N O * weight S p O) *
        ∑ O, F O * (valuesOn R η' O * weight S p' O) := by
  refine holley hp hp1 h hF0 hF (fun O ↦ mul_nonneg (valuesOn_nonneg R η O) (hN0 O))
    (valuesOn_nonneg R η') fun a b ↦ ?_
  calc _ = N a * (valuesOn R η a * valuesOn R η' b) := by ring
    _ ≤ N (a ∩ b) * (valuesOn R η (a ∩ b) * valuesOn R η' (a ∪ b)) :=
      mul_le_mul (hN inter_subset_left) (valuesOn_mul_le hη a b)
        (mul_nonneg (valuesOn_nonneg R η _) (valuesOn_nonneg R η' _)) (hN0 _)
    _ = _ := by ring

/-- **(B1) Domination by independent elements.** Given the values `η` on `R` and any decreasing
condition `N`, the mean of an increasing function `F` is at most that for independent elements
with the same values on `R ∩ K`, where the elements outside `K` are all open. For a function of the
elements of `K` this is the mean for independent elements in `K`. -/
theorem sum_mul_le_independent (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (K : Finset E)
    {R η : Finset E} {F N : Finset E → ℝ} (hF0 : ∀ O, 0 ≤ F O) (hF : Monotone F)
    (hN0 : ∀ O, 0 ≤ N O) (hN : Antitone N) :
    (∑ O, F O * (valuesOn R η O * N O * weight S p O)) *
        ∑ O, valuesOn (R ∩ K) (η ∩ K) O * bernoulli (fun e ↦ if e ∈ K then p e else 1) O ≤
      (∑ O, valuesOn R η O * N O * weight S p O) *
        ∑ O, F O * (valuesOn (R ∩ K) (η ∩ K) O *
          bernoulli (fun e ↦ if e ∈ K then p e else 1) O) := by
  set q : E → ℝ := fun e ↦ if e ∈ K then p e else 1 with hq
  have hpq : ∀ e, p e ≤ q e := fun e ↦ by
    rw [hq]
    dsimp only
    split_ifs
    exacts [le_rfl, hp1 e]
  have hq1 : ∀ e, q e ≤ 1 := fun e ↦ by
    rw [hq]
    dsimp only
    split_ifs
    exacts [hp1 e, le_rfl]
  have hw := weight_nonneg (S := S) hp hp1
  have hb := bernoulli_nonneg (fun e ↦ (hp e).trans (hpq e)) hq1
  refine sum_mul_sum_le hF0 hF
    (fun O ↦ mul_nonneg (mul_nonneg (valuesOn_nonneg R η O) (hN0 O)) (hw O))
    (fun O ↦ mul_nonneg (valuesOn_nonneg _ _ O) (hb O)) fun a b ↦ ?_
  have h1 : weight S p a * bernoulli q b ≤ weight S p (a ∩ b) * bernoulli q (a ∪ b) := by
    have h2 := bernoulli_mul_le hp hq1 hpq a b
    have h3 : (1 / 2 : ℝ) ^ rank S a ≤ (1 / 2) ^ rank S (a ∩ b) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (rank_mono S inter_subset_left)
    have h4 := mul_le_mul h2 h3 (by positivity) (mul_nonneg (bernoulli_nonneg hp hp1 _) (hb _))
    simp only [weight]
    linarith
  by_cases hzero : bernoulli q b = 0
  · rw [hzero, mul_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (valuesOn_nonneg _ _ _) (hN0 _)) (hw _))
      (mul_nonneg (valuesOn_nonneg _ _ _) (hb _))
  · -- all elements outside `K` are open in `b`
    have hKb : ∀ e, e ∉ K → e ∈ b := fun e he ↦ by
      by_contra heb
      refine hzero (prod_eq_zero (mem_univ e) ?_)
      rw [ite_eq_right heb, hq]
      dsimp only
      rw [ite_eq_right he, sub_self]
    have h2 : valuesOn R η a * valuesOn (R ∩ K) (η ∩ K) b ≤
        valuesOn R η (a ∩ b) * valuesOn (R ∩ K) (η ∩ K) (a ∪ b) := by
      by_cases ha : a ∩ R = η
      · by_cases hbK : b ∩ (R ∩ K) = η ∩ K
        · have h3 : a ∩ b ∩ R = η := by
            rw [← ha]
            ext e
            simp only [mem_inter]
            constructor
            · rintro ⟨⟨h4, -⟩, h5⟩
              exact ⟨h4, h5⟩
            · rintro ⟨h4, h5⟩
              refine ⟨⟨h4, ?_⟩, h5⟩
              by_cases heK : e ∈ K
              · have h6 : e ∈ η ∩ K := mem_inter.2 ⟨ha ▸ mem_inter.2 ⟨h4, h5⟩, heK⟩
                rw [← hbK] at h6
                exact (mem_inter.1 h6).1
              · exact hKb e heK
          have h4 : (a ∪ b) ∩ (R ∩ K) = η ∩ K := by
            rw [union_inter_distrib_right, hbK, ← inter_assoc, ha, union_self]
          simp only [valuesOn, ha, hbK, h3, h4, ite_true, le_refl]
        · simp only [valuesOn, hbK, ite_false, mul_zero]
          exact mul_nonneg (valuesOn_nonneg R η _) (valuesOn_nonneg _ _ _)
      · simp only [valuesOn, ha, ite_false, zero_mul]
        exact mul_nonneg (valuesOn_nonneg R η _) (valuesOn_nonneg _ _ _)
    calc _ = N a * ((valuesOn R η a * valuesOn (R ∩ K) (η ∩ K) b) *
          (weight S p a * bernoulli q b)) := by ring
      _ ≤ N (a ∩ b) * ((valuesOn R η (a ∩ b) * valuesOn (R ∩ K) (η ∩ K) (a ∪ b)) *
          (weight S p (a ∩ b) * bernoulli q (a ∪ b))) :=
        mul_le_mul (hN inter_subset_left) (mul_le_mul h2 h1 (mul_nonneg (hw _) (hb _))
          (mul_nonneg (valuesOn_nonneg _ _ _) (valuesOn_nonneg _ _ _)))
          (mul_nonneg (mul_nonneg (valuesOn_nonneg _ _ _) (valuesOn_nonneg _ _ _))
            (mul_nonneg (hw _) (hb _))) (hN0 _)
      _ = _ := by ring

/-- **(B2) The law with the elements of `K` closed is the smallest.** `N` is any condition on the
elements of `K`, for instance their values; `R` is a set of revealed elements outside `K`, with
fewer open ones on the left side. -/
theorem sum_closed_mul_le (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (K : Finset E)
    {R η η' : Finset E} (hη : η ⊆ η') {F N : Finset E → ℝ} (hF0 : ∀ O, 0 ≤ F O) (hF : Monotone F)
    (hN0 : ∀ O, 0 ≤ N O) (hN : ∀ O O', O ∩ K = O' ∩ K → N O = N O') :
    (∑ O, F O * (valuesOn R η O * weight S (fun e ↦ if e ∈ K then 0 else p e) O)) *
        ∑ O, valuesOn R η' O * N O * weight S p O ≤
      (∑ O, valuesOn R η O * weight S (fun e ↦ if e ∈ K then 0 else p e) O) *
        ∑ O, F O * (valuesOn R η' O * N O * weight S p O) := by
  set q : E → ℝ := fun e ↦ if e ∈ K then 0 else p e with hq
  have hq0 : ∀ e, 0 ≤ q e := fun e ↦ by
    rw [hq]
    dsimp only
    split_ifs
    exacts [le_rfl, hp e]
  have hqp : ∀ e, q e ≤ p e := fun e ↦ by
    rw [hq]
    dsimp only
    split_ifs
    exacts [hp e, le_rfl]
  have hw := weight_nonneg (S := S) hp hp1
  have hw' := weight_nonneg (S := S) hq0 fun e ↦ (hqp e).trans (hp1 e)
  refine sum_mul_sum_le hF0 hF (fun O ↦ mul_nonneg (valuesOn_nonneg R η O) (hw' O))
    (fun O ↦ mul_nonneg (mul_nonneg (valuesOn_nonneg R η' O) (hN0 O)) (hw O)) fun a b ↦ ?_
  by_cases hzero : weight S q a = 0
  · rw [hzero, mul_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (valuesOn_nonneg _ _ _) (hw' _))
      (mul_nonneg (mul_nonneg (valuesOn_nonneg _ _ _) (hN0 _)) (hw _))
  · -- no element of `K` is open in `a`
    have hKa : ∀ e ∈ K, e ∉ a := fun e he hea ↦ by
      refine hzero ?_
      rw [weight, bernoulli, prod_eq_zero (mem_univ e), zero_mul]
      rw [ite_eq_left hea, hq]
      dsimp only
      rw [ite_eq_left he]
    have h1 : N (a ∪ b) = N b := hN _ _ (by
      ext e
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h2 | h2, h3⟩
        · exact (hKa e h3 h2).elim
        · exact ⟨h2, h3⟩
      · rintro ⟨h2, h3⟩
        exact ⟨.inr h2, h3⟩)
    calc _ = N b * ((valuesOn R η a * valuesOn R η' b) * (weight S q a * weight S p b)) := by ring
      _ ≤ N b * ((valuesOn R η (a ∩ b) * valuesOn R η' (a ∪ b)) *
          (weight S q (a ∩ b) * weight S p (a ∪ b))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (valuesOn_mul_le hη a b)
          (weight_mul_weight_le hq0 hp1 hqp a b) (mul_nonneg (hw' _) (hw _))
          (mul_nonneg (valuesOn_nonneg _ _ _) (valuesOn_nonneg _ _ _))) (hN0 _)
      _ = _ := by
        rw [h1]
        ring

/-! ### The representation -/

/-- The condition that the products of the spins in the open sets are one. -/
def compatible (S : E → Finset V) (O : Finset E) (σ : V → ℤˣ) : ℝ :=
  ∏ e ∈ O, if spin (S e) σ = 1 then 1 else 0

theorem half_one_add_spin (A : Finset V) (σ : V → ℤˣ) :
    (if spin A σ = 1 then 1 else 0 : ℝ) = 1 / 2 * (1 + spin A σ) := by
  rcases spin_eq A σ with h | h <;> rw [h] <;> norm_num

open scoped Classical in
/-- **The sum over the compatible spins**: a character has the sum zero, unless it is in the span
of the open sets. -/
theorem sum_chi_mul_compatible (O : Finset E) (α : V → ZMod 2) :
    ∑ σ, chi α σ * compatible S O σ = Fintype.card (V → ℤˣ) *
      ((if α ∈ openSpan S O then 1 else 0) * (1 / 2) ^ rank S O) := by
  induction O using Finset.induction_on generalizing α with
  | empty =>
    have h1 : openSpan S (∅ : Finset E) = ⊥ := by
      rw [openSpan, coe_empty, Set.image_empty, Submodule.span_empty]
    have h2 : rank S (∅ : Finset E) = 0 := by rw [rank, h1, finrank_bot]
    simp only [compatible, prod_empty, mul_one, h1, h2, pow_zero, Submodule.mem_bot, sum_chi]
    split_ifs <;> simp
  | insert e O he ih =>
    set β := indicatorTwo (S e) with hβ
    have h1 : ∑ σ, chi α σ * compatible S (insert e O) σ =
        1 / 2 * (∑ σ, chi α σ * compatible S O σ + ∑ σ, chi (α + β) σ * compatible S O σ) := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun σ _ ↦ ?_
      rw [compatible, prod_insert he, half_one_add_spin, chi_add, hβ, chi_indicatorTwo, compatible]
      ring
    have hββ : β + β = 0 := funext fun v ↦ zmod_two_add_self _
    have hback : α + β + β = α := by rw [add_assoc, hββ, add_zero]
    rw [h1, ih, ih]
    by_cases h : β ∈ openSpan S O
    · have h2 : α + β ∈ openSpan S O ↔ α ∈ openSpan S O :=
        ⟨fun h3 ↦ hback ▸ Submodule.add_mem _ h3 h, fun h3 ↦ Submodule.add_mem _ h3 h⟩
      have h3 : α ∈ openSpan S (insert e O) ↔ α ∈ openSpan S O := by
        rw [openSpan_insert, sup_eq_right.2 ((Submodule.span_singleton_le_iff_mem _ _).2 h)]
      rw [rank_insert_of_mem S h]
      simp only [h2, h3]
      ring
    · have h3 : α ∈ openSpan S (insert e O) ↔ α ∈ openSpan S O ∨ α + β ∈ openSpan S O := by
        rw [openSpan_insert, Submodule.mem_sup]
        constructor
        · rintro ⟨x, hx, y, hy, rfl⟩
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
          rcases zmod_two c with rfl | rfl
          · exact .inl (by rwa [zero_smul, zero_add])
          · refine .inr ?_
            rw [one_smul, add_right_comm, hββ, zero_add]
            exact hy
        · rintro (h4 | h4)
          · exact ⟨0, Submodule.zero_mem _, α, h4, zero_add _⟩
          · exact ⟨β, Submodule.mem_span_singleton_self _, α + β, h4, by
              rw [add_comm, hback]⟩
      have h4 : ¬ (α ∈ openSpan S O ∧ α + β ∈ openSpan S O) := fun h5 ↦ h (by
        have h6 := Submodule.add_mem _ h5.1 h5.2
        have hαα : α + α = 0 := funext fun v ↦ zmod_two_add_self _
        rwa [← add_assoc, hαα, zero_add] at h6)
      rw [rank_insert_of_notMem S h, pow_succ]
      simp only [h3]
      by_cases a1 : α ∈ openSpan S O <;> by_cases a2 : α + β ∈ openSpan S O
      · exact (h4 ⟨a1, a2⟩).elim
      all_goals
        simp only [a1, a2, ite_true, ite_false, or_true, or_false]
        ring

theorem bernoulli_eq (p : E → ℝ) (O : Finset E) :
    bernoulli p O = (∏ e ∈ O, p e) * ∏ e ∈ univ \ O, (1 - p e) := by
  rw [bernoulli, prod_ite, filter_mem_eq_inter, univ_inter]
  congr 1
  refine prod_congr ?_ fun _ _ ↦ rfl
  ext e
  simp

/-- The weight of the spins as a sum over the open sets. -/
theorem coupledWeight_eq_sum {t : E → ℝ} (ht : ∀ e, 0 ≤ t e) (σ : V → ℤˣ) :
    coupledWeight S t σ = (∏ e, (1 + t e)) *
      ∑ O, bernoulli (fun e ↦ 2 * t e / (1 + t e)) O * compatible S O σ := by
  set p : E → ℝ := fun e ↦ 2 * t e / (1 + t e) with hp
  have h1 : ∀ e, 1 + t e * spin (S e) σ =
      (1 + t e) * (p e * (if spin (S e) σ = 1 then 1 else 0) + (1 - p e)) := fun e ↦ by
    have h2 : 1 + t e ≠ 0 := by linarith [ht e]
    rw [hp]
    rcases spin_eq (S e) σ with h | h
    · rw [h, ite_eq_left rfl]
      field_simp
      ring
    · rw [h, ite_eq_right (by norm_num)]
      field_simp
      ring
  rw [coupledWeight, prod_congr rfl fun e _ ↦ h1 e, prod_mul_distrib]
  congr 1
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun O _ ↦ ?_
  rw [prod_mul_distrib, bernoulli_eq, compatible]
  ring

open scoped Classical in
/-- **The representation by random clusters.** The mean of the product of the spins in `A` is the
probability that `A` is in the span of the open sets, for `p = 2t/(1 + t)`. -/
theorem sum_spin_mul_coupledWeight {t : E → ℝ} (ht : ∀ e, 0 ≤ t e) (A : Finset V) :
    ∑ σ, spin A σ * coupledWeight S t σ = Fintype.card (V → ℤˣ) * (∏ e, (1 + t e)) *
      ∑ O, (if indicatorTwo A ∈ openSpan S O then 1 else 0) *
        weight S (fun e ↦ 2 * t e / (1 + t e)) O := by
  have h1 : ∀ σ, spin A σ * coupledWeight S t σ = ∑ O, (∏ e, (1 + t e)) *
      bernoulli (fun e ↦ 2 * t e / (1 + t e)) O * (chi (indicatorTwo A) σ * compatible S O σ) :=
    fun σ ↦ by
      rw [coupledWeight_eq_sum ht, chi_indicatorTwo, mul_sum, mul_sum]
      exact sum_congr rfl fun O _ ↦ by ring
  simp only [h1]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun O _ ↦ ?_
  rw [← mul_sum, sum_chi_mul_compatible, weight]
  ring

theorem sum_coupledWeight_eq {t : E → ℝ} (ht : ∀ e, 0 ≤ t e) :
    ∑ σ, coupledWeight S t σ = Fintype.card (V → ℤˣ) * (∏ e, (1 + t e)) *
      ∑ O, weight S (fun e ↦ 2 * t e / (1 + t e)) O := by
  classical
  have h1 := sum_spin_mul_coupledWeight (S := S) ht ∅
  have h2 : indicatorTwo (∅ : Finset V) = 0 := funext fun v ↦ by simp [indicatorTwo]
  simpa only [spin_empty, one_mul, h2, Submodule.zero_mem, ite_true] using h1

open scoped Classical in
/-- **The mean of a product of spins is a probability.** -/
theorem coupledMean_eq {t : E → ℝ} (ht : ∀ e, 0 ≤ t e) (A : Finset V) :
    coupledMean S t (spin A) = (∑ O, (if indicatorTwo A ∈ openSpan S O then 1 else 0) *
      weight S (fun e ↦ 2 * t e / (1 + t e)) O) /
        ∑ O, weight S (fun e ↦ 2 * t e / (1 + t e)) O := by
  have h1 : (Fintype.card (V → ℤˣ) : ℝ) * ∏ e, (1 + t e) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (prod_ne_zero_iff.2 fun e _ ↦ by linarith [ht e])
  rw [coupledMean, sum_spin_mul_coupledWeight ht, sum_coupledWeight_eq ht, mul_div_mul_left _ _ h1]

theorem two_mul_div_mem {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ 2 * t / (1 + t) ∧ 2 * t / (1 + t) ≤ 1 := by
  have h : 0 < 1 + t := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_one h]
  linarith

theorem sum_weight_pos {t : E → ℝ} (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) :
    0 < ∑ O, weight S (fun e ↦ 2 * t e / (1 + t e)) O := by
  have h1 := sum_coupledWeight_pos (S := S) ht ht1
  rw [sum_coupledWeight_eq ht] at h1
  have h2 : 0 < (Fintype.card (V → ℤˣ) : ℝ) * ∏ e, (1 + t e) :=
    mul_pos (Nat.cast_pos.2 Fintype.card_pos) (prod_pos fun e _ ↦ by linarith [ht e])
  exact pos_of_mul_pos_right h1 h2.le

/-! ### Relation to the weights with subgroups -/

/-- The configurations in which the product of the spins in `A` is one. -/
def evenOn (A : Finset V) : Subgroup (V → ℤˣ) where
  carrier := {σ | spin A σ = 1}
  one_mem' := by simp [spin]
  mul_mem' {σ τ} h h' := by
    change spin A (σ * τ) = 1
    rw [spin_mul, show spin A σ = 1 from h, show spin A τ = 1 from h', one_mul]
  inv_mem' {σ} h := by
    change spin A σ⁻¹ = 1
    rwa [show σ⁻¹ = σ from funext fun v ↦ Int.units_inv_eq_self _]

theorem card_comp_evenOn (O : Finset E) :
    (Nat.card (RandomCluster.comp (fun e ↦ evenOn (S e)) ⊤ O) : ℝ) =
      Fintype.card (V → ℤˣ) * (1 / 2) ^ rank S O := by
  classical
  have h1 := sum_chi_mul_compatible (S := S) O 0
  have h2 : ∀ σ : V → ℤˣ, chi 0 σ * compatible S O σ =
      if σ ∈ RandomCluster.comp (fun e ↦ evenOn (S e)) ⊤ O then 1 else 0 := fun σ ↦ by
    have h3 : chi (0 : V → ZMod 2) σ = 1 := by simp [chi]
    rw [h3, one_mul, compatible, prod_boole]
    simp only [RandomCluster.mem_comp, Subgroup.mem_top, true_and]
    split_ifs with a b b
    exacts [rfl, (b a).elim, (a b).elim, rfl]
  simp only [h2, Submodule.zero_mem, ite_true, one_mul, sum_boole] at h1
  rw [← h1, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **The weight with the rank and the weight with subgroups** of `LGTLean/Net/RandomCluster.lean`
for `p < 1`. -/
theorem weight_eq_randomCluster (hp1 : ∀ e, p e < 1) (O : Finset E) :
    Fintype.card (V → ℤˣ) * weight S p O = (∏ e, (1 - p e)) *
      RandomCluster.weight (fun e ↦ evenOn (S e)) (fun e ↦ p e / (1 - p e)) ⊤ O := by
  have h1 : bernoulli p O = (∏ e, (1 - p e)) * ∏ e ∈ O, p e / (1 - p e) := by
    rw [bernoulli_eq, prod_div_distrib, ← prod_sdiff (subset_univ O)]
    have h2 : ∏ e ∈ O, (1 - p e) ≠ 0 := prod_ne_zero_iff.2 fun e _ ↦ by linarith [hp1 e]
    field_simp
  rw [weight, RandomCluster.weight, card_comp_evenOn, h1]
  ring

end LGT.SpinClusters

end
