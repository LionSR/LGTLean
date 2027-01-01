/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DualClusters
import LGTLean.Net.DistinctClusters
import LGTLean.Net.JoinedExcess
import Mathlib.Algebra.CharP.Two
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# The dual correlation of the mean of a plaquette

Let `S p` be the sets of links of plaquettes `p`, and let each `p` also be a bond of a graph on `W`
from `src p` to `dst p`. The sets are **exact on** `A` (`LGT.SpinClusters.IsExactOn`) if a subset of
`A` has no boundary exactly when it is the part in `A` of a cut of the graph.

* `LGT.SpinClusters.coupledMean_eq_dual`: for couplings `t_p` that vanish outside of `A` and at the
  plaquette `i`, the mean of the product of the spins in `S i` is `(1 - M)/(1 + M)`, where `M` is
  the correlation of the spins at the two ends of `i` in the Ising model on `W` with the couplings
  `(1 - t_p)/(1 + t_p)` for `p ∈ A`, `p ≠ i`, and zero for all other bonds.
* `LGT.Ising.mean_pair_sub_le`: if all bonds at one vertex `o` of an Ising model are taken away, the
  correlation of `x` and `y` decreases by at most the correlation of `x` and `o`.
* `LGT.SpinClusters.coupledMean_sub_le_dual`: so the means of the spins of `i` for two systems that
  have dual models with and without the vertex `o` differ by at most twice this correlation.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.RandomCluster

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

variable {W E : Type*} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E] {src dst : E → W}

/-- A vertex joined to `o` for the spin `+1` at `o` is joined to `o` for free spins. -/
theorem trivOn_plus_le (x o : W) (ω : Finset E) :
    trivOn (at' x) (comp (equalEnds src dst) (plus {o}) ω) ≤
      trivOn (at' x * at' o) (comp (equalEnds src dst) ⊤ ω) := by
  by_cases h : ∀ σ ∈ comp (equalEnds src dst) (plus {o}) ω, at' x σ = 1
  swap
  · rw [show trivOn (at' x) (comp (equalEnds src dst) (plus {o}) ω) = 0 from ite_eq_right h]
    exact trivOn_nonneg _ _
  refine (trivOn_le_one _ _).trans (le_of_eq (Eq.symm (ite_eq_left fun σ hσ ↦ ?_)))
  have h2 := (mem_comp.1 hσ).2
  rcases Int.units_eq_one_or (σ o) with h1 | h1
  · have h3 : σ x = 1 := h σ (mem_comp.2 ⟨fun b hb ↦ by rw [mem_singleton.1 hb, h1], h2⟩)
    change σ x * σ o = 1
    rw [h1, h3, one_mul]
  · have h3 : (-σ) x = 1 := h (-σ) (mem_comp.2 ⟨fun b hb ↦ by
      rw [mem_singleton.1 hb, Pi.neg_apply, h1, neg_neg], fun e he ↦ by
        have h4 : σ (src e) = σ (dst e) := h2 e he
        change (-σ) (src e) = (-σ) (dst e)
        rw [Pi.neg_apply, Pi.neg_apply, h4]⟩)
    change σ x * σ o = 1
    rw [Pi.neg_apply] at h3
    rw [h1, mul_neg, mul_one, h3]

/-- **A vertex without its bonds.** If the couplings of all bonds at `o` are set to zero, the
correlation of `x` and `y` decreases by at most the correlation of `x` and `o`. -/
theorem mean_pair_sub_le {t : E → ℝ} (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1) (o x y : W) :
    mean src dst t (fun σ ↦ spin {x} σ * spin {y} σ) -
      mean src dst (fun e ↦ if src e ≠ o ∧ dst e ≠ o then t e else 0)
        (fun σ ↦ spin {x} σ * spin {y} σ) ≤
          mean src dst t fun σ ↦ spin {x} σ * spin {o} σ := by
  classical
  set a : E → ℝ := fun e ↦ 2 * t e / (1 - t e) with ha
  have h1t : ∀ e, 0 < 1 - t e := fun e ↦ sub_pos.2 (ht1 e)
  have ha0 : ∀ e, 0 ≤ a e := fun e ↦ div_nonneg (by linarith [ht e]) (h1t e).le
  have ha1 : ∀ e, a e * (1 - t e) = 2 * t e := fun e ↦ div_mul_cancel₀ _ (h1t e).ne'
  have hin : ∀ e, Ising.inner src dst {o}ᶜ a e = if src e ≠ o ∧ dst e ≠ o then a e else 0 :=
    fun e ↦ by
      unfold Ising.inner
      refine if_congr ?_ rfl rfl
      simp only [Inside, mem_compl, mem_singleton]
  rw [mean_pair_eq_clusterMean ht1 ha1, mean_pair_eq_clusterMean ht1 ha1,
    mean_pair_eq_clusterMean (a := Ising.inner src dst {o}ᶜ a) (fun e ↦ by
      split_ifs
      exacts [ht1 e, one_pos]) fun e ↦ by
      rw [hin]
      split_ifs
      exacts [ha1 e, by ring]]
  have hw0 := RandomCluster.weight_nonneg (K := equalEnds src dst) ha0 (plus {o})
  have hZ := RandomCluster.sum_weight_pos (K := equalEnds src dst) ha0 (plus {o})
  have h1 : clusterMean src dst a ⊤ (at' x * at' y) ≤
      clusterMean src dst a (plus {o}) (at' x * at' y) := by
    rw [clusterMean, clusterMean]
    simp only [weight_top o, mul_left_comm _ (2 : ℝ), ← mul_sum]
    rw [mul_div_mul_left _ _ two_ne_zero]
    refine div_le_div_of_nonneg_right (sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_right
      (trivOn_anti _ fun σ hσ ↦ mem_comp.2 ⟨Subgroup.mem_top _, (mem_comp.1 hσ).2⟩) (hw0 ω)) hZ.le
  have h2 : clusterMean src dst a (plus {o}) (at' x) ≤
      clusterMean src dst a ⊤ (at' x * at' o) := by
    rw [clusterMean, clusterMean]
    simp only [weight_top o, mul_left_comm _ (2 : ℝ), ← mul_sum]
    rw [mul_div_mul_left _ _ two_ne_zero]
    exact div_le_div_of_nonneg_right (sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_right
      (trivOn_plus_le x o ω) (hw0 ω)) hZ.le
  linarith [clusterMean_pair_le (src := src) (dst := dst) ha0 {o} x y]

end LGT.Ising

namespace LGT.SpinClusters

open LGT.Ising

variable {V P W : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype W]
  [DecidableEq W]

/-- **Exactness on a set** `A` of plaquettes: the subsets of `A` without boundary are the parts in
`A` of the cuts of the dual graph. -/
def IsExactOn (A : Finset P) (S : P → Finset V) (src dst : P → W) : Prop :=
  ∀ f : P → ZMod 2, (∀ p ∉ A, f p = 0) →
    (chainBoundary S f = 0 ↔ ∃ g : W → ZMod 2, ∀ p ∈ A, f p = g (src p) + g (dst p))

variable {A : Finset P} {S : P → Finset V} {src dst : P → W}

/-- The part in `A` of a cut. -/
def cutOn (A : Finset P) (src dst : P → W) (g : W → ZMod 2) (p : P) : ZMod 2 :=
  if p ∈ A then g (src p) + g (dst p) else 0

theorem cutOn_add (g g' : W → ZMod 2) :
    cutOn A src dst (g + g') = cutOn A src dst g + cutOn A src dst g' := funext fun p ↦ by
  simp only [cutOn, Pi.add_apply]
  split_ifs <;> ring

/-- A sum over all cuts as a sum over the sets without boundary. -/
theorem sum_cutOn (h : IsExactOn A S src dst) (G : (P → ZMod 2) → ℝ)
    (hG : ∀ f, (∃ p ∉ A, f p ≠ 0) → G f = 0) :
    ∑ g, G (cutOn A src dst g) =
      (univ.filter fun g : W → ZMod 2 ↦ cutOn A src dst g = 0).card *
        ∑ f with chainBoundary S f = 0, G f := by
  have hself : ∀ g : W → ZMod 2, g + g = 0 := fun g ↦ funext fun _ ↦ CharTwo.add_self_eq_zero _
  have hmaps : ∀ g ∈ (univ : Finset (W → ZMod 2)), cutOn A src dst g ∈
      univ.filter fun f : P → ZMod 2 ↦ chainBoundary S f = 0 := fun g _ ↦
    mem_filter.2 ⟨mem_univ _, (h _ fun p hp ↦ ite_eq_right hp).2 ⟨g, fun p hp ↦ ite_eq_left hp⟩⟩
  rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
  refine sum_congr rfl fun f hf ↦ ?_
  rw [sum_congr rfl fun g hg ↦ by rw [(mem_filter.1 hg).2], sum_const, nsmul_eq_mul]
  by_cases hA : ∃ p ∉ A, f p ≠ 0
  · rw [hG f hA, mul_zero, mul_zero]
  push Not at hA
  obtain ⟨g₀, hg₀⟩ := (h f hA).1 (mem_filter.1 hf).2
  have hdg : cutOn A src dst g₀ = f := funext fun p ↦ by
    by_cases hp : p ∈ A
    · rw [cutOn, ite_eq_left hp, hg₀ p hp]
    · rw [cutOn, ite_eq_right hp, hA p hp]
  have hff : f + f = 0 := funext fun _ ↦ CharTwo.add_self_eq_zero _
  have hback : ∀ g : W → ZMod 2, g + g₀ + g₀ = g := fun g ↦ by rw [add_assoc, hself, add_zero]
  congr 2
  refine card_bij' (fun g _ ↦ g + g₀) (fun g _ ↦ g + g₀) (fun g hg ↦ ?_) (fun g hg ↦ ?_)
    (fun g _ ↦ hback g) fun g _ ↦ hback g
  · exact mem_filter.2 ⟨mem_univ _, by rw [cutOn_add, (mem_filter.1 hg).2, hdg, hff]⟩
  · exact mem_filter.2 ⟨mem_univ _, by rw [cutOn_add, (mem_filter.1 hg).2, hdg, zero_add]⟩

/-- The couplings of the dual model without the bond `i`. -/
def dualCoupling (A : Finset P) (t : P → ℝ) (i p : P) : ℝ :=
  if p ∈ A ∧ p ≠ i then (1 - t p) / (1 + t p) else 0

theorem dualCoupling_nonneg {t : P → ℝ} (ht : ∀ p, 0 ≤ t p) (ht1 : ∀ p, t p ≤ 1) (i p : P) :
    0 ≤ dualCoupling A t i p := by
  unfold dualCoupling
  split_ifs
  exacts [div_nonneg (sub_nonneg.2 (ht1 p)) (by linarith [ht p]), le_rfl]

theorem dualCoupling_le_one {t : P → ℝ} (ht : ∀ p, 0 ≤ t p) (i p : P) :
    dualCoupling A t i p ≤ 1 := by
  unfold dualCoupling
  split_ifs
  · rw [div_le_one (by linarith [ht p])]
    linarith [ht p]
  · exact zero_le_one

/-- **The mean of a plaquette as a dual correlation.** -/
theorem coupledMean_eq_dual (h : IsExactOn A S src dst) {t : P → ℝ} (ht : ∀ p, 0 ≤ t p)
    (ht1 : ∀ p, t p ≤ 1) (htA : ∀ p ∉ A, t p = 0) {i : P} (hiA : i ∈ A) (hi : t i = 0) :
    coupledMean S t (spin (S i)) =
      (1 - mean src dst (dualCoupling A t i)
        (fun s ↦ spin {src i} s * spin {dst i} s)) /
        (1 + mean src dst (dualCoupling A t i)
          fun s ↦ spin {src i} s * spin {dst i} s) := by
  classical
  -- the weight of a chain without the factor of `i`
  set w : (P → ZMod 2) → ℝ := fun f ↦ ∏ p ∈ univ.erase i, chainWeight (t p) (f p) with hw
  have hprod : ∀ f, ∏ p, chainWeight (t p) (f p) = if f i = 0 then w f else 0 := fun f ↦ by
    rw [← mul_prod_erase univ _ (mem_univ i), hi, chainWeight]
    split_ifs <;> simp [hw]
  have hD : chainSum S t 0 = ∑ f with chainBoundary S f = 0, if f i = 0 then w f else 0 :=
    sum_congr rfl fun f _ ↦ hprod f
  have hN : chainSum S t (indicatorTwo (S i)) =
      ∑ f with chainBoundary S f = 0, if f i = 1 then w f else 0 := by
    have hcb : ∀ f, chainBoundary S (f + Pi.single i 1) = chainBoundary S f + indicatorTwo (S i) :=
      fun f ↦ by
        simp only [chainBoundary, Pi.add_apply, add_smul, sum_add_distrib]
        congr 1
        rw [sum_eq_single i (fun p _ hp ↦ by rw [Pi.single_eq_of_ne hp, zero_smul])
          fun h ↦ (h (mem_univ i)).elim, Pi.single_eq_same, one_smul]
    have h2 : ∀ β : V → ZMod 2, β + β = 0 := fun β ↦ funext fun _ ↦ CharTwo.add_self_eq_zero _
    have h3 : ∀ f : P → ZMod 2, f + Pi.single i 1 + Pi.single i 1 = f := fun f ↦ by
      rw [add_assoc, show (Pi.single i 1 + Pi.single i 1 : P → ZMod 2) = 0 from
        funext fun _ ↦ CharTwo.add_self_eq_zero _, add_zero]
    refine sum_bij' (fun f _ ↦ f + Pi.single i 1) (fun f _ ↦ f + Pi.single i 1)
      (fun f hf ↦ mem_filter.2 ⟨mem_univ _, by rw [hcb, (mem_filter.1 hf).2, h2]⟩)
      (fun f hf ↦ mem_filter.2 ⟨mem_univ _, by rw [hcb, (mem_filter.1 hf).2, zero_add]⟩)
      (fun f _ ↦ h3 f) (fun f _ ↦ h3 f) fun f _ ↦ ?_
    rw [hprod]
    have h4 : w (f + Pi.single i 1) = w f := prod_congr rfl fun p hp ↦ by
      rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase hp), add_zero]
    rw [h4, Pi.add_apply, Pi.single_eq_same]
    refine if_congr ?_ rfl rfl
    generalize f i = a
    revert a
    decide
  -- the weight of a cut
  set u := dualCoupling A t i with hu
  set c : ℝ := ∏ p ∈ univ.erase i, if p ∈ A then (1 + t p) / 2 else 1 with hc
  have hc0 : 0 < c := prod_pos fun p _ ↦ by
    split_ifs
    exacts [by linarith [ht p], one_pos]
  have hcut : ∀ g : W → ZMod 2, w (cutOn A src dst g) =
      c * Ising.weight src dst u fun v ↦ signTwo (g v) := fun g ↦ by
    rw [weight_apply, ← mul_prod_erase univ _ (mem_univ i), hu, dualCoupling,
      ite_eq_right fun h ↦ h.2 rfl, zero_mul, add_zero, one_mul, hc, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp ↦ ?_
    by_cases hpA : p ∈ A
    · rw [cutOn, ite_eq_left hpA, ite_eq_left hpA, dualCoupling,
        ite_eq_left ⟨hpA, ne_of_mem_erase hp⟩, chainWeight_eq (ht p), signTwo_add, bond_apply]
      simp only [sgnR, Units.val_mul, Int.cast_mul]
    · rw [cutOn, ite_eq_right hpA, ite_eq_right hpA, dualCoupling,
        ite_eq_right fun h ↦ hpA h.1, zero_mul, add_zero, one_mul, chainWeight, ite_eq_left rfl]
  have hw0 : ∀ f, (∃ p ∉ A, f p ≠ 0) → w f = 0 := fun f ⟨p, hp, hfp⟩ ↦
    prod_eq_zero (mem_erase.2 ⟨fun h ↦ hp (by rwa [h]), mem_univ p⟩) (by
      rw [htA p hp, chainWeight, ite_eq_right hfp])
  set k : ℝ := ((univ.filter fun g : W → ZMod 2 ↦ cutOn A src dst g = 0).card : ℝ) with hk
  have hk0 : 0 < k := Nat.cast_pos.2 (card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, funext fun p ↦ by
    simp [cutOn]⟩⟩)
  set Z := ∑ s, Ising.weight src dst u s with hZ
  set Y := ∑ s, spin {src i} s * spin {dst i} s * Ising.weight src dst u s with hY
  have hsum : ∀ (a : ZMod 2) (ε : ℝ), (∀ x y : ZMod 2, (if x + y = a then (1 : ℝ) else 0) =
      (1 + ε * (sgnR (signTwo x) * sgnR (signTwo y))) / 2) →
      k * ∑ f with chainBoundary S f = 0, (if f i = a then w f else 0) = c / 2 * (Z + ε * Y) :=
    fun a ε hε ↦ by
      rw [hk, ← sum_cutOn h (fun f ↦ if f i = a then w f else 0) fun f hf ↦ by
        rw [hw0 f hf, ite_self]]
      have h1 : ∀ g : W → ZMod 2, (if cutOn A src dst g i = a then w (cutOn A src dst g) else 0) =
          (fun s ↦ c / 2 * (Ising.weight src dst u s + ε * (spin {src i} s * spin {dst i} s *
            Ising.weight src dst u s))) ((signEquivTwo W).symm g) := fun g ↦ by
        have h2 : (signEquivTwo W).symm g = fun v ↦ signTwo (g v) := rfl
        rw [h2, hcut, cutOn, ite_eq_left hiA, ← mul_boole, hε]
        simp only [spin, prod_singleton, sgnR]
        ring
      rw [sum_congr rfl fun g _ ↦ h1 g]
      refine (Equiv.sum_comp (signEquivTwo W).symm fun s ↦ c / 2 * (Ising.weight src dst u s +
        ε * (spin {src i} s * spin {dst i} s * Ising.weight src dst u s))).trans ?_
      rw [← mul_sum, sum_add_distrib, ← mul_sum]
  have hx : ∀ x : ZMod 2, x = 0 ∨ x = 1 := Hypercube.zmod_two_eq_zero_or_one
  have e0 := hsum 0 1 fun x y ↦ by
    rcases hx x with rfl | rfl <;> rcases hx y with rfl | rfl <;> norm_num [signTwo, sgnR]
    decide
  have e1 := hsum 1 (-1) fun x y ↦ by
    rcases hx x with rfl | rfl <;> rcases hx y with rfl | rfl <;> norm_num [signTwo, sgnR]
    decide
  rw [← hD, one_mul] at e0
  rw [← hN] at e1
  have hZ0 : 0 < Z := Ising.sum_weight_pos (dualCoupling_nonneg ht ht1 i) (dualCoupling_le_one ht i)
  have hV : (Fintype.card (V → ℤˣ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h6 : coupledMean S t (spin (S i)) = chainSum S t (indicatorTwo (S i)) / chainSum S t 0 := by
    rw [coupledMean, sum_coupledWeight_eq_chainSum]
    have h7 := sum_chi_mul_coupledWeight S t (indicatorTwo (S i))
    simp only [chi_indicatorTwo] at h7
    rw [h7, mul_div_mul_left _ _ hV]
  have hYZ : 0 ≤ Y := by
    have := mean_nonneg (src := src) (dst := dst) (dualCoupling_nonneg (A := A) ht ht1 i)
      (dualCoupling_le_one ht i) ((isPositive_spin {src i}).mul (isPositive_spin {dst i}))
    rw [mean_eq, div_nonneg_iff] at this
    rcases this with h | h
    · exact h.1
    · exact absurd h.2 (not_le.2 hZ0)
  have h8 : mean src dst u (fun s ↦ spin {src i} s * spin {dst i} s) = Y / Z := rfl
  rw [h6, h8, ← mul_div_mul_left _ _ hk0.ne', e0, e1, mul_div_mul_left _ _ (by positivity)]
  have h9 : Z + Y ≠ 0 := by positivity
  field_simp
  ring

/-- **Two systems with the same dual graph, with and without the bonds at `o`.** -/
theorem coupledMean_sub_le_dual {V' : Type*} [Fintype V'] [DecidableEq V'] {S' : P → Finset V'}
    {o : W} (h : IsExactOn univ S src dst)
    (h' : IsExactOn (univ.filter fun p ↦ src p ≠ o ∧ dst p ≠ o) S' src dst) {t t' : P → ℝ}
    (ht : ∀ p, 0 ≤ t p) (ht1 : ∀ p, t p ≤ 1) {i : P} (hi : t i = 0) (hti : ∀ p ≠ i, 0 < t p)
    (hio : src i ≠ o ∧ dst i ≠ o)
    (htt : ∀ p, t' p = if src p ≠ o ∧ dst p ≠ o then t p else 0) :
    coupledMean S' t' (spin (S' i)) - coupledMean S t (spin (S i)) ≤
      2 * mean src dst (dualCoupling univ t i) fun s ↦ spin {src i} s * spin {o} s := by
  have ht0' : ∀ p, 0 ≤ t' p := fun p ↦ by
    rw [htt]
    split_ifs
    exacts [ht p, le_rfl]
  have ht1' : ∀ p, t' p ≤ 1 := fun p ↦ by
    rw [htt]
    split_ifs
    exacts [ht1 p, zero_le_one]
  rw [coupledMean_eq_dual h ht ht1 (fun p hp ↦ (hp (mem_univ p)).elim) (mem_univ i) hi,
    coupledMean_eq_dual h' ht0' ht1' (fun p hp ↦ by
      rw [htt, ite_eq_right fun h ↦ hp (mem_filter.2 ⟨mem_univ p, h⟩)])
      (mem_filter.2 ⟨mem_univ i, hio⟩) (by rw [htt, hi, ite_self])]
  have hu : dualCoupling (univ.filter fun p ↦ src p ≠ o ∧ dst p ≠ o) t' i =
      fun p ↦ if src p ≠ o ∧ dst p ≠ o then dualCoupling univ t i p else 0 := funext fun p ↦ by
    simp only [dualCoupling, htt, mem_filter, mem_univ, true_and]
    by_cases h1 : src p ≠ o ∧ dst p ≠ o <;> by_cases h2 : p = i <;> simp [h1, h2]
  rw [hu]
  have h1 := mean_pair_sub_le (src := src) (dst := dst) (dualCoupling_nonneg (A := univ) ht ht1 i)
    (fun p ↦ by
      unfold dualCoupling
      split_ifs with h3
      · rw [div_lt_one (by linarith [ht p])]
        linarith [hti p h3.2]
      · exact one_pos) o (src i) (dst i)
  set M := mean src dst (dualCoupling univ t i) fun s ↦ spin {src i} s * spin {dst i} s
  set M' := mean src dst (fun p ↦ if src p ≠ o ∧ dst p ≠ o then dualCoupling univ t i p else 0)
    fun s ↦ spin {src i} s * spin {dst i} s
  have hM : 0 ≤ M := mean_nonneg (dualCoupling_nonneg ht ht1 i) (dualCoupling_le_one ht i)
    ((isPositive_spin _).mul (isPositive_spin _))
  have hM' : 0 ≤ M' := mean_nonneg (fun p ↦ by
      split_ifs
      exacts [dualCoupling_nonneg ht ht1 i p, le_rfl]) (fun p ↦ by
      split_ifs
      exacts [dualCoupling_le_one ht i p, zero_le_one])
    ((isPositive_spin _).mul (isPositive_spin _))
  have h2 : 0 ≤ mean src dst (dualCoupling univ t i) fun s ↦ spin {src i} s * spin {o} s :=
    mean_nonneg (dualCoupling_nonneg ht ht1 i) (dualCoupling_le_one ht i)
      ((isPositive_spin _).mul (isPositive_spin _))
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg h2 hM, mul_nonneg h2 hM', mul_nonneg h2 (mul_nonneg hM hM')]

end LGT.SpinClusters

end
