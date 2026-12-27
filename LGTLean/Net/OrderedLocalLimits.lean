/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PottsPlane
import LGTLean.Net.RejoinedDecay
import LGTLean.Net.SlitPattern
import LGTLean.Net.TimeTwist

/-!
# The means of local operators converge on the ordered side

The quantum Potts model of a finite abelian group `K` on the torus `(ℤ/M)^d`, `d ≥ 1`, and the
operators "multiply with `F(s)`, then `s ↦ s t`" near a vertex, as in `LGTLean/Net/PottsPlane.lean`,
there where the random clusters decay.

* `LGT.SpaceTime.BadDecays.hasLocalLimits`: **if chains of bad cells decay with a free boundary
  (`LGT.SpaceTime.BadDecays`), the means of these operators in the state `e^{M X}` converge as the
  torus grows**, uniformly in the place.

*Proof.* The mean is the limit of means of functions of the clusters
(`LGT.SpaceTime.tendsto_gibbsMean`), and these functions are combinations of increasing events with
coefficients that do not depend on the torus (`LGT.SpaceTime.exists_slitRatio_eq_sum`). The
probabilities of these events on two large tori are nearly equal (`LGT.SpaceTime.mean_pattern_le`).

The means are those in all `|K|` ordered states together. This file mentions no gauge theory. It
moves to QICLean together with `LGTLean/Net/RandomCluster.lean`.
-/

open Finset Filter LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters LGT.BadChains
  LGT.PottsTrace
open scoped Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

variable {d : ℕ} {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]

section Cells

variable {M r : ℕ} [NeZero M] [NeZero r]

theorem slabTime_zero : slabTime r (0 : ZMod M) 0 = 0 := by simp [slabTime]

theorem slabTime_last : slabTime r (-1 : ZMod M) (r - 1) = -1 :=
  eq_neg_of_add_eq_zero_left ((slabTime_add_eq_zero_iff (-1 : ZMod M) (j := r - 1)
    (Nat.sub_lt (NeZero.pos r) Nat.one_pos)).2 ⟨rfl, Nat.sub_add_cancel (NeZero.pos r)⟩)

variable {Y : Finset (Fin d → ℤ)} {ℓ : ℕ}

theorem cellDist_place_le (hY : ∀ y ∈ Y, ∀ i, (y i).natAbs ≤ ℓ) (hℓ : 1 ≤ ℓ) (x₀ : Fin d → ZMod M)
    {z : Point d} (hz : slitPoints Y z) :
    cellDist ((x₀, 0) : Vertex d M M) (fun i ↦ (z.1 i : ZMod M) + x₀ i, (z.2 : ZMod M)) ≤ ℓ := by
  have h3 : ∀ (a : ℤ) (b : ZMod M), (b - ((a : ZMod M) + b)).valMinAbs.natAbs ≤ a.natAbs :=
    fun a b ↦ by
      rw [sub_add_cancel_right, ZMod.natAbs_valMinAbs_neg]
      exact ZMod.natAbs_min_of_le_div_two M _ a (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)
  refine cellDist_le_iff.2 ⟨fun i ↦ (h3 _ _).trans (hY _ hz.1 i), ?_⟩
  have h4 := h3 z.2 0
  rw [add_zero] at h4
  refine h4.trans (le_trans ?_ hℓ)
  rcases hz.2 with h | h <;> rw [h] <;> decide

/-- The points of the pattern are in the columns of the cells near `x₀`. -/
theorem place_mem_column (x₀ : Fin d → ZMod M) {z : Point d} (hz : slitPoints Y z) :
    (toTorus z + (x₀, 0) : Vertex d M (M * r)) ∈
      cellColumn r ((fun i ↦ (z.1 i : ZMod M) + x₀ i, (z.2 : ZMod M)) : Vertex d M M) := by
  rcases hz.2 with h | h
  · refine ⟨0, Nat.zero_le _, Prod.ext rfl ?_⟩
    change ((z.2 : ℤ) : ZMod (M * r)) + 0 = slabTime r ((z.2 : ℤ) : ZMod M) 0
    rw [h, Int.cast_zero, Int.cast_zero, slabTime_zero, add_zero]
  · refine ⟨r - 1, Nat.sub_le _ _, Prod.ext rfl ?_⟩
    change ((z.2 : ℤ) : ZMod (M * r)) + 0 = slabTime r ((z.2 : ℤ) : ZMod M) (r - 1)
    rw [h, Int.cast_neg, Int.cast_one, Int.cast_neg, Int.cast_one, slabTime_last, add_zero]

theorem place_mem_block (x₀ : Fin d → ZMod M) {z : Point d} (hz : z.2 = -1) :
    ((toTorus z + (x₀, 0), none) : Bond d M (M * r)) ∈
      cellBlock r ((fun i ↦ (z.1 i : ZMod M) + x₀ i, (z.2 : ZMod M)) : Vertex d M M) := by
  have h1 : (toTorus z + (x₀, 0) : Vertex d M (M * r)) =
      (fun i ↦ (z.1 i : ZMod M) + x₀ i, slabTime r ((z.2 : ℤ) : ZMod M) (r - 1)) := by
    refine Prod.ext rfl ?_
    change ((z.2 : ℤ) : ZMod (M * r)) + 0 = slabTime r ((z.2 : ℤ) : ZMod M) (r - 1)
    rw [hz, Int.cast_neg, Int.cast_one, Int.cast_neg, Int.cast_one, slabTime_last, add_zero]
  rw [h1]
  exact (time_mem_cellBlock_iff (z := ((fun i ↦ (z.1 i : ZMod M) + x₀ i, (z.2 : ZMod M)) :
    Vertex d M M)) (Nat.sub_lt (NeZero.pos r) Nat.one_pos)).2 rfl

theorem pointLen_slitPoint_le (hY : ∀ y ∈ Y, ∀ i, (y i).natAbs ≤ ℓ) (hℓ : 1 ≤ ℓ) {z : Point d}
    (hz : slitPoints Y z) : pointLen (r : ℝ) z ≤ ℓ := by
  have hr : (1 : ℝ) ≤ r := Nat.one_le_cast.2 (NeZero.pos r)
  have hℓ' : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.2 hℓ
  refine max_le (Nat.cast_le.2 (Finset.sup_le fun i _ ↦ hY _ hz.1 i)) ?_
  have h3 : z.2.natAbs ≤ 1 := by rcases hz.2 with h | h <;> rw [h] <;> decide
  have h4 : (z.2.natAbs : ℝ) ≤ 1 := by exact_mod_cast h3
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end Cells

/-- **The means of local operators converge on the ordered side.** See the module docstring. -/
theorem BadDecays.hasLocalLimits (hd : 1 ≤ d) {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (H : BadDecays K d (Fintype.card K) α β t) :
    HasLocalLimits d K (α * Real.exp t) (β * Real.exp (-t)) := by
  classical
  refine hasLocalLimits_of_two_tori fun Y F₀ t₀ _ _ hF₀ ht₀ ε hε ↦ ?_
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have hα' : 0 < α * Real.exp t := by positivity
  have hβ' : 0 < β * Real.exp (-t) := by positivity
  obtain ⟨C, c, hc, R, H⟩ := H
  obtain ⟨w, hw⟩ := exists_slitRatio_eq_sum (K := K) hF₀ ht₀
  set ℓ : ℕ := (Y.sup fun y ↦ univ.sup fun i ↦ (y i).natAbs) + 1 with hℓ
  have hY : ∀ y ∈ Y, ∀ i, (y i).natAbs ≤ ℓ := fun y hy i ↦
    ((Finset.le_sup (f := fun i ↦ (y i).natAbs) (mem_univ i)).trans
      (Finset.le_sup (f := fun y : Fin d → ℤ ↦ univ.sup fun i ↦ (y i).natAbs) hy)).trans
        (Nat.le_succ _)
  have hℓ1 : 1 ≤ ℓ := Nat.le_add_left 1 _
  -- the error
  set B : ℝ := (∑ P, |w P|) * ((2 * ℓ + 3) ^ (d + 1) * max C 0) with hB
  have hB0 : 0 ≤ B := mul_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
  have herr : Tendsto (fun k : ℕ ↦ B * Real.exp (-(c * k))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul B
  obtain ⟨k, hk⟩ := (herr.eventually (ge_mem_nhds hε)).exists
  set n := k + (ℓ + 1) with hn
  refine ⟨max R (2 * n + 7), fun M M' _ _ hM hM' x₀ x₀' ↦ ?_⟩
  have hR := (le_max_left _ _).trans hM
  have hR' := (le_max_left _ _).trans hM'
  have hn1 := (le_max_right _ _).trans hM
  have hn1' := (le_max_right _ _).trans hM'
  have hlim := ((tendsto_gibbsMean (α * Real.exp t) hβ' (placeFun F₀ x₀) (placeShift t₀ x₀)).sub
    (tendsto_gibbsMean (α * Real.exp t) hβ' (placeFun F₀ x₀') (placeShift t₀ x₀'))).abs
  refine le_of_tendsto hlim (H.mono fun m hm ↦ ?_)
  -- one torus against the other one
  have hstep : ∀ (M M' : ℕ) [NeZero M] [NeZero M'], R ≤ M → 2 * n + 7 ≤ M → 2 * n + 7 ≤ M' →
      ∀ (x₀ : Fin d → ZMod M) (x₀' : Fin d → ZMod M')
        (P : Finset ((Y × Bool) × (Y × Bool) ⊕ Y)),
        mean (clusterWeight K ends (odds (Fintype.card K) (α * Real.exp t) (β * Real.exp (-t))
          ((m : ℝ) + 1)) ∅) (fun O : Finset (Bond d M' (M' * (m + 1))) ↦
            if Pattern K ∅ (placeBonds (x₀', 0) (slitStarts Y)) (placeBonds (x₀', 0) (startsOf P))
              (placePairs (x₀', 0) (pairsOf P)) O then 1 else 0) ≤
        mean (clusterWeight K ends (odds (Fintype.card K) (α * Real.exp t) (β * Real.exp (-t))
          ((m : ℝ) + 1)) ∅) (fun O : Finset (Bond d M (M * (m + 1))) ↦
            if Pattern K ∅ (placeBonds (x₀, 0) (slitStarts Y)) (placeBonds (x₀, 0) (startsOf P))
              (placePairs (x₀, 0) (pairsOf P)) O then 1 else 0) +
          (2 * ℓ + 3) ^ (d + 1) * (max C 0 * Real.exp (-(c * k))) := by
    intro M M' _ _ hR hM hM' x₀ x₀' P
    have hv : ∀ y : Vertex d M M, farProb (cellBlock (m + 1)) (IsBadCell (m + 1)) CellAdj cellDist
        (fun e ↦ constOn K (ends e)) (constOn K ∅) (odds (Fintype.card K) (α * Real.exp t)
          (β * Real.exp (-t)) (m + 1 : ℕ)) (n - (ℓ + 1)) y ≤ max C 0 * Real.exp (-(c * k)) :=
      fun y ↦ by
        have h1 := hm M M hR hR (n - (ℓ + 1)) y
        rw [badProb] at h1
        push_cast
        refine h1.trans ?_
        rw [hn, Nat.add_sub_cancel]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    have hlen : ∀ z, slitPoints Y z → pointLen ((m + 1 : ℕ) : ℝ) z < (n + 2 : ℕ) := fun z hz ↦
      (pointLen_slitPoint_le hY hℓ1 hz).trans_lt (Nat.cast_lt.2 (by omega))
    have hr : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos m)
    have hst : ∀ z ∈ slitStarts Y, slitPoints Y z := fun z hz ↦
      ⟨(mem_slitStarts.1 hz).1, .inr (mem_slitStarts.1 hz).2⟩
    have h := mean_pattern_le (G := K) (r := m + 1) (ℓ := ℓ) (n := n) (N := M) (N' := M')
      (x₀ := ((x₀, 0) : Vertex d M M)) (x := (x₀, 0)) hq hα' hβ' hd (by omega) hM hM hM' hM'
      (v := max C 0 * Real.exp (-(c * k))) (by positivity) hv (P := pairsOf P) (startsOf_subset P)
      (fun z hz ↦ hlen z (hst z hz))
      (fun p hp ↦ ⟨isNear_of_lt hr (hlen _ (mem_pairsOf hp).1),
        isNear_of_lt hr (hlen _ (mem_pairsOf hp).2)⟩) (i := 0) (Nat.succ_pos m)
      (by rw [slabTime_zero])
      (fun z hz ↦ ⟨_, cellDist_place_le hY hℓ1 x₀ (hst z hz),
        place_mem_block x₀ (mem_slitStarts.1 hz).2⟩)
      (fun p hp ↦ ⟨⟨_, cellDist_place_le hY hℓ1 x₀ (mem_pairsOf hp).1,
        place_mem_column x₀ (mem_pairsOf hp).1⟩, _, cellDist_place_le hY hℓ1 x₀ (mem_pairsOf hp).2,
          place_mem_column x₀ (mem_pairsOf hp).2⟩) (x₀', 0)
    push_cast at h
    exact h
  have hbig : ∀ N : ℕ, 2 * n + 7 ≤ N → ∀ y ∈ Y, ∀ i, 2 * (y i).natAbs < N := fun N hN y hy i ↦ by
    have := hY y hy i
    omega
  have hrw : ∀ (M : ℕ) [NeZero M], 2 * n + 7 ≤ M → ∀ x₀ : Fin d → ZMod M,
      slitRatio (T := M * (m + 1)) (placeFun F₀ x₀) (placeShift t₀ x₀) = fun O ↦ ∑ P, w P *
        if Pattern K ∅ (placeBonds (x₀, 0) (slitStarts Y)) (placeBonds (x₀, 0) (startsOf P))
          (placePairs (x₀, 0) (pairsOf P)) O then 1 else 0 := fun M _ hM x₀ ↦ funext fun O ↦
    hw M (M * (m + 1)) (hbig M hM) x₀ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) O
  rw [hrw M hn1 x₀, hrw M' hn1' x₀', mean_sum, mean_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun P _ ↦ ?_) (le_trans
    (le_of_eq (sum_mul univ (fun P ↦ |w P|)
      ((2 * ℓ + 3) ^ (d + 1) * (max C 0 * Real.exp (-(c * k))))).symm)
        ((le_of_eq ?_).trans hk)))
  · rw [mean_const_mul, mean_const_mul, ← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _)
    · linarith [hstep M M' hR hn1 hn1' x₀ x₀' P]
    · linarith [hstep M' M hR' hn1' hn1 x₀' x₀ P]
  · rw [hB]
    ring

end LGT.SpaceTime

end
