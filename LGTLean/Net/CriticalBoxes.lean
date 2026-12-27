/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BoxContinuity
import LGTLean.Net.SpaceTimeBadDecay

/-!
# Two boundaries at one coupling

The random clusters in space and time, with the couplings `α` in space and `β` in time and `r` time
steps in a unit of time, in the box of the cells that are not farther than `R` from a given one.

* `LGT.SpaceTime.FreeClustersDecay`: **with a free boundary the open clusters are small**: a vertex
  is joined to the distance `n` with at most the probability `C e^{-c n}`, in the box with any `R`.
* `LGT.SpaceTime.WiredBadDecays`: **with a wired boundary the chains of bad cells are short**: such
  a chain from the middle of the box to the distance `n ≤ R` has at most the probability
  `C e^{-c n}`.

`C` and `c` depend neither on `n` nor on `R`. For given `n` and `R` the box is in a torus of cells
with a large side `2 ℓ`, and `r` is large; how large `r` has to be may depend on `n` and `R`. So
these are statements on the limit of small time steps in every box, and with it on the limit of
large boxes, in this order.

* `LGT.SpaceTime.freeClustersDecay_of_tori`: the first one holds at `(α, β)` if at the couplings
  `(α e^{-δ}, (β + δ) e^δ)` the clusters are small on large tori, with numbers that do not depend on
  `δ`.
* `LGT.SpaceTime.wiredBadDecays_of_tori`: the second one holds if at `(α, β - δ)` bad chains are
  short on large tori, again with numbers that do not depend on `δ`.

*Proof.* The free boundary has the fewest connections and the wired one the fewest bad cells. So the
numbers on tori give those in every box near `(α, β)`, and in a fixed box one can go to `(α, β)`
(`LGT.SpaceTime.abs_boxMean_space_le`, `LGT.SpaceTime.abs_boxMean_time_le`).

If both hold at one point, the boundary decides between two phases there, however large the box is.
This file does not show it for any coupling; for the dual clusters of an abelian gauge theory see
`LGT.AbelianPotts.exists_two_phases`. It mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/SpaceTimeTorus.lean`.
-/

open Finset Filter LGT.Clusters LGT.HomogeneousClusters LGT.BadChains LGT.DecisionTree
open LGT.RandomCluster

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT.SpaceTime

/-! ### Definitions -/

/-- The vertices that belong to a bond outside of the box. -/
def outerEnds {d M T : ℕ} [NeZero M] [NeZero T] (J : Finset (Bond d M T)) :
    Finset (Vertex d M T) := by
  classical exact Jᶜ.biUnion ends

open scoped Classical in
/-- **With a free boundary a vertex is joined to the distance `n` with at most the probability
`C e^{-c n}`**, in every box. See the module docstring for the order of the limits. -/
def FreeClustersDecay (G : Type*) [CommGroup G] [Finite G] (d : ℕ) (q α β : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∀ n R : ℕ, ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
    ∀ (y : Vertex d (2 * ℓ) (2 * ℓ)) (v : Vertex d (2 * ℓ) (2 * ℓ * r)),
      boxMean (fun e ↦ constOn G (ends e)) (constOn G ∅) (odds q α β r) (cellBox r y R)
        (fun O ↦ if Reach ends O (far (dist (r : ℝ)) v n) v then 1 else 0) ≤
          C * Real.exp (-(c * n))

open scoped Classical in
/-- **With a wired boundary a chain of bad cells from the middle `y` reaches the distance `n ≤ R`
with at most the probability `C e^{-c n}`**, in every box. All vertices that belong to a bond
outside of the box are wired. See the module docstring for the order of the limits. -/
def WiredBadDecays (G : Type*) [CommGroup G] [Finite G] (d : ℕ) (q α β : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∀ n R : ℕ, n ≤ R → ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ∀ᶠ r : ℕ in atTop,
    ∀ [NeZero r], ∀ y : Vertex d (2 * ℓ) (2 * ℓ),
      boxMean (fun e ↦ constOn G (ends e)) (constOn G (outerEnds (cellBox r y R))) (odds q α β r)
        (cellBox r y R) (fun O ↦ if FarBad (IsBadCell r) CellAdj cellDist y n O then 1 else 0) ≤
          C * Real.exp (-(c * n))

variable {G : Type*} [CommGroup G] [Finite G] {d : ℕ} {q α β : ℝ}

/-! ### Boxes and tori -/

section Compare

variable {M r R : ℕ} [NeZero M] [NeZero r] {y : Vertex d M M}

open scoped Classical in
/-- **The free box has fewer connections than the torus.** -/
theorem free_reach_le {a : Bond d M (M * r) → ℝ} (ha : ∀ e, 0 < a e)
    (B : Finset (Vertex d M (M * r))) (v : Vertex d M (M * r)) :
    boxMean (fun e ↦ constOn G (ends e)) (constOn G ∅) a (cellBox r y R)
      (fun O ↦ if Reach ends O B v then 1 else 0) ≤
        mean (clusterWeight G ends a ∅) fun O ↦ if Reach ends O B v then 1 else 0 := by
  set J := cellBox r y R with hJ
  set f : Finset (Bond d M (M * r)) → ℝ := fun O ↦ if Reach ends (O ∩ J) B v then 1 else 0 with hf
  have hmono : Monotone f := fun O O' h ↦
    monotone_reach (S := ends) B v (inter_subset_inter_right h)
  have h1 := boxMean_le_mean (K := fun e ↦ constOn G (ends e)) (D := constOn G ∅) ha hmono
    (J := J) fun O ↦ by simp only [hf, inter_assoc, inter_self]
  have h2 : ∀ I : Finset J, ofBox I ∩ J = ofBox I := fun I ↦
    inter_eq_left.2 fun e he ↦ (mem_ofBox.1 he).1
  refine le_trans (le_of_eq ?_) (h1.trans (mean_mono (weight_pos ha) fun O ↦
    monotone_reach (S := ends) B v inter_subset_left))
  simp only [boxMean, hf, h2]

open scoped Classical in
/-- **The wired box has fewer bad chains than the torus.** -/
theorem wired_farBad_le {a : Bond d M (M * r) → ℝ} (ha : ∀ e, 0 < a e) {n : ℕ} (hn : n ≤ R) :
    boxMean (fun e ↦ constOn G (ends e)) (constOn G (outerEnds (cellBox r y R))) a (cellBox r y R)
      (fun O ↦ if FarBad (IsBadCell r) CellAdj cellDist y n O then 1 else 0) ≤
        mean (clusterWeight G ends a ∅) fun O ↦
          if FarBad (IsBadCell r) CellAdj cellDist y n O then 1 else 0 := by
  have hS := isSystem_cells d M M r
  have h1 := mean_le_boxMean (K := fun e ↦ constOn G (ends e)) (D := constOn G ∅)
    (D' := constOn G (outerEnds (cellBox r y R))) ha (J := cellBox r y R)
      (constOn_anti G (empty_subset _)) (fun e he ↦ constOn_anti G fun v hv ↦ by
        rw [outerEnds]
        exact mem_biUnion.2 ⟨e, by simpa using he, hv⟩)
      (monotone_not_farBad (Adj := CellAdj) (ρ := cellDist) hS.bad_anti y n)
      fun O ↦ by simp only [← farBad_iff_inter hS.bad_iff hn O]
  rw [mean_not (weight_pos ha), boxMean, mean_not (weight_pos fun e ↦ ha e.val)
    fun I ↦ FarBad (IsBadCell r) CellAdj cellDist y n (ofBox I)] at h1
  rw [boxMean, clusterWeight]
  linarith

end Compare

/-! ### To the point itself -/

/-- The number of the contours. -/
theorem pow_le_exp {n m : ℕ} (h : n ≤ 4 * m + 7) :
    (1 / 24000 : ℝ) ^ m ≤ Real.exp 2 * Real.exp (-(1 / 4 * n)) := by
  have h1 : (1 / 24000 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    have := Real.exp_one_lt_d9
    exact inv_anti₀ (Real.exp_pos 1) (by linarith)
  refine (pow_le_pow_left₀ (by norm_num) h1 m).trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : (n : ℝ) ≤ 4 * m + 7 := by exact_mod_cast h
  linarith

/-- From a bound for each `m` to exponential decay. -/
theorem le_exp_of_forall {C : ℝ} (hC : 1 ≤ C) {n : ℕ} {p : ℝ} (hp : p ≤ 1)
    (h : ∀ m, 4 * m + 4 ≤ n → n ≤ 4 * m + 7 → p ≤ C * (1 / 24000) ^ m) :
    p ≤ C * Real.exp 2 * Real.exp (-(1 / 4 * n)) := by
  rcases Nat.lt_or_ge n 4 with hn | hn
  · refine hp.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    have h1 : (1 : ℝ) ≤ Real.exp (2 + -(1 / 4 * n)) := Real.one_le_exp (by
      have : (n : ℝ) ≤ 4 := by exact_mod_cast hn.le
      linarith)
    nlinarith
  · have h1 := h (n / 4 - 1) (by omega) (by omega)
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_exp (by omega)) (by linarith)

theorem ite_mem_Icc (P : Prop) [Decidable P] : (0 : ℝ) ≤ (if P then 1 else 0) ∧
    (if P then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num

theorem mean_le_one {E : Type*} [Fintype E] [DecidableEq E] {μ : Finset E → ℝ}
    (hμ : ∀ O, 0 < μ O) {f : Finset E → ℝ} (hf : ∀ O, f O ≤ 1) : mean μ f ≤ 1 := by
  have hZ : 0 < ∑ O, μ O := sum_pos (fun O _ ↦ hμ O) univ_nonempty
  rw [mean, div_le_one hZ]
  exact sum_le_sum fun O _ ↦ mul_le_of_le_one_left (hμ O).le (hf O)

/-- **Small clusters with a free boundary at the point itself.** See the module docstring. -/
theorem freeClustersDecay_of_tori (hq : Nat.card G ≤ q) (hα : 0 < α) (hβ : 0 < β) {C δ₀ : ℝ}
    (hC : 0 ≤ C) (hδ₀ : 0 < δ₀) (H : ∀ (m : ℕ) (δ η : ℝ), 0 < δ → δ < δ₀ → 0 < η →
      ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
        freeProb G d (2 * ℓ) (2 * ℓ * r) q α (β + δ) r (4 * m + 4) (-δ) ≤
          C * (1 / 24000) ^ m + η) : FreeClustersDecay G d q α β := by
  classical
  have hq0 : 0 < q := (Nat.cast_pos.2 Nat.card_pos).trans_le hq
  refine ⟨(C + 3) * Real.exp 2, 1 / 4, by norm_num, fun n R ↦ ?_⟩
  -- the change of the couplings
  set κ : ℝ := (boxConst d R : ℝ) with hκ
  have hκ0 : 0 ≤ κ := Nat.cast_nonneg _
  have hcont : ∀ η : ℝ, 0 < η → ∃ δ, 0 < δ ∧ δ < δ₀ ∧ κ * ((β + δ) * Real.exp δ - β) < η ∧
      (1 - Real.exp (-δ)) * (κ * α) < η := fun η hη ↦ by
    have h1 : ContinuousAt (fun δ ↦ κ * ((β + δ) * Real.exp δ - β)) 0 := by fun_prop
    have h2 : ContinuousAt (fun δ ↦ (1 - Real.exp (-δ)) * (κ * α)) 0 := by fun_prop
    have h3 := h1.eventually (gt_mem_nhds (show κ * ((β + 0) * Real.exp 0 - β) < η by simpa))
    have h4 := h2.eventually (gt_mem_nhds (show (1 - Real.exp (-0)) * (κ * α) < η by simpa))
    obtain ⟨δ, ⟨h5, h6⟩, h7, h8⟩ := (((h3.and h4).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT hδ₀)).exists
    exact ⟨δ, h7, h8, h5, h6⟩
  rcases Nat.lt_or_ge n 4 with hn | hn
  · refine .of_forall fun ℓ _ ↦ .of_forall fun r _ y v ↦
      le_exp_of_forall (by linarith) ?_ fun m h1 _ ↦ by omega
    have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
    exact mean_le_one (weight_pos fun e ↦ odds_pos hq0 hα hβ hr _) fun O ↦ (ite_mem_Icc _).2
  obtain ⟨m, hm1, hm2⟩ : ∃ m, 4 * m + 4 ≤ n ∧ n ≤ 4 * m + 7 := ⟨n / 4 - 1, by omega, by omega⟩
  set η : ℝ := (1 / 24000) ^ m with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, hδ1, h1, h2⟩ := hcont η hη0
  refine (H m δ η hδ hδ1 hη0).mono fun ℓ hℓ _ ↦ hℓ.mono fun r hr' _ y v ↦ ?_
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  have he := Real.exp_pos δ
  have he' := Real.exp_pos (-δ)
  set ν := (β + δ) * Real.exp δ with hν
  have hβν : β < ν := by
    have : 1 < Real.exp δ := Real.one_lt_exp_iff.2 hδ
    rw [hν]
    nlinarith
  have hν0 : 0 < ν := hβ.trans hβν
  set f : Finset (Bond d (2 * ℓ) (2 * ℓ * r)) → ℝ := fun O ↦
    if Reach ends O (far (dist (r : ℝ)) v n) v then 1 else 0 with hf
  have hf0 : ∀ O, 0 ≤ f O := fun O ↦ (ite_mem_Icc _).1
  have hf1 : ∀ O, f O ≤ 1 := fun O ↦ (ite_mem_Icc _).2
  have h3 := abs_boxMean_time_le (G := G) (D := constOn G ∅) (y := y) (R := R) hq hα hν0
    (div_pos hβ hν0) ((div_le_one hν0).2 hβν.le) hf0 hf1
  have h4 := abs_boxMean_space_le (G := G) (D := constOn G ∅) (y := y) (R := R) hq0 hα hν0
    he' (Real.exp_le_one_iff.2 (by linarith)) hf0 hf1
  rw [div_mul_cancel₀ _ hν0.ne'] at h3
  have h5 : (1 - β / ν) * (κ * ν) = κ * (ν - β) := by field_simp
  rw [h5] at h3
  -- the torus
  have hpos : ∀ e : Bond d (2 * ℓ) (2 * ℓ * r), 0 < odds q (Real.exp (-δ) * α) ν r e :=
    odds_pos hq0 (mul_pos he' hα) hν0 hr
  have h6 := free_reach_le (G := G) (y := y) (R := R) hpos (far (dist (r : ℝ)) v n) v
  have h7 : mean (clusterWeight G ends (odds q (Real.exp (-δ) * α) ν r) ∅) f ≤
      freeProb G d (2 * ℓ) (2 * ℓ * r) q α (β + δ) r (4 * m + 4) (-δ) := by
    rw [← freeProb_eq _ _ _ _ _ _ v, neg_neg, mul_comm α]
    refine mean_mono (weight_pos hpos) fun O ↦ ?_
    have h8 : Reach ends O (far (dist (r : ℝ)) v n) v →
        Reach ends O (far (dist (r : ℝ)) v (4 * m + 4)) v :=
      Reach.mono_start fun w hw ↦ mem_far.2 ((Nat.cast_le.2 hm1).trans (mem_far.1 hw))
    simp only [hf]
    split_ifs with h9 h10
    exacts [le_rfl, (h10 (h8 h9)).elim, zero_le_one, le_rfl]
  have h8 := (abs_le.1 h3).2
  have h9 := (abs_le.1 h4).1
  refine le_trans (b := (C + 3) * η) ?_ ?_
  · change boxMean _ _ _ _ f ≤ _
    linarith [h6.trans h7, hr']
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_exp hm2) (by linarith)

/-- **Short bad chains with a wired boundary at the point itself.** See the module docstring. -/
theorem wiredBadDecays_of_tori (hq : Nat.card G ≤ q) (hα : 0 < α) (hβ : 0 < β) {C δ₀ : ℝ}
    (hC : 0 ≤ C) (hδ₀ : 0 < δ₀) (H : ∀ (m : ℕ) (δ η : ℝ), 0 < δ → δ < δ₀ → 0 < η →
      ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
        ∀ y : Vertex d (2 * ℓ) (2 * ℓ),
          torusBadProb G d (2 * ℓ) (2 * ℓ) r q α (β - δ) 0 (4 * (m + 1)) y ≤
            C * (1 / 24000) ^ m + η) : WiredBadDecays G d q α β := by
  classical
  have hq0 : 0 < q := (Nat.cast_pos.2 Nat.card_pos).trans_le hq
  refine ⟨(C + 3) * Real.exp 2, 1 / 4, by norm_num, fun n R hnR ↦ ?_⟩
  set κ : ℝ := (boxConst d R : ℝ) with hκ
  have hκ0 : 0 ≤ κ := Nat.cast_nonneg _
  rcases Nat.lt_or_ge n 4 with hn | hn
  · refine .of_forall fun ℓ _ ↦ .of_forall fun r _ y ↦
      le_exp_of_forall (by linarith) ?_ fun m h1 _ ↦ by omega
    have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
    exact mean_le_one (weight_pos fun e ↦ odds_pos hq0 hα hβ hr _) fun O ↦ (ite_mem_Icc _).2
  obtain ⟨m, hm1, hm2⟩ : ∃ m, 4 * m + 4 ≤ n ∧ n ≤ 4 * m + 7 := ⟨n / 4 - 1, by omega, by omega⟩
  set η : ℝ := (1 / 24000) ^ m with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, hδ1, hδβ, h1⟩ : ∃ δ, 0 < δ ∧ δ < δ₀ ∧ δ < β ∧ κ * δ ≤ η := by
    refine ⟨min (min (δ₀ / 2) (β / 2)) (η / (κ + 1)), by positivity,
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith),
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith), ?_⟩
    calc _ ≤ κ * (η / (κ + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hκ0
      _ ≤ η := by
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
        nlinarith
  refine (H m δ η hδ hδ1 hη0).mono fun ℓ hℓ _ ↦ hℓ.mono fun r hr' _ y ↦ ?_
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  have hβ' : 0 < β - δ := by linarith
  set f : Finset (Bond d (2 * ℓ) (2 * ℓ * r)) → ℝ := fun O ↦
    if FarBad (IsBadCell r) CellAdj cellDist y n O then 1 else 0 with hf
  have h3 := abs_boxMean_time_le (G := G) (D := constOn G (outerEnds (cellBox r y R))) (y := y)
    (R := R) (f := f) hq hα hβ (div_pos hβ' hβ) ((div_le_one hβ).2 (by linarith))
      (fun O ↦ (ite_mem_Icc _).1) fun O ↦ (ite_mem_Icc _).2
  rw [div_mul_cancel₀ _ hβ.ne'] at h3
  have h5 : (1 - (β - δ) / β) * (κ * β) = κ * δ := by field_simp; ring
  rw [h5] at h3
  -- the torus
  have hpos : ∀ e : Bond d (2 * ℓ) (2 * ℓ * r), 0 < odds q α (β - δ) r e :=
    odds_pos hq0 hα hβ' hr
  have h6 := wired_farBad_le (G := G) (y := y) hpos hnR
  have h7 : mean (clusterWeight G ends (odds q α (β - δ) r) ∅) f ≤
      torusBadProb G d (2 * ℓ) (2 * ℓ) r q α (β - δ) 0 (4 * (m + 1)) y := by
    have h0 : expOdds (odds q α (β - δ) (r : ℝ)) 0 =
        (odds q α (β - δ) r : Bond d (2 * ℓ) (2 * ℓ * r) → ℝ) :=
      funext fun e ↦ by rw [expOdds, Real.exp_zero, mul_one]
    rw [torusBadProb, h0]
    refine mean_mono (weight_pos hpos) fun O ↦ ?_
    have hS := isSystem_cells d (2 * ℓ) (2 * ℓ) r
    have h8 : FarBad (IsBadCell r) CellAdj cellDist y n O →
        FarBad (IsBadCell r) CellAdj cellDist y (4 * (m + 1)) O :=
      farBad_anti hS.dist_self hS.dist_triangle hS.dist_adj (by omega)
    simp only [hf]
    split_ifs with h9 h10
    exacts [le_rfl, (h10 (h8 h9)).elim, zero_le_one, le_rfl]
  have h8 := (abs_le.1 h3).1
  refine le_trans (b := (C + 3) * η) ?_ ?_
  · change boxMean _ _ _ _ f ≤ _
    linarith [h6.trans h7, hr' y]
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_exp hm2) (by linarith)

end LGT.SpaceTime

end
