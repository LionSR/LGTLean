/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpaceTimeBox
import LGTLean.Net.WiredComparison

/-!
# Local functions of the clusters in two tori

The random clusters on tori in space and time with `τ` time steps in a unit of time
(`LGTLean/Net/SpaceTimeTorus.lean`), and a function `0 ≤ h ≤ 1` of the open bonds in a finite set
`D` of bonds in a box. The function need not be monotone.

* `LGT.SpaceTime.abs_mean_box_sub_le`: **the means of `h` in two tori that are large compared with
  `3n` differ by at most `4 |D| (α + β)/τ · θ`**, if every bond in `D` starts at a distance of at
  most `n` from the middle of the box, and `θ` is a bound for the probability of a connection to the
  distance `n` with a wired boundary at `2n`.

The number of the bonds in a given region of space and time is proportional to `τ`, so the bound is
uniform in the time step.

*Proof.* With a wired boundary the means are equal in the two tori. The wired and the free means are
compared in `LGTLean/Net/WiredComparison.lean`.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset LGT.Clusters LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

variable {d M T : ℕ} [NeZero M] [NeZero T] {G : Type*} [CommGroup G] [Finite G] {α β τ : ℝ}

/-- The factor of a bond is of the order of the time step. -/
theorem odds_factor_le (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) (e : Bond d M T) :
    odds (Nat.card G) α β τ e / (1 + odds (Nat.card G) α β τ e) -
      odds (Nat.card G) α β τ e / (Nat.card G + odds (Nat.card G) α β τ e) ≤ (α + β) / τ := by
  have hq : (1 : ℝ) ≤ Nat.card G := Nat.one_le_cast.2 Nat.card_pos
  have hq0 : (0 : ℝ) < Nat.card G := by linarith
  have ha : 0 < odds (Nat.card G) α β τ e := odds_pos hq0 hα hβ hτ e
  unfold odds at ha ⊢
  split_ifs at ha ⊢ with h
  · set a := Nat.card G * τ / β with hadef
    have h1 : a / (1 + a) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h2 : 1 - Nat.card G / a ≤ a / (Nat.card G + a) := by
      rw [le_div_iff₀ (by linarith)]
      have h3 : (1 - Nat.card G / a) * (Nat.card G + a) = a - (Nat.card G : ℝ) ^ 2 / a := by
        field_simp
        ring
      rw [h3]
      linarith [div_nonneg (sq_nonneg (Nat.card G : ℝ)) ha.le]
    have h3 : Nat.card G / a = β / τ := by
      rw [hadef]
      field_simp
    have h4 : 0 < α / τ := by positivity
    rw [add_div]
    linarith
  · have h1 : α / τ / (1 + α / τ) ≤ α / τ := div_le_self ha.le (by linarith)
    have h2 : 0 ≤ α / τ / (Nat.card G + α / τ) := by positivity
    have h3 : 0 < β / τ := by positivity
    rw [add_div]
    linarith

/-- A wired boundary far away from the middle of a box, seen from another vertex. -/
theorem mean_reach_far_le (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) {n : ℕ} {x v : Vertex d M T}
    (hv : dist τ x v ≤ n) : (open scoped Classical in
      mean (clusterWeight G ends (odds (Nat.card G) α β τ) (far (dist τ) x (3 * n))) fun O ↦
        if Reach ends O (far (dist τ) x (3 * n)) v then 1 else 0) ≤
      radiusProb G ends (dist τ) (odds (Nat.card G) α β τ) n v := by
  classical
  have hq : (0 : ℝ) < Nat.card G := Nat.cast_pos.2 Nat.card_pos
  have ha := odds_pos (d := d) (M := M) (T := T) hq hα hβ hτ
  have h1 : ∀ k : ℕ, k ≤ 2 * n → far (dist τ) x (3 * n) ⊆ far (dist τ) v k := fun k hk w hw ↦ by
    rw [mem_far] at hw ⊢
    have h2 := dist_triangle hτ x v w
    have h3 : (k : ℝ) ≤ 2 * n := by exact_mod_cast hk
    push_cast at hw
    linarith
  refine (mean_mono (clusterWeight_pos ha _) fun O ↦ ?_).trans (mean_le_mean ha (h1 (2 * n) le_rfl)
    (reach_nonneg (S := ends) (far (dist τ) v n) v) (monotone_reach _ _))
  split_ifs with h2 h3
  exacts [le_rfl, (h3 (Reach.mono_start (h1 n (by omega)) h2)).elim, zero_le_one, le_rfl]

open scoped Classical in
/-- **Local functions in two tori.** -/
theorem abs_mean_box_sub_le {M' T' : ℕ} [NeZero M'] [NeZero T'] (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 < τ) {n : ℕ} [Fintype (BoxBond d τ (3 * n : ℕ))]
    (hL : IsLarge M T τ (3 * n : ℕ)) (hL' : IsLarge M' T' τ (3 * n : ℕ))
    (x : Vertex d M T) (x' : Vertex d M' T') {h : Finset (BoxBond d τ (3 * n : ℕ)) → ℝ}
    (h0 : ∀ O, 0 ≤ h O) (h1 : ∀ O, h O ≤ 1) (D : Finset (BoxBond d τ (3 * n : ℕ)))
    (hD : ∀ O, h (O ∩ D) = h O) (hDn : ∀ e ∈ D, pointLen τ e.val.1 ≤ n) {θ : ℝ}
    (hθ : ∀ v : Vertex d M T, radiusProb G ends (dist τ) (odds (Nat.card G) α β τ) n v ≤ θ)
    (hθ' : ∀ v : Vertex d M' T', radiusProb G ends (dist τ) (odds (Nat.card G) α β τ) n v ≤ θ) :
    |mean (clusterWeight G ends (odds (Nat.card G) α β τ) ∅)
        (fun O ↦ h (restrictBonds (boxEmb hτ hL x) O)) -
      mean (clusterWeight G ends (odds (Nat.card G) α β τ) ∅)
        fun O ↦ h (restrictBonds (boxEmb hτ hL' x') O)| ≤ 4 * D.card * ((α + β) / τ) * θ := by
  have hq : (0 : ℝ) < Nat.card G := Nat.cast_pos.2 Nat.card_pos
  have := finite_boxPoint (d := d) hτ (3 * n : ℕ)
  let _ : Fintype (BoxVertex d τ (3 * n : ℕ)) := Fintype.ofFinite _
  -- one torus against the box
  have key : ∀ (M T : ℕ) [NeZero M] [NeZero T] (hL : IsLarge M T τ (3 * n : ℕ))
      (x : Vertex d M T), (∀ v : Vertex d M T,
        radiusProb G ends (dist τ) (odds (Nat.card G) α β τ) n v ≤ θ) →
      |mean (clusterWeight G (boxEnds τ (3 * n : ℕ)) (fun e : BoxBond d τ (3 * n : ℕ) ↦
          if e.val.2 = none then Nat.card G * τ / β else α / τ) ∅) h -
        mean (clusterWeight G ends (odds (Nat.card G) α β τ) ∅)
          fun O ↦ h (restrictBonds (boxEmb hτ hL x) O)| ≤ 2 * D.card * ((α + β) / τ) * θ :=
    fun M T _ _ hL x hθ ↦ by
      have ha := odds_pos (d := d) (M := M) (T := T) hq hα hβ hτ
      have H := isCollapse_box hτ hL x
      have h2 := H.mean_eq (G := G) (a := odds (Nat.card G) α β τ) ha h
      have h3 := abs_mean_sub_le (G := G) (S := ends) (B := far (dist τ) x (3 * n)) ha
        (h := fun O ↦ h (restrictBonds (boxEmb hτ hL x) O)) (fun O ↦ h0 _) (fun O ↦ h1 _)
        (D.map (boxEmb hτ hL x)) fun O ↦ by
          rw [← hD (restrictBonds (boxEmb hτ hL x) O), ← hD (restrictBonds _ (O ∩ _))]
          congr 1
          ext e
          simp only [mem_inter, mem_restrictBonds, mem_map']
          tauto
      rw [h2] at h3
      refine h3.trans ?_
      rw [sum_map]
      refine (sum_le_card_nsmul _ _ (2 * ((α + β) / τ) * θ) fun e he ↦ ?_).trans (le_of_eq ?_)
      · refine (mean_mem_sub_le (G := G) (x := (boxEmb hτ hL x e).1)
          (y := (boxEmb hτ hL x e).1 + step (boxEmb hτ hL x e).2) ha fun v ↦ mem_ends).trans ?_
        have h4 : dist τ x (boxEmb hτ hL x e).1 ≤ n := by
          have h5 : (boxEmb hτ hL x e).1 = toTorus e.val.1 + x := rfl
          rw [dist_comm, dist, h5, add_sub_cancel_right, ← pointLen_ofTorus,
            ofTorus_toTorus hL (isNear_boxBond hτ e)]
          exact hDn e he
        have h5 := (mean_reach_far_le (G := G) hα hβ hτ h4).trans (hθ _)
        have h6 := odds_factor_le (G := G) hα hβ hτ (boxEmb hτ hL x e)
        have h7 : 0 ≤ (α + β) / τ := by positivity
        have h8 := (mean_mem_Icc (clusterWeight_pos (G := G) (S := ends) ha
          (far (dist τ) x (3 * n))) (reach_nonneg (S := ends) (far (dist τ) x (3 * n))
            (boxEmb hτ hL x e).1) fun O ↦ by split_ifs <;> norm_num).1
        exact mul_le_mul (mul_le_mul_of_nonneg_left h6 two_pos.le) h5 h8 (by positivity)
      · rw [nsmul_eq_mul]
        ring
  have h2 := abs_le.1 (key M T hL x hθ)
  have h3 := abs_le.1 (key M' T' hL' x' hθ')
  rw [abs_le]
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

end LGT.SpaceTime

end
