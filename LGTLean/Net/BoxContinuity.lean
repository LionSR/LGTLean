/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpaceTimeTiles

/-!
# Random clusters in a fixed box depend continuously on the couplings

* `LGT.RandomCluster.abs_mean_tilt_le`: if positive weights are multiplied by `λ ^ N` with
  `0 < λ ≤ 1`, the mean of a function with values in `[0, 1]` changes at most by `1 - λ` times the
  mean of `N`.
* `LGT.RandomCluster.abs_mean_open_le`, `LGT.RandomCluster.abs_mean_closed_le`: so for random
  clusters, if the odds in a set `S` are multiplied by `λ`, or divided by it.
* `LGT.SpaceTime.abs_boxMean_space_le`, `LGT.SpaceTime.abs_boxMean_time_le`: **in a box in space and
  time the mean changes at most by a constant times the change of a coupling, with a constant that
  depends on the box but not on the number of the time steps**, for every boundary. In a unit of
  time a finite box has in the mean only finitely many open bonds in space and closed bonds in time.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/SpaceTimeTorus.lean`.
-/

open Finset LGT.HomogeneousClusters LGT.BadChains LGT.DecisionTree LGT.RandomCluster

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT.RandomCluster

/-! ### Tilted weights -/

section Tilt

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- One half of `LGT.RandomCluster.abs_mean_tilt_le`. -/
theorem mean_sub_le_mean_tilt {μ μ' : Finset E → ℝ} (hμ : ∀ O, 0 < μ O) {κ lam : ℝ} (hκ : 0 < κ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) {N : Finset E → ℕ} (h : ∀ O, μ' O = κ * (μ O * lam ^ N O))
    {f : Finset E → ℝ} (hf0 : ∀ O, 0 ≤ f O) (hf1 : ∀ O, f O ≤ 1) :
    mean μ f - (1 - lam) * mean μ (fun O ↦ (N O : ℝ)) ≤ mean μ' f := by
  have hZ : 0 < ∑ O, μ O := sum_pos (fun O _ ↦ hμ O) univ_nonempty
  have hZ' : 0 < ∑ O, μ O * lam ^ N O :=
    sum_pos (fun O _ ↦ mul_pos (hμ O) (pow_pos h0 _)) univ_nonempty
  have h2 : ∑ O, μ O * lam ^ N O ≤ ∑ O, μ O := sum_le_sum fun O _ ↦
    mul_le_of_le_one_right (hμ O).le (pow_le_one₀ h0.le h1)
  have h3 : mean μ' f = (∑ O, f O * (μ O * lam ^ N O)) / ∑ O, μ O * lam ^ N O := by
    have h4 : ∑ O, f O * μ' O = κ * ∑ O, f O * (μ O * lam ^ N O) := by
      rw [mul_sum]
      exact sum_congr rfl fun O _ ↦ by rw [h, mul_left_comm]
    have h5 : ∑ O, μ' O = κ * ∑ O, μ O * lam ^ N O := by
      rw [mul_sum]
      exact sum_congr rfl fun O _ ↦ h O
    rw [mean, h4, h5, mul_div_mul_left _ _ hκ.ne']
  have h4 : 0 ≤ ∑ O, f O * (μ O * lam ^ N O) := sum_nonneg fun O _ ↦
    mul_nonneg (hf0 O) (mul_pos (hμ O) (pow_pos h0 _)).le
  rw [h3]
  refine le_trans ?_ (div_le_div_of_nonneg_left h4 hZ' h2)
  rw [mean, mean, ← mul_div_assoc, ← sub_div]
  refine div_le_div_of_nonneg_right ?_ hZ.le
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun O _ ↦ ?_
  -- the Bernoulli inequality
  have h5 : 1 - (1 - lam) * N O ≤ lam ^ N O := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ lam - 1 by linarith) (N O)
    rw [add_sub_cancel] at this
    linarith
  have h6 : 0 ≤ (1 - lam) * N O := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have h7 : f O - (1 - lam) * N O ≤ f O * lam ^ N O := by
    nlinarith [mul_le_mul_of_nonneg_left h5 (hf0 O), mul_nonneg (sub_nonneg.2 (hf1 O)) h6]
  nlinarith [mul_le_mul_of_nonneg_right h7 (hμ O).le]

/-- **Means of tilted weights.** -/
theorem abs_mean_tilt_le {μ μ' : Finset E → ℝ} (hμ : ∀ O, 0 < μ O) {κ lam : ℝ} (hκ : 0 < κ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) {N : Finset E → ℕ} (h : ∀ O, μ' O = κ * (μ O * lam ^ N O))
    {f : Finset E → ℝ} (hf0 : ∀ O, 0 ≤ f O) (hf1 : ∀ O, f O ≤ 1) :
    |mean μ' f - mean μ f| ≤ (1 - lam) * mean μ (fun O ↦ (N O : ℝ)) := by
  have hμ' : ∀ O, 0 < μ' O := fun O ↦ by
    rw [h]
    exact mul_pos hκ (mul_pos (hμ O) (pow_pos h0 _))
  have h2 := mean_sub_le_mean_tilt hμ hκ h0 h1 h hf0 hf1
  have h3 := mean_sub_le_mean_tilt hμ hκ h0 h1 h (f := fun O ↦ -1 * f O + 1)
    (fun O ↦ by linarith [hf1 O]) fun O ↦ by linarith [hf0 O]
  rw [mean_add_const hμ, mean_add_const hμ', mean_const_mul, mean_const_mul] at h3
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable {𝒢 : Type*} [CommGroup 𝒢] [Finite 𝒢] {K : E → Subgroup 𝒢} {D : Subgroup 𝒢}

/-- **Smaller odds in `S`.** -/
theorem abs_mean_open_le {a a' : E → ℝ} (ha : ∀ e, 0 < a e) {lam : ℝ} (h0 : 0 < lam)
    (h1 : lam ≤ 1) (S : Finset E) (h : ∀ e, a' e = if e ∈ S then lam * a e else a e)
    {f : Finset E → ℝ} (hf0 : ∀ O, 0 ≤ f O) (hf1 : ∀ O, f O ≤ 1) :
    |mean (weight K a' D) f - mean (weight K a D) f| ≤ (1 - lam) * ∑ e ∈ S, a e := by
  refine (abs_mean_tilt_le (weight_pos ha) one_pos h0 h1 (N := fun O ↦ #(O ∩ S)) (fun O ↦ ?_)
    hf0 hf1).trans (mul_le_mul_of_nonneg_left (mean_card_le ha S) (by linarith))
  have h2 : ∏ e ∈ O, a' e = (∏ e ∈ O, a e) * lam ^ #(O ∩ S) := by
    simp only [h]
    rw [← filter_mem_eq_inter, ← prod_const, prod_filter, ← prod_mul_distrib]
    exact prod_congr rfl fun e _ ↦ by split_ifs <;> ring
  rw [weight, weight, h2]
  ring

/-- A bond is closed with at most `Q` times the inverse of its odds. -/
theorem mean_notMem_le {a : E → ℝ} (ha : ∀ e, 0 < a e) {Q : ℕ} (hidx : ∀ e, (K e).index ≤ Q)
    (e : E) : mean (weight K a D) (fun O ↦ if e ∉ O then 1 else 0) ≤ Q / a e := by
  have hZ : 0 < ∑ O, weight K a D O := sum_pos (fun O _ ↦ weight_pos ha O) univ_nonempty
  rw [mean, div_le_iff₀ hZ]
  simp only [ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  have h1 : ∀ O ∈ univ.filter (fun O : Finset E ↦ e ∉ O),
      weight K a D O ≤ Q / a e * weight K a D (insert e O) := fun O hO ↦ by
    have he := (mem_filter.1 hO).2
    have h2 : (Nat.card (comp K D O) : ℝ) ≤ Q * Nat.card (comp K D (insert e O)) := by
      exact_mod_cast card_comp_le hidx e O
    rw [weight, weight, prod_insert he]
    calc _ ≤ (∏ i ∈ O, a i) * (Q * Nat.card (comp K D (insert e O))) :=
          mul_le_mul_of_nonneg_left h2 (prod_nonneg fun e _ ↦ (ha e).le)
      _ = _ := by
          have := (ha e).ne'
          field_simp
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (ha e).le)
  rw [← sum_image (g := fun O : Finset E ↦ insert e O) (f := weight K a D) fun O hO O' hO' h ↦ by
    have h2 := (mem_filter.1 hO).2
    have h3 := (mem_filter.1 hO').2
    have h4 : insert e O = insert e O' := h
    rw [← erase_insert h2, ← erase_insert h3, h4]]
  exact sum_le_univ_sum_of_nonneg fun O ↦ (weight_pos ha O).le

/-- **Larger odds in `S`.** -/
theorem abs_mean_closed_le {a a' : E → ℝ} (ha : ∀ e, 0 < a e) {Q : ℕ}
    (hidx : ∀ e, (K e).index ≤ Q) {lam : ℝ} (h0 : 0 < lam)
    (h1 : lam ≤ 1) (S : Finset E) (h : ∀ e, a' e = if e ∈ S then a e / lam else a e)
    {f : Finset E → ℝ} (hf0 : ∀ O, 0 ≤ f O) (hf1 : ∀ O, f O ≤ 1) :
    |mean (weight K a' D) f - mean (weight K a D) f| ≤ (1 - lam) * ∑ e ∈ S, Q / a e := by
  have h3 : mean (weight K a D) (fun O ↦ (#(S \ O) : ℝ)) ≤ ∑ e ∈ S, Q / a e := by
    have h1 : (fun O : Finset E ↦ (#(S \ O) : ℝ)) = fun O ↦ ∑ e ∈ S, if e ∉ O then 1 else 0 :=
      funext fun O ↦ by rw [sum_boole, ← sdiff_eq_filter]
    rw [h1, mean_sum]
    exact sum_le_sum fun e _ ↦ mean_notMem_le ha hidx e
  refine (abs_mean_tilt_le (weight_pos ha) (inv_pos.2 (pow_pos h0 #S)) h0 h1
    (N := fun O ↦ #(S \ O)) (fun O ↦ ?_) hf0 hf1).trans
      (mul_le_mul_of_nonneg_left h3 (by linarith))
  have h2 : ∏ e ∈ O, a' e = (∏ e ∈ O, a e) * (lam ^ #(O ∩ S))⁻¹ := by
    simp only [h]
    rw [← filter_mem_eq_inter, ← prod_const, prod_filter, ← prod_inv_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun e _ ↦ by split_ifs <;> simp [div_eq_mul_inv]
  have h4 : #S = #(O ∩ S) + #(S \ O) := by
    rw [inter_comm, card_inter_add_card_sdiff]
  have h5 : (lam ^ #S)⁻¹ * lam ^ #(S \ O) = (lam ^ #(O ∩ S))⁻¹ := by
    rw [h4, pow_add]
    have := (pow_pos h0 #(O ∩ S)).ne'
    have := (pow_pos h0 #(S \ O)).ne'
    field_simp
  rw [weight, weight, h2, ← h5]
  ring

end Tilt

end LGT.RandomCluster

namespace LGT.SpaceTime

variable {d M r : ℕ} [NeZero M] [NeZero r]

/-! ### The number of the bonds of a box -/

theorem card_cellBlock_le {N : ℕ} [NeZero N] (x : Vertex d M N) :
    #(cellBlock r x) ≤ 2 * (d + 1) * r := by
  classical
  have h1 : cellBlock r x ⊆
      ((range r ×ˢ (univ : Finset (Option (Fin d)))).image fun p ↦
        ((x.1, slabTime r x.2 p.1), p.2)) ∪
      ((range r ×ˢ (univ : Finset (Fin d))).image fun p ↦
        ((x.1 - Pi.single p.2 1, slabTime r x.2 p.1), some p.2)) := fun e he ↦ by
    obtain ⟨j, hj, h1, h2 | ⟨i, hi, h2⟩⟩ := mem_cellBlock.1 he
    · exact mem_union_left _ (mem_image.2 ⟨(j, e.2), mem_product.2 ⟨mem_range.2 hj, mem_univ _⟩,
        Prod.ext (Prod.ext h2.symm h1.symm) rfl⟩)
    · exact mem_union_right _ (mem_image.2 ⟨(j, i), mem_product.2 ⟨mem_range.2 hj, mem_univ _⟩,
        Prod.ext (Prod.ext h2.symm h1.symm) hi.symm⟩)
  refine (card_le_card h1).trans ((card_union_le _ _).trans
    ((add_le_add card_image_le card_image_le).trans ?_))
  simp only [card_product, card_range, card_univ, Fintype.card_option, Fintype.card_fin]
  nlinarith

/-- The number of the bonds of a box in a unit of time. -/
def boxConst (d R : ℕ) : ℕ := (2 * R + 1) ^ (d + 1) * (2 * (d + 1))

/-- The bonds of the cells that are not farther than `R` from `y`. -/
abbrev cellBox (r : ℕ) [NeZero r] (y : Vertex d M M) (R : ℕ) : Finset (Bond d M (M * r)) :=
  ball (cellBlock r) cellDist y R

theorem card_cellBox_le (y : Vertex d M M) (R : ℕ) : #(cellBox r y R) ≤ boxConst d R * r := by
  classical
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun z _ ↦ card_cellBlock_le z).trans ?_)
  rw [smul_eq_mul, boxConst, mul_assoc ((2 * R + 1) ^ (d + 1))]
  refine Nat.mul_le_mul_right _ (le_trans (le_of_eq ?_) (card_cells_near_le y R))
  congr 1
  ext z
  simp only [mem_filter, (isSystem_cells d M M r).dist_symm y z]

/-! ### The couplings in a box -/

variable {G : Type*} [CommGroup G] [Finite G] {q α β : ℝ} {y : Vertex d M M} {R : ℕ}
  {D : Subgroup (Vertex d M (M * r) → G)} {f : Finset (Bond d M (M * r)) → ℝ}

/-- The sum over the box of a number of the order of one time step. -/
theorem sum_cellBox_le {c : ℝ} (hc : 0 ≤ c) (S : Finset (cellBox r y R)) :
    ∑ _e ∈ S, c / (r : ℝ) ≤ boxConst d R * c := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  have h1 : (#S : ℝ) ≤ boxConst d R * r := by
    have h2 := (card_le_univ S).trans_eq (Fintype.card_coe _)
    exact_mod_cast h2.trans (card_cellBox_le y R)
  rw [sum_const, nsmul_eq_mul]
  calc _ ≤ boxConst d R * r * (c / r) := mul_le_mul_of_nonneg_right h1 (div_nonneg hc hr.le)
    _ = _ := by field_simp

/-- **The coupling in space**, for the boundary given by any subgroup `D`. -/
theorem abs_boxMean_space_le (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) {lam : ℝ} (h0 : 0 < lam)
    (h1 : lam ≤ 1) (hf0 : ∀ O, 0 ≤ f O) (hf1 : ∀ O, f O ≤ 1) :
    |boxMean (fun e ↦ constOn G (ends e)) D (odds q (lam * α) β r) (cellBox r y R) f -
      boxMean (fun e ↦ constOn G (ends e)) D (odds q α β r) (cellBox r y R) f| ≤
        (1 - lam) * (boxConst d R * α) := by
  classical
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  refine (abs_mean_open_le (fun e ↦ odds_pos hq hα hβ hr _) h0 h1
    (univ.filter fun e : cellBox r y R ↦ e.val.2 ≠ none) (fun e ↦ ?_) (fun _ ↦ hf0 _)
      fun _ ↦ hf1 _).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  · by_cases h : e.val.2 = none
    · simp [odds, h]
    · simp [odds, h, mul_div_assoc]
  · refine le_trans (le_of_eq (sum_congr rfl fun e he ↦ ?_)) (sum_cellBox_le hα.le _)
    simp [odds, (mem_filter.1 he).2]

/-- **The coupling in time**, for the boundary given by any subgroup `D`. -/
theorem abs_boxMean_time_le (hq : Nat.card G ≤ q) (hα : 0 < α) (hβ : 0 < β) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf0 : ∀ O, 0 ≤ f O) (hf1 : ∀ O, f O ≤ 1) :
    |boxMean (fun e ↦ constOn G (ends e)) D (odds q α (lam * β) r) (cellBox r y R) f -
      boxMean (fun e ↦ constOn G (ends e)) D (odds q α β r) (cellBox r y R) f| ≤
        (1 - lam) * (boxConst d R * β) := by
  classical
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  have hq0 : 0 < q := (Nat.cast_pos.2 Nat.card_pos).trans_le hq
  have hidx : ∀ e : cellBox r y R, (constOn G (ends e.val)).index ≤ Nat.card G := fun e ↦
    index_constOn_le (u := e.val.1) (v := e.val.1 + step e.val.2) fun x hx ↦ mem_ends.1 hx
  set S : Finset (cellBox r y R) := univ.filter fun e ↦ e.val.2 = none with hS
  have h2 : ∀ e : cellBox r y R, odds q α (lam * β) r e.val =
      if e ∈ S then odds q α β r e.val / lam else odds q α β r e.val := fun e ↦ by
    have he : e ∈ S ↔ e.val.2 = none := by rw [hS, mem_filter, and_iff_right (mem_univ e)]
    by_cases h : e.val.2 = none
    · simp only [he, h, odds, ite_true, div_div, mul_comm lam]
    · simp only [he, h, odds, ite_false]
  have h3 : ∑ e ∈ S, (Nat.card G : ℝ) / odds q α β r e.val ≤ boxConst d R * β := by
    refine le_trans (sum_le_sum fun e he ↦ ?_) (sum_cellBox_le hβ.le S)
    rw [odds, ite_eq_left (mem_filter.1 he).2, div_div_eq_mul_div,
      div_le_div_iff₀ (mul_pos hq0 hr) hr]
    nlinarith [mul_le_mul_of_nonneg_right hq (mul_pos hβ hr).le]
  exact (abs_mean_closed_le (D := D) (fun e : cellBox r y R ↦ odds_pos hq0 hα hβ hr e.val) hidx
    h0 h1 S h2 (f := fun I ↦ f (ofBox I)) (fun _ ↦ hf0 _) fun _ ↦ hf1 _).trans
      (mul_le_mul_of_nonneg_left h3 (by linarith))

end LGT.SpaceTime

end
