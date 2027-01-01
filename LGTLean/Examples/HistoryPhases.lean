/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryChains
import LGTLean.Examples.HistoryComparison
import LGTLean.Examples.HistoryPressure
import LGTLean.Net.ContourSea

/-!
# The calm and the disordered cells of the histories

The values of the links, the cuts and the marks have a joint law, `LGT.HistoryCells.law`. A cell is
calm, disordered or spoiled (`LGTLean/Examples/HistoryClusters.lean`).

* `LGT.HistoryCells.isTwoPhase_law`: **the calm and the disordered cells are two phases** in the
  sense of `LGT.ContourField.IsTwoPhase`: they are never neighbours, and given cells are all spoiled
  with at most the probability `v ^ 6` for each.
* `LGT.HistoryCells.flatDensity_le_of_wild`, `LGT.HistoryCells.le_flatDensity_of_calm`: if three
  quarters of the cells are disordered, the density of the flat plaquettes is at most `1/4`, and if
  three quarters are calm, it is at least `3/4`.

The group is an arbitrary finite group.
-/

open Finset Function Relation LGT.Clusters LGT.ContourField

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.HistoryCells

open GroupElement HomogeneousClusters SpaceTime

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

/-! ### The law of the histories -/

/-- The values, the cuts and the marks. -/
abbrev Data (G : Type*) (ℓ r : ℕ) : Type _ :=
  (Site ℓ r → G) × Finset (Site ℓ r) × Finset (PlaqTime ℓ r)

/-- **The probabilities** of the values, the cuts and the marks. -/
def law (G : Type*) [Group G] [Fintype G] [DecidableEq G] (ℓ r : ℕ) [NeZero ℓ] [NeZero r]
    (x w : ℝ) (ω : Data G ℓ r) : ℝ :=
  jointWeight x w ω.1 ω.2.1 ω.2.2 / ∑ g : Site ℓ r → G, circleWeight x w g

theorem law_nonneg {x w : ℝ} (hx : 0 ≤ x) (hw : 1 ≤ w) (ω : Data G ℓ r) : 0 ≤ law G ℓ r x w ω :=
  div_nonneg (mul_nonneg (cutWeight_nonneg hx _ _) (markWeight_nonneg hw _ _))
    (sum_nonneg fun g _ ↦ circleWeight_nonneg hx (zero_le_one.trans hw) g)

open scoped Classical in
theorem eventWeight_law (x w : ℝ) (S : Set (Data G ℓ r)) :
    eventWeight (law G ℓ r x w) S = (∑ g : Site ℓ r → G, ∑ K, ∑ M,
      if (g, K, M) ∈ S then jointWeight x w g K M else 0) /
        ∑ g : Site ℓ r → G, circleWeight x w g := by
  rw [eventWeight, Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun g _ ↦ ?_
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun K _ ↦ ?_
  rw [sum_div]
  refine sum_congr rfl fun M _ ↦ ?_
  rw [Set.indicator_apply]
  split_ifs
  · rfl
  · rw [zero_div]

open scoped Classical in
/-- An event of the values. -/
theorem eventWeight_law_values (x w : ℝ) (S : Set (Site ℓ r → G)) :
    eventWeight (law G ℓ r x w) {ω | ω.1 ∈ S} =
      (∑ g : Site ℓ r → G, if g ∈ S then circleWeight x w g else 0) /
        ∑ g : Site ℓ r → G, circleWeight x w g := by
  rw [eventWeight_law]
  congr 1
  refine sum_congr rfl fun g _ ↦ ?_
  simp only [Set.mem_ofPred_eq]
  split_ifs
  · rw [← sum_jointWeight]
  · simp

/-! ### The two phases -/

/-- The calm cells. -/
def calmSet (ω : Data G ℓ r) : Set (TorusSite 3 (2 * ℓ)) := {b | IsCalm ω.1 ω.2.1 ω.2.2 b}

/-- The disordered cells. -/
def wildSet (ω : Data G ℓ r) : Set (TorusSite 3 (2 * ℓ)) :=
  {b | IsDisordered r (b 0, b 1) (slice ω.1 (b 2))}

theorem not_ordered_of_disordered {g : Site ℓ r → G} {b : Fin 3 → ZMod (2 * ℓ)}
    (h : IsDisordered r (b 0, b 1) (slice g (b 2))) : ¬ IsOrderedBox g b := fun h' ↦
  h.2 0 (Nat.zero_le r) (h' 0 (Nat.zero_le r)).2

/-- An ordered and a disordered cell are not neighbours. -/
theorem not_next {g : Site ℓ r → G} {b c : Fin 3 → ZMod (2 * ℓ)} {k : Fin 3}
    (h : c = b + Pi.single k 1 ∨ b = c + Pi.single k 1) (hb : IsOrderedBox g b)
    (hc : IsDisordered r (c 0, c 1) (slice g (c 2))) : False := by
  have h1 := not_ordered_of_disordered hc
  have h2 : ¬ IsBadBox g b := fun h ↦ h.1 hb
  have h3 : ¬ IsBadBox g c := fun h ↦ h.2 hc
  rcases h with rfl | rfl
  · exact (isBadBox_or g b k fun h ↦ h1 (h.1 hb)).elim h2 h3
  · exact (isBadBox_or g c k fun h ↦ h1 (h.2 hb)).elim h3 h2

/-- **The calm and the disordered cells are two phases**: they are never neighbours, and the other
cells are improbable. -/
theorem isTwoPhase_law {x w δ v : ℝ} (hx : 0 ≤ x) (hrx : r * x ≤ 1) (hw : 1 ≤ w)
    (h : ∀ A : Finset (Fin 3 → ZMod (2 * ℓ)), closedSum G r x w (fun b ↦ decide (b ∈ A)) ≤
      (∑ g : Site ℓ r → G, circleWeight x w g) * δ ^ #A)
    (hδ : 0 ≤ δ) (hv : δ + 4 * √(r * x) + ((w ^ 4) ^ (r - 1))⁻¹ ≤ v ^ 6) :
    IsTwoPhase (law G ℓ r x w) calmSet wildSet v where
  nonneg := law_nonneg hx hw
  disjoint ω b hb h := not_ordered_of_disordered h hb.1
  next ω b i := ⟨fun h h' ↦ not_next (.inl rfl) h.1 h', fun h h' ↦ not_next (.inr rfl) h'.1 h⟩
  outside T := by
    classical
    have h1 : 0 ≤ ∑ g : Site ℓ r → G, circleWeight x w g :=
      sum_nonneg fun g _ ↦ circleWeight_nonneg hx (zero_le_one.trans hw) g
    rw [eventWeight_law, pow_mul]
    refine div_le_of_le_mul₀ h1 (pow_nonneg ((by positivity : (0 : ℝ) ≤ _).trans hv) _) ?_
    refine le_trans (le_of_eq ?_) ((sum_spoiled_le hx hrx hw h T).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hv _) h1))
    refine sum_congr rfl fun g _ ↦ sum_congr rfl fun K _ ↦ sum_congr rfl fun M _ ↦ ?_
    by_cases hh : ∀ b ∈ T, IsSpoiled g K M b
    · rw [ite_eq_left hh, ite_eq_left (show (g, K, M) ∈ _ from hh)]
    · rw [ite_eq_right hh, ite_eq_right (show ¬ (g, K, M) ∈ _ from hh)]

/-! ### The density of the flat plaquettes -/

/-- The sum over the slabs. -/
theorem sum_slab (F : ZMod (2 * ℓ * r) → ℝ) :
    ∑ n : ZMod (2 * ℓ), ∑ j ∈ range r, F (slabStart ℓ r n + (j : ℕ)) = ∑ t, F t := by
  have h := prod_slab (ℓ := ℓ) (r := r) fun t ↦ Real.exp (F t)
  simp only [← Real.exp_sum] at h
  exact Real.exp_injective h

open scoped Classical in
/-- **The density of the flat plaquettes, by the cells.** -/
theorem flatDensity_mul (g : Site ℓ r → G) :
    flatDensity g * (r * (2 * ℓ : ℕ) ^ 3) = ∑ b : TorusSite 3 (2 * ℓ),
      (#((range r).filter fun j ↦ Flat (b 0, b 1) (slice g (b 2) j)) : ℝ) := by
  classical
  have h1 : (0 : ℝ) < r * (2 * ℓ : ℕ) ^ 3 := by
    have := NeZero.pos ℓ
    have := NeZero.pos r
    positivity
  have h2 : (Fintype.card (ZMod (2 * ℓ * r) × (ZMod (2 * ℓ) × ZMod (2 * ℓ))) : ℝ) =
      r * (2 * ℓ : ℕ) ^ 3 := by
    simp only [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  rw [flatDensity, h2, div_mul_cancel₀ _ h1.ne', ← sum_slab]
  have h3 : ∀ b : TorusSite 3 (2 * ℓ),
      (#((range r).filter fun j ↦ Flat (b 0, b 1) (slice g (b 2) j)) : ℝ) =
        ∑ j ∈ range r, if Flat (b 0, b 1) (slice g (b 2) j) then 1 else 0 := fun b ↦ by
    rw [sum_boole]
  have h4 : ∑ b : TorusSite 3 (2 * ℓ), ∑ j ∈ range r,
      (if Flat (b 0, b 1) (slice g (b 2) j) then (1 : ℝ) else 0) =
        ∑ n, ∑ p, ∑ j ∈ range r, if Flat p (slice g n j) then (1 : ℝ) else 0 := by
    let ψ : (Fin 3 → ZMod (2 * ℓ)) ≃ ZMod (2 * ℓ) × (ZMod (2 * ℓ) × ZMod (2 * ℓ)) :=
      { toFun b := (b 2, (b 0, b 1))
        invFun q := ![q.2.1, q.2.2, q.1]
        left_inv b := by funext i; fin_cases i <;> rfl
        right_inv q := rfl }
    rw [← Fintype.sum_prod_type' fun n p ↦
      ∑ j ∈ range r, if Flat p (slice g n j) then (1 : ℝ) else 0]
    exact Fintype.sum_equiv ψ _ _ fun b ↦ rfl
  rw [sum_congr rfl fun b _ ↦ h3 b, h4]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [flatCount, sum_boole]
  rfl

theorem two_mul_pos : (0 : ℝ) < r * (2 * ℓ : ℕ) ^ 3 := by
  have := NeZero.pos ℓ
  have := NeZero.pos r
  positivity

/-- **Many disordered cells give a small density.** -/
theorem flatDensity_le_of_wild {ω : Data G ℓ r}
    (h : 3 * (2 * ℓ) ^ 3 ≤ 4 * Set.ncard (wildSet ω)) : flatDensity ω.1 ≤ 1 / 4 := by
  classical
  have h0 := two_mul_pos (ℓ := ℓ) (r := r)
  refine le_of_mul_le_mul_right ?_ h0
  rw [flatDensity_mul]
  set W : Finset (TorusSite 3 (2 * ℓ)) := (wildSet ω).toFinset with hW
  have hWc : 3 * (2 * ℓ) ^ 3 ≤ 4 * #W := by rwa [Set.ncard_eq_toFinset_card'] at h
  have h1 : ∀ b : TorusSite 3 (2 * ℓ),
      (#((range r).filter fun j ↦ Flat (b 0, b 1) (slice ω.1 (b 2) j)) : ℝ) ≤
        r * if b ∈ W then 0 else 1 := fun b ↦ by
    by_cases hb : b ∈ W
    · have h2 : IsDisordered r (b 0, b 1) (slice ω.1 (b 2)) := Set.mem_toFinset.1 hb
      rw [ite_eq_left hb, mul_zero, filter_eq_empty_iff.2 fun j hj ↦ h2.2 j (mem_range.1 hj).le]
      simp
    · rw [ite_eq_right hb, mul_one]
      exact_mod_cast (card_filter_le _ _).trans (card_range r).le
  refine (sum_le_sum fun b _ ↦ h1 b).trans ?_
  rw [← mul_sum, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r)
  have h2 : ∑ b : TorusSite 3 (2 * ℓ), (if b ∈ W then (0 : ℝ) else 1) = #Wᶜ := by
    simp [sum_ite, filter_not, compl_eq_univ_sdiff]
  have h3 : #W + #Wᶜ = (2 * ℓ) ^ 3 := by
    rw [card_add_card_compl, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have h4 : 4 * #Wᶜ ≤ (2 * ℓ) ^ 3 := by omega
  rw [h2]
  have h5 : (4 * #Wᶜ : ℝ) ≤ (2 * ℓ : ℕ) ^ 3 := by exact_mod_cast h4
  linarith

/-- **Many calm cells give a large density.** -/
theorem le_flatDensity_of_calm {ω : Data G ℓ r}
    (h : 3 * (2 * ℓ) ^ 3 ≤ 4 * Set.ncard (calmSet ω)) : 3 / 4 ≤ flatDensity ω.1 := by
  classical
  have h0 := two_mul_pos (ℓ := ℓ) (r := r)
  refine le_of_mul_le_mul_right ?_ h0
  rw [flatDensity_mul]
  set W : Finset (TorusSite 3 (2 * ℓ)) := (calmSet ω).toFinset with hW
  have hWc : 3 * (2 * ℓ) ^ 3 ≤ 4 * #W := by rwa [Set.ncard_eq_toFinset_card'] at h
  have h1 : ∀ b ∈ W, (r : ℝ) ≤
      #((range r).filter fun j ↦ Flat (b 0, b 1) (slice ω.1 (b 2) j)) := fun b hb ↦ by
    have h2 : IsOrderedBox ω.1 b := (Set.mem_toFinset.1 hb).1
    rw [filter_true_of_mem fun j hj ↦ (h2 j (mem_range.1 hj).le).2, card_range]
  calc _ ≤ ∑ _b ∈ W, (r : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_left_comm, mul_comm (#W : ℝ)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r)
        have h5 : (3 * (2 * ℓ : ℕ) ^ 3 : ℝ) ≤ 4 * #W := by exact_mod_cast hWc
        linarith
    _ ≤ _ := sum_le_sum h1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ W) fun b _ _ ↦ Nat.cast_nonneg _

end LGT.HistoryCells

end
