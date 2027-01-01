/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryComparison
import LGTLean.Examples.HistoryTraceComparison

/-!
# From link histories to random clusters at the same coupling

For large even tori and sufficiently many steps per slab the ordinary random-cluster
law is bounded above by `4 q³` times the law on bonds from the histories. Neither a
change in the coupling nor monotonicity of the observable is needed. In particular
this comparison preserves exponentially small probabilities at a corner.

The subgroup comparison costs at most `q` times the cardinality of the kernel of the
history map. That cardinality cancels in the ratio of partition functions.
-/

open Filter Finset LGT.Clusters LGT.HomogeneousClusters LGT.DecisionTree LGT.RandomCluster

noncomputable section

namespace LGT.HistoryCells

open GroupElement AbelianPotts SpaceTime

variable {G : Type*} [CommGroup G] [Fintype G] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

local notation "V" => SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)

theorem weight_cycles_le {u : TBond ℓ r → ℝ} (hu : ∀ e, 0 ≤ u e) (η : Finset (TBond ℓ r)) :
    weight (vanish G) u (cycles G ℓ r) η ≤
      Fintype.card G * (Nat.card (historyCycle G ℓ r).ker : ℝ) *
        weight (vanish G) u (historyCycle G ℓ r).range η := by
  have he : ∀ D, weight (vanish G) u D ∅ = Nat.card D := fun D ↦ by
    simp [weight, RandomCluster.comp]
  have h := weight_mul_weight_le (K := vanish G) hu range_historyCycle_le η ∅
  rw [inter_empty, union_empty, he, he] at h
  have h1 : (Nat.card (cycles G ℓ r) : ℝ) ≤
      Fintype.card G * (Nat.card (historyCycle G ℓ r).ker : ℝ) *
        Nat.card (historyCycle G ℓ r).range := by
    exact_mod_cast card_cycles_le_ker_mul_range (G := G) (ℓ := ℓ) (r := r)
  refine le_of_mul_le_mul_right (h.trans ?_) (Nat.cast_pos.mpr Nat.card_pos)
  rw [mul_right_comm _ _ (Nat.card (historyCycle G ℓ r).range : ℝ)]
  exact mul_le_mul_of_nonneg_right h1 (weight_nonneg hu _ _)

variable {a b x w : ℝ}

omit [NeZero ℓ] [NeZero r] in
/-- The complementary odds of the FK law are exactly the odds of closed bonds in
the history expansion. -/
theorem closedOdds_eq (ha : 0 < a)
    (hx : x = a / Fintype.card G / r) (hw : w ^ 4 = 1 + b / r) :
    closedOdds (ℓ := ℓ) (r := r) x w = fun e ↦
      Fintype.card G / odds (Fintype.card G) a b r e := by
  funext e
  rw [closedOdds, odds, hw, hx]
  split <;> field_simp
  ring

/-- Exact normalization of the *unrestricted* cycle sum. -/
theorem pathSum_eq_sum_cycles (ha : 0 < a) (hb : 0 < b)
    (hx : x = a / Fintype.card G / r) (hw : w ^ 4 = 1 + b / r) :
    PottsTrace.pathSum (fun e : (Fin 2 → ZMod (2 * ℓ)) × Fin 2 ↦ e.1) torusDst
        (spaceTwist (1 : Fin 2 → Dual G)) (2 * ℓ * r) (fun _ ↦ 1) (a / r) (b / r) =
      x ^ (2 * Fintype.card V) * ∑ η, weight (vanish G) (closedOdds x w) (cycles G ℓ r) η := by
  let q : ℝ := Fintype.card G
  let u := odds (d := 2) (M := 2 * ℓ) (T := 2 * ℓ * r) q a b r
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  have hx0 : 0 < x := by rw [hx]; positivity
  have hu : ∀ e, 0 < u e := odds_pos hq ha hb (by positivity)
  have hc : closedOdds (ℓ := ℓ) (r := r) x w = fun e ↦ q / u e :=
    closedOdds_eq ha hx hw
  have hp : (∏ e, q / u e) = (b / r) ^ Fintype.card V / x ^ (2 * Fintype.card V) := by
    rw [← hc, Fintype.prod_prod_type]
    simp only [Fintype.prod_option, closedOdds, hw, Option.some_ne_none, ite_false, ite_true,
      add_sub_cancel_left, prod_const, card_univ, Fintype.card_fin]
    rw [pow_mul, ← div_pow]
    congr 1
    field_simp
  rw [pathSum_twist 1 hb (by positivity), card_dual, ← pow_mul, mul_sum, mul_sum]
  simp only [isCompatible_one, ite_true, one_mul]
  refine Fintype.sum_equiv (Equiv.ofBijective compl compl_bijective) _ _ fun O ↦ ?_
  have h := clusterWeight_mul_eq (G := G) hu O
  rw [hp, ← hc] at h
  rw [show Fintype.card (Fin 2 → ZMod (2 * ℓ)) * (2 * ℓ * r) = Fintype.card V by
    rw [Fintype.card_prod, ZMod.card]]
  rw [div_pow]
  simp only [Equiv.ofBijective_apply]
  change ((b / r) ^ Fintype.card V / q ^ Fintype.card V) *
    clusterWeight (Dual G) ends u ∅ O = _
  change _ = _ * q ^ Fintype.card V at h
  field_simp at h ⊢
  linear_combination h

variable [DecidableEq G]

/-- Exact normalization of the cycle sum over the image of the histories. -/
theorem trace_eq_sum_range (hx : 0 < x) (hw : 0 < w) :
    (stepMatrix G ℓ x w ^ (2 * ℓ * r)).trace =
      x ^ (2 * Fintype.card V) * Nat.card (historyCycle G ℓ r).ker *
        ∑ η, weight (vanish G) (closedOdds x w) (historyCycle G ℓ r).range η := by
  have h := sum_jointWeight_mul_eq (G := G) (ℓ := ℓ) (r := r) hx w fun _ ↦ 1
  simp only [one_mul, sum_jointWeight, sum_circleWeight_eq_trace hw] at h
  have hs := trace_stepMatrix_eq (G := G) (ℓ := ℓ) hw x (fun _ ↦ 1) (fun _ ↦ 1)
    (2 * ℓ * r) 0
  simp only [Matrix.diagonal_one, one_mul, pow_zero, mul_one] at hs
  exact hs.trans h


/-- A trace bound pays for the normalization of every nonnegative observable. -/
theorem mean_le_of_trace_le {C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x = a / Fintype.card G / r) (hw : w ^ 4 = 1 + b / r) (hw0 : 0 < w)
    (htr : (stepMatrix G ℓ x w ^ (2 * ℓ * r)).trace ≤ C *
      PottsTrace.pathSum (fun e : (Fin 2 → ZMod (2 * ℓ)) × Fin 2 ↦ e.1) torusDst
        (spaceTwist (1 : Fin 2 → Dual G)) (2 * ℓ * r) (fun _ ↦ 1) (a / r) (b / r))
    {f : Finset (TBond ℓ r) → ℝ} (hf : ∀ O, 0 ≤ f O) :
    mean (clusterWeight (Dual G) ends (odds (Fintype.card G) a b r) ∅) f ≤
      C * Fintype.card G * historyMean G ℓ r x w f := by
  let q : ℝ := Fintype.card G
  let c : ℝ := Nat.card (historyCycle G ℓ r).ker
  let μ := weight (vanish G) (closedOdds x w) (cycles G ℓ r)
  let ν := weight (vanish G) (closedOdds x w) (historyCycle G ℓ r).range
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hx0 : 0 < x := by rw [hx]; positivity
  have ha0 : ∀ e : TBond ℓ r, 0 < odds q a b r e := odds_pos hq ha hb hr
  have hu : ∀ e : TBond ℓ r, 0 ≤ closedOdds x w e := fun e ↦ by
    rw [closedOdds_eq ha hx hw]
    exact (div_pos hq (ha0 e)).le
  have hμ : 0 < ∑ η, μ η := sum_weight_pos hu _
  have hν : 0 < ∑ η, ν η := sum_weight_pos hu _
  have hbound : c * (∑ η, ν η) ≤ C * ∑ η, μ η := by
    rw [trace_eq_sum_range hx0 hw0, pathSum_eq_sum_cycles ha hb hx hw, mul_assoc,
      mul_left_comm C] at htr
    exact le_of_mul_le_mul_left htr (pow_pos hx0 _)
  have hsum : (∑ η, f ηᶜ * μ η) ≤ q * c * ∑ η, f ηᶜ * ν η := by
    rw [mul_sum]
    refine sum_le_sum fun η _ ↦ ?_
    rw [mul_left_comm (q * c)]
    exact mul_le_mul_of_nonneg_left (weight_cycles_le hu η) (hf _)
  have hpos : 0 ≤ ∑ η, f ηᶜ * ν η :=
    sum_nonneg fun η _ ↦ mul_nonneg (hf _) (weight_nonneg hu _ _)
  rw [mean_clusterWeight_eq ha0, ← closedOdds_eq ha hx hw, historyMean_eq hx0 w, mean, mean,
    ← mul_div_assoc]
  refine (div_le_div_iff₀ hμ hν).mpr ((mul_le_mul_of_nonneg_right hsum hν.le).trans ?_)
  linear_combination q * (∑ η, f ηᶜ * ν η) * hbound

variable (G) in
/-- The spatial threshold is uniform on a bounded interval of positive magnetic
couplings. The time mesh can depend on both size and coupling. -/
theorem eventually_mean_le_history_on {u v B : ℝ} (hu : 0 < u) (huv : u ≤ v) (hB : 0 < B) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ∀ a ∈ Set.Icc u v, ∀ b : ℝ, 0 < b → b ≤ B →
      ∀ᶠ m : ℕ in atTop,
      ∀ x w : ℝ, x = a / Fintype.card G / ((m : ℝ) + 1) →
      w ^ 4 = 1 + b / ((m : ℝ) + 1) → 0 < w →
      ∀ f : Finset (TBond ℓ (m + 1)) → ℝ, (∀ O, 0 ≤ f O) →
      mean (clusterWeight (Dual G) ends (odds (Fintype.card G) a b ((m : ℝ) + 1)) ∅) f ≤
        4 * (Fintype.card G : ℝ) ^ 3 * historyMean G ℓ (m + 1) x w f := by
  filter_upwards [eventually_trace_le_on G hu huv hB] with ℓ hℓ
  intro inst a ha0 b hb hbB
  have ha := hu.trans_le ha0.1
  filter_upwards [hℓ a ha0 b hb hbB] with m hm
  intro x w hx hw hw0 f hf
  have h := hm w hw
  rw [← hx] at h
  rw [pow_succ, ← mul_assoc]
  have h1 := mean_le_of_trace_le (G := G) (ℓ := ℓ) (r := m + 1)
    (C := 4 * (Fintype.card G : ℝ) ^ 2) (x := x) (w := w) ha hb
    (by simpa only [Nat.cast_add, Nat.cast_one] using hx)
    (by simpa only [Nat.cast_add, Nat.cast_one] using hw) hw0
    (by simpa only [Nat.cast_add, Nat.cast_one] using h) hf
  simpa only [Nat.cast_add, Nat.cast_one] using h1

variable (G) in
theorem eventually_mean_le_history_of_le (ha : 0 < a) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ∀ b : ℝ, 0 < b → b ≤ B →
      ∀ᶠ m : ℕ in atTop,
      ∀ x w : ℝ, x = a / Fintype.card G / ((m : ℝ) + 1) →
      w ^ 4 = 1 + b / ((m : ℝ) + 1) → 0 < w →
      ∀ f : Finset (TBond ℓ (m + 1)) → ℝ, (∀ O, 0 ≤ f O) →
      mean (clusterWeight (Dual G) ends (odds (Fintype.card G) a b ((m : ℝ) + 1)) ∅) f ≤
        4 * (Fintype.card G : ℝ) ^ 3 * historyMean G ℓ (m + 1) x w f := by
  filter_upwards [eventually_mean_le_history_on G ha le_rfl hB] with ℓ h inst
  exact h a ⟨le_rfl, le_rfl⟩

variable (G) in
/-- **Same-coupling comparison, including the critical point.** On large even tori,
for sufficiently fine time discretizations, every nonnegative observable of the open
bonds in the FK law is bounded by `4 q³` times its mean in the histories. -/
theorem eventually_mean_le_history (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ∀ᶠ m : ℕ in atTop,
      ∀ x w : ℝ, x = a / Fintype.card G / ((m : ℝ) + 1) →
      w ^ 4 = 1 + b / ((m : ℝ) + 1) → 0 < w →
      ∀ f : Finset (TBond ℓ (m + 1)) → ℝ, (∀ O, 0 ≤ f O) →
      mean (clusterWeight (Dual G) ends (odds (Fintype.card G) a b ((m : ℝ) + 1)) ∅) f ≤
        4 * (Fintype.card G : ℝ) ^ 3 * historyMean G ℓ (m + 1) x w f := by
  filter_upwards [eventually_mean_le_history_of_le G ha hb] with ℓ hℓ inst
  exact hℓ b hb le_rfl

end LGT.HistoryCells

end
