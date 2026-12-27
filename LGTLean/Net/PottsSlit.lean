/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PottsMeans

/-!
# Local operators in the quantum Potts model as sums over clusters

The quantum Potts model on the torus `(ℤ/M)^d` with twists `γ` (`LGT.SpaceTime.pottsMatrix`), a set
`B` of vertices and the operators `|u⟩⟨w|` on the spins in `B` (`LGT.PottsTrace.unitOperator`).

* `LGT.PottsTrace.trace_unitOperator_mul_pow`: the trace of the product of `|u⟩⟨w|` and `N` steps in
  time is a sum over the spins in space and time in which the spins at the time `0` are `w` in `B`,
  and the last step ends at `u` in `B` in place of the spins at the time `0`.
* `LGT.SpaceTime.slitSum_eq`: as a sum over the open bonds.
* `LGT.SpaceTime.abs_slitSum_sub_le`: **if no coordinate of a vertex in `B` is less than `n` or at
  least `M - n`, the sums with the twist `γ` and without a twist differ by at most the weight of the
  clusters in which a vertex is joined to the distance `n`.** The bound does not depend on `u`, `w`
  and `B`.

*Proof of the last statement.* If no vertex is joined to the distance `n`, there are spins that
satisfy the conditions with the twist at all open bonds and are trivial in `B`. The multiplication
with them is a bijection between the spins that are counted. In any case at most as many spins are
counted as without the operator, since the quotient of two of them satisfies the conditions without
a twist.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset Filter Matrix LGT.Clusters LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters
  LGT.PottsTrace
open scoped Topology Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.PottsTrace

/-! ### The operators `|u⟩⟨w|` -/

variable {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]

/-- The spins `u` in `B` and `s` outside. -/
def patch (B : Finset X) (u s : X → K) : X → K := fun v ↦ if v ∈ B then u v else s v

/-- **The operator `|u⟩⟨w|` on the spins in `B`.** -/
def unitOperator (B : Finset X) (u w : X → K) : Matrix (X → K) (X → K) ℝ :=
  .of fun s s' ↦ if (∀ v ∈ B, s' v = w v) ∧ s = patch B u s' then 1 else 0

/-- The trace as a sum over paths. -/
theorem trace_unitOperator_mul_pow (B : Finset X) (u w : X → K) (A : Matrix (X → K) (X → K) ℝ)
    {T : ℕ} [NeZero T] : (unitOperator B u w * A ^ T).trace =
      ∑ s : ZMod T → X → K, (if ∀ v ∈ B, s 0 v = w v then 1 else 0) *
        ∏ i, A (s i) (if i + 1 = 0 then patch B u (s (i + 1)) else s (i + 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne T)
  change _ = ∑ s : Fin (n + 1) → X → K, (if ∀ v ∈ B, s 0 v = w v then (1 : ℝ) else 0) *
    ∏ i, A (s i) (if i + 1 = 0 then patch B u (s (i + 1)) else s (i + 1))
  have h0 : ∀ P : Matrix (X → K) (X → K) ℝ, (unitOperator B u w * P).trace =
      ∑ x, (if ∀ v ∈ B, x v = w v then 1 else 0) * P x (patch B u x) := fun P ↦ by
    rw [trace_mul_comm, trace]
    simp only [diag_apply, Matrix.mul_apply, unitOperator, of_apply]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_eq_single (patch B u x) (fun y _ hy ↦ by
      rw [ite_eq_right fun h ↦ hy h.2, mul_zero]) fun h ↦ (h (mem_univ _)).elim, mul_comm]
    congr 1
    exact ite_congr (propext (and_iff_left rfl)) (fun _ ↦ rfl) fun _ ↦ rfl
  have h1 : ∀ s : Fin (n + 1) → X → K, ∏ i, A (s i)
      (if i + 1 = 0 then patch B u (s (i + 1)) else s (i + 1)) =
        (∏ i : Fin n, A (s i.castSucc) (s i.succ)) * A (s (Fin.last n)) (patch B u (s 0)) :=
    fun s ↦ by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine prod_congr rfl fun i _ ↦ ?_
        rw [Fin.coeSucc_eq_succ, ite_eq_right (Fin.succ_ne_zero i)]
      · rw [Fin.last_add_one, ite_eq_left rfl]
  rw [h0]
  simp only [h1, pow_succ_apply_eq_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_eq_single (s 0) (fun y _ hy ↦ by rw [ite_eq_right hy.symm, mul_zero])
    fun h ↦ (h (mem_univ _)).elim, ite_eq_left (c := s 0 = s 0) rfl]

end LGT.PottsTrace

namespace LGT.SpaceTime

variable {d M T : ℕ} [NeZero M] [NeZero T] {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]

/-! ### The sum over the clusters -/

/-- The condition at a bond, if the bonds in time from the last step to the vertices of `B` ask for
the spins `u`. -/
def IsSlit (γ : Fin d → K) (B : Finset (Fin d → ZMod M)) (u : (Fin d → ZMod M) → K)
    (g : Vertex d M T → K) (e : Bond d M T) : Prop :=
  if e.2 = none ∧ e.1.2 + 1 = 0 ∧ e.1.1 ∈ B then g e.1 = u e.1.1
  else g e.1 * twist γ e = g (e.1 + step e.2)

open scoped Classical in
/-- The spins that are counted for a set of open bonds. -/
def slitSpins (γ : Fin d → K) (B : Finset (Fin d → ZMod M)) (u w : (Fin d → ZMod M) → K)
    (O : Finset (Bond d M T)) : Finset (Vertex d M T → K) :=
  univ.filter fun g ↦ (∀ v ∈ B, g (v, 0) = w v) ∧ ∀ e ∈ O, IsSlit γ B u g e

/-- The sum over the spins in space and time. -/
def slitSum (T : ℕ) [NeZero T] (γ : Fin d → K) (B : Finset (Fin d → ZMod M))
    (u w : (Fin d → ZMod M) → K) (α β τ : ℝ) : ℝ :=
  (unitOperator B u w * stepMatrix (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst
    (spaceTwist γ) (α / τ) (β / τ) ^ T).trace

/-- **The sum as a sum over the open bonds.** -/
theorem slitSum_eq (γ : Fin d → K) (B : Finset (Fin d → ZMod M)) (u w : (Fin d → ZMod M) → K)
    {α β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) : slitSum T γ B u w α β τ =
      ((β / τ / Fintype.card K) ^ Fintype.card (Fin d → ZMod M)) ^ T *
        ∑ O : Finset (Bond d M T), (∏ e ∈ O, odds (Fintype.card K) α β τ e) *
          (slitSpins γ B u w O).card := by
  classical
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  set ind : Bond d M T → (Vertex d M T → K) → ℝ := fun e g ↦
    if IsSlit γ B u g e then 1 else 0 with hind
  have h1 : ∀ g : Vertex d M T → K, (∏ i : ZMod T,
      stepMatrix (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst (spaceTwist γ) (α / τ) (β / τ)
        (fun y ↦ g (y, i)) (if i + 1 = 0 then patch B u (fun y ↦ g (y, i + 1)) else
          fun y ↦ g (y, i + 1))) =
      ((β / τ / Fintype.card K) ^ Fintype.card (Fin d → ZMod M)) ^ T *
        ∏ e : Bond d M T, (1 + odds (Fintype.card K) α β τ e * ind e g) := fun g ↦ by
    have h2 : ∀ (i : ZMod T) (y : Fin d → ZMod M),
        (if g (y, i) = (if i + 1 = 0 then patch B u (fun y ↦ g (y, i + 1)) else
          fun y ↦ g (y, i + 1)) y then (1 : ℝ) else 0) + β / τ / Fintype.card K =
          β / τ / Fintype.card K *
          (1 + odds (Fintype.card K) α β τ ((y, i), (none : Option (Fin d))) *
            ind ((y, i), none) g) := fun i y ↦ by
      have h3 : ((y, i) : Vertex d M T) + step none = (y, i + 1) := by
        refine Prod.ext ?_ rfl
        simp [step]
      have h4 : (g (y, i) = (if i + 1 = 0 then patch B u (fun y ↦ g (y, i + 1)) else
          fun y ↦ g (y, i + 1)) y) ↔ IsSlit γ B u g ((y, i), none) := by
        simp only [IsSlit, true_and, twist, mul_one, h3]
        by_cases h5 : i + 1 = 0
        · by_cases h6 : y ∈ B
          · simp [h5, h6, patch]
          · simp [h5, h6, patch]
        · simp [h5]
      simp only [hind, odds, ite_true, h4]
      split_ifs
      · field_simp
        ring
      · simp
    have h4 : ∀ (i : ZMod T) (y : Fin d → ZMod M) (j : Fin d),
        bondInd (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst (spaceTwist γ) (y, j)
          (fun y ↦ g (y, i)) = ind ((y, i), some j) g := fun i y j ↦ by
      have h3 : ((y, i) : Vertex d M T) + step (some j) = (y + Pi.single j 1, i) := by
        refine Prod.ext rfl ?_
        simp [step]
      simp only [hind, bondInd, spaceDst, twist, IsSlit, reduceCtorEq, false_and, ite_false, h3]
      congr 1
    simp only [stepMatrix, of_apply, h2, prod_mul_distrib, prod_const, card_univ, ZMod.card]
    rw [mul_left_comm]
    congr 1
    rw [← prod_mul_distrib, Fintype.prod_prod_type, Fintype.prod_prod_type,
      Finset.prod_comm]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.prod_prod_type, ← prod_mul_distrib]
    refine prod_congr rfl fun y _ ↦ ?_
    rw [Fintype.prod_option, mul_comm]
    congr 1
    refine prod_congr rfl fun j _ ↦ ?_
    rw [h4]
    rfl
  have h5 : ∀ g : Vertex d M T → K, ∏ e : Bond d M T,
      (1 + odds (Fintype.card K) α β τ e * ind e g) =
        ∑ O : Finset (Bond d M T), (∏ e ∈ O, odds (Fintype.card K) α β τ e) *
          if ∀ e ∈ O, IsSlit γ B u g e then 1 else 0 := fun g ↦ by
    rw [prod_one_add, powerset_univ]
    refine sum_congr rfl fun O _ ↦ ?_
    rw [prod_mul_distrib]
    congr 1
    simp only [hind, prod_ite_zero, prod_const_one]
  rw [slitSum, trace_unitOperator_mul_pow]
  calc _ = ∑ g : Vertex d M T → K, (if ∀ v ∈ B, g (v, 0) = w v then 1 else 0) *
        (((β / τ / Fintype.card K) ^ Fintype.card (Fin d → ZMod M)) ^ T *
          ∏ e : Bond d M T, (1 + odds (Fintype.card K) α β τ e * ind e g)) := by
        refine Fintype.sum_equiv ((Equiv.piComm _).trans (Equiv.curry _ _ _).symm) _ _ fun s ↦ ?_
        rw [← h1]
        rfl
    _ = _ := by
        simp only [h5, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun O _ ↦ ?_
        rw [slitSpins, card_filter, Nat.cast_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun g _ ↦ ?_
        by_cases h6 : ∀ v ∈ B, g (v, 0) = w v
        · by_cases h7 : ∀ e ∈ O, IsSlit γ B u g e
          · rw [ite_eq_left h6, ite_eq_left h7, ite_eq_left ⟨h6, h7⟩, Nat.cast_one]
            ring
          · have h8 : ¬((∀ v ∈ B, g (v, 0) = w v) ∧ ∀ e ∈ O, IsSlit γ B u g e) := fun h ↦ h7 h.2
            rw [ite_eq_right h7, ite_eq_right h8, Nat.cast_zero]
            ring
        · have h8 : ¬((∀ v ∈ B, g (v, 0) = w v) ∧ ∀ e ∈ O, IsSlit γ B u g e) := fun h ↦ h6 h.1
          rw [ite_eq_right h6, ite_eq_right h8, Nat.cast_zero]
          ring

/-! ### The effect of a twist -/

/-- The number of the spins is at most that without the operator. -/
theorem card_slitSpins_le (γ : Fin d → K) (B : Finset (Fin d → ZMod M))
    (u w : (Fin d → ZMod M) → K) (O : Finset (Bond d M T)) : (slitSpins γ B u w O).card ≤
      Nat.card (comp (fun e ↦ constOn K (ends e)) (constOn K ∅) O) := by
  classical
  rcases (slitSpins γ B u w O).eq_empty_or_nonempty with h | ⟨g₀, h₀⟩
  · rw [h]
    exact Nat.zero_le _
  obtain ⟨-, h1, h2⟩ := mem_filter.1 h₀
  have hmem : ∀ g ∈ slitSpins γ B u w O,
      g / g₀ ∈ comp (fun e ↦ constOn K (ends e)) (constOn K ∅) O := fun g hg ↦ by
    obtain ⟨-, h3, h4⟩ := mem_filter.1 hg
    rw [← isTwisted_one]
    intro e he
    have h5 : twist (1 : Fin d → K) e = 1 := by
      obtain ⟨x, - | i⟩ := e
      · rfl
      · simp [twist, spaceTwist]
    have h6 := h2 e he
    have h7 := h4 e he
    rw [h5, mul_one, Pi.div_apply, Pi.div_apply]
    unfold IsSlit at h6 h7
    split_ifs at h6 h7 with h8
    · obtain ⟨h9, h10, h11⟩ := h8
      have h12 : e.1 + step e.2 = (e.1.1, 0) := by
        rw [h9]
        refine Prod.ext ?_ h10
        simp [step]
      rw [h6, h7, h12, h1 _ h11, h3 _ h11, div_self', div_self']
    · rw [← h6, ← h7, mul_div_mul_right_eq_div]
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_le_card_of_injective
    (fun g : slitSpins γ B u w O ↦ (⟨g.val / g₀, hmem g.val g.property⟩ :
      comp (fun e ↦ constOn K (ends e)) (constOn K ∅) O))
    fun g g' h ↦ Subtype.ext (div_left_injective (congrArg Subtype.val h))

/-- **The number of the spins does not depend on the twist** if no vertex is joined to a large
distance and `B` is far away from the seam. -/
theorem card_slitSpins_eq (γ : Fin d → K) {B : Finset (Fin d → ZMod M)}
    (u w : (Fin d → ZMod M) → K) {O : Finset (Bond d M T)} {n : ℕ} {τ : ℝ} (hM : 2 * n < M)
    (hB : ∀ v ∈ B, ∀ i, n ≤ (v i).val ∧ (v i).val + n ≤ M)
    (hx : ∀ x, ¬Reach ends O (far (dist τ) x n) x) :
    (slitSpins γ B u w O).card = (slitSpins 1 B u w O).card := by
  classical
  obtain ⟨g₀, h₀, h₁⟩ := exists_isTwisted γ hM hx
  have h2 : ∀ v ∈ B, ∀ t, g₀ (v, t) = 1 := fun v hv t ↦ h₁ (v, t) (hB v hv)
  have h3 : ∀ e : Bond d M T, twist (1 : Fin d → K) e = 1 := fun e ↦ by
    obtain ⟨x, - | i⟩ := e
    · rfl
    · simp [twist, spaceTwist]
  refine (card_bij (fun g _ ↦ g₀ * g) (fun g hg ↦ ?_) (fun g _ g' _ h ↦ mul_left_cancel h)
    fun g hg ↦ ⟨g₀⁻¹ * g, ?_, mul_inv_cancel_left g₀ g⟩).symm
  · obtain ⟨-, h4, h5⟩ := mem_filter.1 hg
    refine mem_filter.2 ⟨mem_univ _, fun v hv ↦ ?_, fun e he ↦ ?_⟩
    · rw [Pi.mul_apply, h2 v hv, one_mul, h4 v hv]
    · have h6 := h5 e he
      unfold IsSlit at h6 ⊢
      split_ifs at h6 ⊢ with h7
      · rw [Pi.mul_apply, h2 _ h7.2.2, one_mul, h6]
      · rw [h3, mul_one] at h6
        rw [Pi.mul_apply, Pi.mul_apply, ← h6, ← h₀ e he, mul_right_comm]
  · obtain ⟨-, h4, h5⟩ := mem_filter.1 hg
    refine mem_filter.2 ⟨mem_univ _, fun v hv ↦ ?_, fun e he ↦ ?_⟩
    · rw [Pi.mul_apply, Pi.inv_apply, h2 v hv, inv_one, one_mul, h4 v hv]
    · have h6 := h5 e he
      unfold IsSlit at h6 ⊢
      split_ifs at h6 ⊢ with h7
      · rw [Pi.mul_apply, Pi.inv_apply, h2 _ h7.2.2, inv_one, one_mul, h6]
      · rw [h3, mul_one, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, Pi.inv_apply, ← h6, ← h₀ e he,
          mul_inv, mul_mul_mul_comm, inv_mul_cancel, mul_one]

open scoped Classical in
/-- **The sums with and without a twist.** -/
theorem abs_slitSum_sub_le (γ : Fin d → K) {B : Finset (Fin d → ZMod M)}
    (u w : (Fin d → ZMod M) → K) {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) {n : ℕ}
    (hM : 2 * n < M) (hB : ∀ v ∈ B, ∀ i, n ≤ (v i).val ∧ (v i).val + n ≤ M) :
    |slitSum T γ B u w α β τ - slitSum T 1 B u w α β τ| ≤
      pathSum (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst (spaceTwist (1 : Fin d → K)) T
        (fun _ ↦ 1) (α / τ) (β / τ) *
      mean (clusterWeight K ends (odds (d := d) (M := M) (T := T) (Fintype.card K) α β τ) ∅)
        fun O ↦ if ∃ x, Reach ends O (far (dist τ) x n) x then 1 else 0 := by
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have hZ := sum_clusterWeight_pos (K := K) (d := d) (M := M) hα hβ hτ T
  rw [slitSum_eq γ B u w hβ hτ, slitSum_eq 1 B u w hβ hτ, pathSum_twist 1 hβ hτ, ← mul_sub,
    ← sum_sub_distrib, mean]
  simp only [isCompatible_one, ite_true, one_mul]
  rw [mul_assoc, mul_div_cancel₀ _ hZ.ne', abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun O _ ↦ ?_))
    (by positivity)
  have ha : 0 ≤ ∏ e ∈ O, odds (Fintype.card K) α β τ e :=
    prod_nonneg fun e _ ↦ (odds_pos hq hα hβ hτ e).le
  rw [← mul_sub, abs_mul, abs_of_nonneg ha]
  split_ifs with h
  · rw [one_mul, clusterWeight, weight]
    refine mul_le_mul_of_nonneg_left ?_ ha
    have h1 : ((slitSpins γ B u w O).card : ℝ) ≤ _ := Nat.cast_le.2 (card_slitSpins_le γ B u w O)
    have h2 : ((slitSpins 1 B u w O).card : ℝ) ≤ _ := Nat.cast_le.2 (card_slitSpins_le 1 B u w O)
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (slitSpins γ B u w O).card,
      Nat.cast_nonneg (α := ℝ) (slitSpins 1 B u w O).card]
  · push Not at h
    rw [card_slitSpins_eq γ u w hM hB h, sub_self, abs_zero, mul_zero, zero_mul]

/-! ### The limit of small time steps -/

variable {α β c : ℝ}

/-- **Local operators see the twist only through long clusters.** -/
theorem HasDecay.abs_trace_unitOperator_sub_le (H : HasDecay K d α β c) (hα : 0 < α) (hβ : 0 < β)
    (γ : Fin d → K) {B : Finset (Fin d → ZMod M)} (u w : (Fin d → ZMod M) → K) {n k : ℕ}
    (hM : 4 * n + 3 ≤ M) (hk : 4 * n + 3 ≤ k)
    (hB : ∀ v ∈ B, ∀ i, n + 1 ≤ (v i).val ∧ (v i).val + (n + 1) ≤ M) :
    |(unitOperator B u w * NormedSpace.exp ((k : ℝ) • pottsMatrix γ α β)).trace -
      (unitOperator B u w * NormedSpace.exp ((k : ℝ) • pottsMatrix 1 α β)).trace| ≤
        (NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace *
          (M ^ d * k * (Real.exp β * Real.exp (-(c * n)))) := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have hlim : ∀ γ : Fin d → K, Tendsto (fun m : ℕ ↦
      slitSum (k * (m + 1)) γ B u w α β ((m : ℝ) + 1)) atTop
        (𝓝 (unitOperator B u w * NormedSpace.exp ((k : ℝ) • pottsMatrix γ α β)).trace) :=
    fun γ ↦ by
      have h1 := tendsto_pow_exp (F := fun t ↦ stepMatrix (fun e : (Fin d → ZMod M) × Fin d ↦ e.1)
        spaceDst (spaceTwist γ) (t * α) (t * β)) (by simp only [zero_mul, stepMatrix_zero])
          (hasDerivAt_stepMatrix _ _ _ α β) k
      have h2 : Continuous fun A : Matrix ((Fin d → ZMod M) → K) ((Fin d → ZMod M) → K) ℝ ↦
          (unitOperator B u w * A).trace :=
        (continuous_const.matrix_mul continuous_id).matrix_trace
      refine ((h2.tendsto _).comp h1).congr fun m ↦ ?_
      simp only [Function.comp_apply, slitSum, div_eq_inv_mul]
  refine le_of_tendsto_of_frequently
    (((hlim γ).sub (hlim 1)).abs.sub ((tendsto_trace_one 1 α β k).mul_const
      (M ^ d * k * (Real.exp β * Real.exp (-(c * n)))))) (b := 0) (Frequently.mono H fun m hm ↦ ?_)
        |> sub_nonpos.1
  have hτ : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 := exists_reach_le (K := K) (d := d) (M := M) (k := k) (r := m + 1) hα hβ
    (Nat.succ_pos m) (n := n) (θ := Real.exp (-(c * n))) (by
      have := fun x ↦ hm n M (k * (m + 1)) (isLarge_time hM hk) x
      push_cast at this ⊢
      exact this)
  push_cast at h1
  have h2 := abs_slitSum_sub_le (T := k * (m + 1)) γ u w hα hβ hτ (n := n + 1) (by omega) hB
  have h3 : 0 ≤ pathSum (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst
      (spaceTwist (1 : Fin d → K)) (k * (m + 1)) (fun _ ↦ 1) (α / ((m : ℝ) + 1))
        (β / ((m : ℝ) + 1)) := by
    rw [pathSum_twist 1 hβ hτ]
    simp only [isCompatible_one, ite_true, one_mul]
    exact mul_nonneg (by positivity) (sum_clusterWeight_pos hα hβ hτ _).le
  exact sub_nonpos.2 (h2.trans (mul_le_mul_of_nonneg_left h1 h3))

end LGT.SpaceTime

end
