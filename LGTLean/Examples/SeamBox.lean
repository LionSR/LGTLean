/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AnisotropicIsing
import LGTLean.Net.SeamCluster

/-!
# A seam of reversed signs on a torus

The Ising model on the torus `Π_i ℤ/L_i` with couplings `t_i` that depend on the direction
(`LGTLean/Examples/AnisotropicIsing.lean`). For two directions `μ ≠ ν` and a vertex `x` let the seam
be the links in the direction `ν` that end on the vertices `v` with `v_ν = x_ν`,
`0 ≤ v_μ - x_μ < r`, and any other coordinates (`LGT.Ising.seamSign`). Its boundary consists of the
vertices at the two ends in the direction `μ`, at a distance `r`.

If the correlations decay exponentially, the logarithm of the ratio of the partition functions with
and without reversed signs on the seam is bounded below by a constant times the number of vertices
in the other directions, independently of `r` (`LGT.Ising.exp_mul_le_seam`).

*Proof.* `LGT.Ising.prod_mul_sum_weight_le_signed` for the following sets. For a link of the seam
at a distance `m - 1` from the ends let `B` be the vertices with coordinates in the directions `μ`
and `ν` at a distance of at most `m` from the link, and any other coordinates. In `B` the signs
are the differences of the function that is `-1` on one side of the seam. All links that leave
`B` are in the directions `μ` and `ν`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

/-! ### Distances on a cycle -/

section Cycle

variable {L : ℕ} [NeZero L]

theorem torusDist_add_natCast (u : ZMod L) {n : ℕ} (hn : 2 * n ≤ L) : torusDist u (u + n) = n := by
  rw [torusDist, add_sub_cancel_left, ZMod.valMinAbs_natCast_of_le_half (by omega)]
  simp

theorem eq_add_natCast (u z : ZMod L) :
    z = u + (torusDist u z : ZMod L) ∨ z = u - (torusDist u z : ZMod L) := by
  have h1 : (((z - u).valMinAbs : ℤ) : ZMod L) = z - u := ZMod.coe_valMinAbs _
  rcases Int.natAbs_eq (z - u).valMinAbs with h | h
  · left
    rw [h] at h1
    push_cast at h1
    rw [torusDist, Nat.cast_natAbs]
    rw [h1]
    ring
  · right
    rw [h] at h1
    push_cast at h1
    rw [torusDist, Nat.cast_natAbs]
    have h2 := congrArg Neg.neg h1
    rw [neg_neg] at h2
    rw [h2]
    ring

/-- The sum of the powers of the distances. -/
theorem sum_pow_torusDist_le (u : ZMod L) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    ∑ z, κ ^ torusDist u z ≤ 2 / (1 - κ) := by
  have h1 : ∀ z, κ ^ torusDist u z ≤ ∑ n ∈ range (L + 1),
      ((if z = u + (n : ZMod L) then κ ^ n else 0) + if z = u - (n : ZMod L) then κ ^ n else 0) :=
    fun z ↦ by
      have hpos : ∀ n ∈ range (L + 1), 0 ≤ (if z = u + (n : ZMod L) then κ ^ n else 0) +
          if z = u - (n : ZMod L) then κ ^ n else 0 := fun n _ ↦ by
        have := pow_nonneg hκ n
        split_ifs <;> linarith
      have hd : torusDist u z ∈ range (L + 1) := by
        have h2 := ZMod.natAbs_valMinAbs_le (z - u)
        rw [mem_range, torusDist]
        omega
      refine le_trans ?_ (single_le_sum hpos hd)
      have h3 := pow_nonneg hκ (torusDist u z)
      rcases eq_add_natCast u z with h | h
      · rw [ite_eq_left h]
        split_ifs <;> linarith
      · rw [ite_eq_left h]
        split_ifs <;> linarith
  refine (sum_le_sum fun z _ ↦ h1 z).trans ?_
  rw [sum_comm]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  have h2 : ∑ n ∈ range (L + 1), κ ^ n ≤ (1 - κ)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hκ hκ1]
    exact (summable_geometric_of_lt_one hκ hκ1).sum_le_tsum _ fun n _ ↦ pow_nonneg hκ n
  rw [div_eq_mul_inv]
  linarith

end Cycle

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ι → ℕ} [∀ i, NeZero (L i)]

/-- The sum of a product of functions of the coordinates. -/
theorem sum_prod_box (g : ∀ i, ZMod (L i) → ℝ) : ∑ v : Box L, ∏ i, g i (v i) = ∏ i, ∑ z, g i z := by
  rw [prod_univ_sum, Fintype.piFinset_univ]

/-! ### The seam -/

variable (μ ν : ι) (x : Box L) (r : ℕ)

/-- The signs of the seam. -/
def seamSign (e : Box L × ι) : ℤˣ :=
  if e.2 = ν ∧ e.1 ν + 1 = x ν ∧ (e.1 μ - x μ).val < r then -1 else 1

/-- The distance of a link of the seam from the ends, plus one. -/
def seamDepth (v : Box L) : ℕ := min (v μ - x μ).val (r - 1 - (v μ - x μ).val) + 1

/-- The neighbourhood of a link of the seam. -/
def seamBox (v : Box L) : Finset (Box L) := univ.filter fun w ↦
  (v μ - x μ).val < (w μ - x μ).val + seamDepth μ x r v ∧
    (w μ - x μ).val < (v μ - x μ).val + seamDepth μ x r v ∧
      (w ν - x ν + (seamDepth μ x r v : ℕ)).val < 2 * seamDepth μ x r v

/-- The function whose differences are the signs in the neighbourhood. -/
def seamSide (v w : Box L) : ℤˣ :=
  if (w ν - x ν + (seamDepth μ x r v : ℕ)).val < seamDepth μ x r v then 1 else -1

variable {μ ν x r}

theorem seamSign_eq_neg_one {e : Box L × ι} : seamSign μ ν x r e = -1 ↔
    e.2 = ν ∧ e.1 ν + 1 = x ν ∧ (e.1 μ - x μ).val < r := by
  unfold seamSign
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

section Geometry

variable (hμν : μ ≠ ν) (hrμ : r < L μ) (hrν : r + 1 < L ν) {v : Box L}

include hrν in
theorem two_mul_seamDepth_lt (hv : (v μ - x μ).val < r) : 2 * seamDepth μ x r v ≤ r + 1 := by
  unfold seamDepth
  omega

theorem val_add_one {K : ℕ} [NeZero K] {z : ZMod K} (h : z.val + 1 < K) :
    (z + 1).val = z.val + 1 := by
  have h1 : z + 1 = ((z.val + 1 : ℕ) : ZMod K) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h1, ZMod.val_natCast_of_lt h]

include hμν hrν in
theorem seamBox_ends (hv : v ν + 1 = x ν) (hvr : (v μ - x μ).val < r) :
    v ∈ seamBox μ ν x r v ∧ v + Pi.single ν 1 ∈ seamBox μ ν x r v := by
  have hd := two_mul_seamDepth_lt hrν hvr
  have h1 : 1 ≤ seamDepth μ x r v := by unfold seamDepth; omega
  have h2 : v ν - x ν + (seamDepth μ x r v : ℕ) = ((seamDepth μ x r v - 1 : ℕ) : ZMod (L ν)) := by
    rw [← hv, Nat.cast_sub h1]
    push_cast
    ring
  have h3 : v ν + 1 - x ν + (seamDepth μ x r v : ℕ) = ((seamDepth μ x r v : ℕ) : ZMod (L ν)) := by
    rw [hv]
    ring
  constructor
  · refine mem_filter.2 ⟨mem_univ _, by omega, by omega, ?_⟩
    rw [h2, ZMod.val_natCast_of_lt (by omega)]
    omega
  · refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hμν, add_zero, h3,
      ZMod.val_natCast_of_lt (by omega)]
    omega

include hμν hrν in
/-- In the neighbourhood the signs are trivial. -/
theorem seamSign_eq_mul (hvr : (v μ - x μ).val < r) {e : Box L × ι}
    (h : bsrc L e ∈ seamBox μ ν x r v) (h' : bdst L e ∈ seamBox μ ν x r v) :
    seamSign μ ν x r e = seamSide μ ν x r v (bsrc L e) * seamSide μ ν x r v (bdst L e) := by
  obtain ⟨w, i⟩ := e
  have hd := two_mul_seamDepth_lt hrν hvr
  obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 h
  obtain ⟨-, h1', h2', h3'⟩ := mem_filter.1 h'
  change _ = seamSide μ ν x r v w * seamSide μ ν x r v (w + Pi.single i 1)
  change _ < (w μ - x μ).val + _ at h1
  change (w μ - x μ).val < _ at h2
  change (w ν - x ν + _).val < _ at h3
  have h4 : (w μ - x μ).val < r := by unfold seamDepth at h2; omega
  by_cases hi : i = ν
  · subst hi
    have h5 : (w + Pi.single i 1 : Box L) i - x i + (seamDepth μ x r v : ℕ) =
        (w i - x i + (seamDepth μ x r v : ℕ)) + 1 := by
      rw [Pi.add_apply, Pi.single_eq_same]
      ring
    have h6 := val_add_one (z := w i - x i + ((seamDepth μ x r v : ℕ) : ZMod (L i))) (by omega)
    have h7 : w i + 1 = x i ↔
        (w i - x i + ((seamDepth μ x r v : ℕ) : ZMod (L i))).val + 1 = seamDepth μ x r v := by
      rw [← h6]
      constructor
      · intro h8
        have h9 : w i - x i + ((seamDepth μ x r v : ℕ) : ZMod (L i)) + 1 =
            ((seamDepth μ x r v : ℕ) : ZMod (L i)) := by
          rw [← h8]
          ring
        rw [h9, ZMod.val_natCast_of_lt (by omega)]
      · intro h8
        have h9 := congrArg (Nat.cast : ℕ → ZMod (L i)) h8
        rw [ZMod.natCast_zmod_val] at h9
        linear_combination h9
    unfold seamSide seamSign
    rw [h5, h6]
    simp only [true_and, h4, and_true, h7]
    set b := (w i - x i + ((seamDepth μ x r v : ℕ) : ZMod (L i))).val
    set m := seamDepth μ x r v
    by_cases h8 : b + 1 = m
    · rw [ite_eq_left h8, ite_eq_left (by omega), ite_eq_right (by omega)]
      rfl
    · rw [ite_eq_right h8]
      by_cases h9 : b < m
      · rw [ite_eq_left h9, ite_eq_left (by omega)]
        rfl
      · rw [ite_eq_right h9, ite_eq_right (by omega)]
        rfl
  · have h5 : seamSide μ ν x r v (w + Pi.single i 1) = seamSide μ ν x r v w := by
      unfold seamSide
      rw [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hi), add_zero]
    have h6 : seamSign μ ν x r (w, i) = 1 := ite_eq_right fun h ↦ hi h.1
    rw [h5, h6, Int.units_mul_self]

theorem torusDist_ge_of_add {K : ℕ} [NeZero K] {u z : ZMod K} {n : ℕ} (hn : 2 * n ≤ K)
    (h : z = u + (n : ZMod K) ∨ u = z + (n : ZMod K)) : torusDist u z = n := by
  rcases h with rfl | rfl
  · exact torusDist_add_natCast u hn
  · rw [torusDist_comm, torusDist_add_natCast z hn]

/-- One step out of the neighbourhood: the vertex is at its boundary. -/
theorem seamBox_boundary (hrμ : r < L μ) (hrν : r + 1 < L ν) (hv : v ν + 1 = x ν)
    (hvr : (v μ - x μ).val < r) {q q' : Box L} (hq : q ∈ seamBox μ ν x r v)
    (hq' : q' ∉ seamBox μ ν x r v) {i : ι}
    (h : q' = q + Pi.single i 1 ∨ q = q' + Pi.single i 1) :
    (i = μ ∨ i = ν) ∧ ∀ u : Box L, u = v ∨ u = v + Pi.single ν 1 → u μ = v μ →
      (seamDepth μ x r v - 1 ≤ torusDist (u μ) (q μ) ∨
        seamDepth μ x r v - 1 ≤ torusDist (u ν) (q ν)) := by
  have hd := two_mul_seamDepth_lt hrν hvr
  have hm1 : 1 ≤ seamDepth μ x r v := by unfold seamDepth; omega
  have hmj : seamDepth μ x r v ≤ (v μ - x μ).val + 1 ∧
      (v μ - x μ).val + seamDepth μ x r v ≤ r := by unfold seamDepth; omega
  obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hq
  have hq'' : ¬ ((v μ - x μ).val < (q' μ - x μ).val + seamDepth μ x r v ∧
      (q' μ - x μ).val < (v μ - x μ).val + seamDepth μ x r v ∧
        (q' ν - x ν + (seamDepth μ x r v : ℕ)).val < 2 * seamDepth μ x r v) := fun h0 ↦
    hq' (mem_filter.2 ⟨mem_univ _, h0⟩)
  generalize seamDepth μ x r v = m at *
  have hvμ : ∀ w : Box L, w μ = x μ + ((w μ - x μ).val : ZMod (L μ)) := fun w ↦ by
    rw [ZMod.natCast_zmod_val]
    ring
  have hvν : ∀ w : Box L, w ν = x ν - (m : ZMod (L ν)) +
      ((w ν - x ν + (m : ZMod (L ν))).val : ZMod (L ν)) := fun w ↦ by
    rw [ZMod.natCast_zmod_val]
    ring
  by_cases hiμ : i = μ
  · subst hiμ
    refine ⟨.inl rfl, fun u _ huμ ↦ .inl ?_⟩
    have hνeq : i ≠ ν → q' ν = q ν := fun hne ↦ by
      rcases h with h | h <;> rw [h, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hne), add_zero]
    have key : (q i - x i).val = (v i - x i).val + (m - 1) ∨
        (v i - x i).val = (q i - x i).val + (m - 1) := by
      by_cases hne : i = ν
      · subst hne
        -- both directions are equal: excluded by the coordinates of `v`
        have h4 : (v i - x i).val = L i - 1 := by
          have h5 : v i - x i = ((L i - 1 : ℕ) : ZMod (L i)) := by
            rw [← hv, Nat.cast_sub (NeZero.one_le), ZMod.natCast_self]
            push_cast
            ring
          rw [h5, ZMod.val_natCast_of_lt (by omega)]
        omega
      · rw [hνeq hne] at hq''
        rcases h with h | h
        · have h4 : q' i - x i = (q i - x i) + 1 := by
            rw [h, Pi.add_apply, Pi.single_eq_same]
            ring
          rw [h4, val_add_one (by omega)] at hq''
          omega
        · have h4 : q i - x i = (q' i - x i) + 1 := by
            rw [h, Pi.add_apply, Pi.single_eq_same]
            ring
          by_cases h5 : (q' i - x i).val + 1 < L i
          · rw [h4, val_add_one h5] at h1 h2 ⊢
            omega
          · have h6 : (q i - x i).val = 0 := by
              have h7 : (q' i - x i).val = L i - 1 := by
                have := ZMod.val_lt (q' i - x i)
                omega
              have h8 : q' i - x i = -1 := by
                have h9 := ZMod.natCast_zmod_val (q' i - x i)
                rw [h7, Nat.cast_sub (NeZero.one_le), ZMod.natCast_self] at h9
                rw [← h9]
                push_cast
                ring
              rw [h4, h8, neg_add_cancel, ZMod.val_zero]
            omega
    refine (torusDist_ge_of_add (n := m - 1) (by omega) ?_).ge
    rw [huμ]
    rcases key with h4 | h4
    · left
      rw [hvμ q, h4, Nat.cast_add, ← add_assoc, ← hvμ v]
    · right
      rw [hvμ v, h4, Nat.cast_add, ← add_assoc, ← hvμ q]
  · have hμeq : q' μ = q μ := by
      rcases h with h | h <;> rw [h, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hiμ), add_zero]
    rw [hμeq] at hq''
    by_cases hiν : i = ν
    · subst hiν
      refine ⟨.inr rfl, fun u hu _ ↦ .inr ?_⟩
      have key : (q i - x i + (m : ZMod (L i))).val = 2 * m - 1 ∨
          (q i - x i + (m : ZMod (L i))).val = 0 := by
        rcases h with h | h
        · have h4 : q' i - x i + (m : ZMod (L i)) = (q i - x i + (m : ZMod (L i))) + 1 := by
            rw [h, Pi.add_apply, Pi.single_eq_same]
            ring
          rw [h4, val_add_one (by omega)] at hq''
          omega
        · have h4 : q i - x i + (m : ZMod (L i)) = (q' i - x i + (m : ZMod (L i))) + 1 := by
            rw [h, Pi.add_apply, Pi.single_eq_same]
            ring
          by_cases h5 : (q' i - x i + (m : ZMod (L i))).val + 1 < L i
          · rw [h4, val_add_one h5] at h3 ⊢
            omega
          · right
            have h7 : (q' i - x i + (m : ZMod (L i))).val = L i - 1 := by
              have := ZMod.val_lt (q' i - x i + (m : ZMod (L i)))
              omega
            have h8 : q' i - x i + (m : ZMod (L i)) = -1 := by
              have h9 := ZMod.natCast_zmod_val (q' i - x i + (m : ZMod (L i)))
              rw [h7, Nat.cast_sub (NeZero.one_le), ZMod.natCast_self] at h9
              rw [← h9]
              push_cast
              ring
            rw [h4, h8, neg_add_cancel, ZMod.val_zero]
      have hq0 := hvν q
      have hm2 : ((2 * m - 1 : ℕ) : ZMod (L i)) = 2 * m - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have hm3 : ((m - 1 : ℕ) : ZMod (L i)) = m - 1 := by
        rw [Nat.cast_sub hm1]
        push_cast
        ring
      rcases hu with rfl | rfl
      · rcases key with h4 | h4
        · refine (Nat.sub_le m 1).trans (torusDist_ge_of_add (n := m) (by omega) (.inl ?_)).ge
          rw [hq0, h4, hm2, ← hv]
          ring
        · refine (torusDist_ge_of_add (n := m - 1) (by omega) (.inr ?_)).ge
          rw [hq0, h4, hm3, ← hv]
          push_cast
          ring
      · have h5 : (v + Pi.single i 1 : Box L) i = x i := by
          rw [Pi.add_apply, Pi.single_eq_same, hv]
        rw [h5]
        rcases key with h4 | h4
        · refine (torusDist_ge_of_add (n := m - 1) (by omega) (.inl ?_)).ge
          rw [hq0, h4, hm2, hm3]
          ring
        · refine (Nat.sub_le m 1).trans (torusDist_ge_of_add (n := m) (by omega) (.inr ?_)).ge
          rw [hq0, h4]
          push_cast
          ring
    · have hνeq : q' ν = q ν := by
        rcases h with h | h <;> rw [h, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hiν), add_zero]
      rw [hνeq] at hq''
      exact (hq'' ⟨h1, h2, h3⟩).elim

end Geometry

/-! ### The bound -/

theorem exp_neg_two_mul_le {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  have h1 := Real.add_one_le_exp (2 * x)
  refine le_trans ?_ h1
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

/-- The sum of the powers of the distances from the ends of an interval. -/
theorem sum_interval_le {K : ℕ} [NeZero K] (y : ZMod K) (r : ℕ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hκ1 : κ < 1) : ∑ z : ZMod K, (if (z - y).val < r then
      κ ^ min (z - y).val (r - 1 - (z - y).val) else 0) ≤ 2 / (1 - κ) := by
  have hgeo : ∑ n ∈ range r, κ ^ n ≤ (1 - κ)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hκ hκ1]
    exact (summable_geometric_of_lt_one hκ hκ1).sum_le_tsum _ fun n _ ↦ pow_nonneg hκ n
  have h1 : ∀ z : ZMod K, (if (z - y).val < r then
      κ ^ min (z - y).val (r - 1 - (z - y).val) else 0) ≤
        ∑ j ∈ range r, if z = y + (j : ZMod K) then κ ^ j + κ ^ (r - 1 - j) else 0 := fun z ↦ by
    have hpos : ∀ j ∈ range r, 0 ≤ if z = y + (j : ZMod K) then κ ^ j + κ ^ (r - 1 - j) else 0 :=
      fun j _ ↦ by split_ifs <;> positivity
    split_ifs with h
    · refine le_trans ?_ (single_le_sum hpos (mem_range.2 h))
      rw [ite_eq_left (by rw [ZMod.natCast_zmod_val]; ring)]
      have h2 := pow_nonneg hκ (z - y).val
      have h3 := pow_nonneg hκ (r - 1 - (z - y).val)
      rcases min_choice (z - y).val (r - 1 - (z - y).val) with h4 | h4 <;> rw [h4] <;> linarith
    · exact sum_nonneg hpos
  refine (sum_le_sum fun z _ ↦ h1 z).trans ?_
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true, sum_add_distrib]
  rw [sum_range_reflect (fun j ↦ κ ^ j) r, div_eq_mul_inv]
  linarith

theorem sum_leaving_le (S : Finset (Box L)) {g : Box L → ℝ} (hg : ∀ v, 0 ≤ g v) :
    ∑ e ∈ leaving (bsrc L) (bdst L) S, g (inEnd (bsrc L) (bdst L) S e) ≤
      2 * Fintype.card ι * ∑ v, g v := by
  rw [sum_leaving_box S fun v _ ↦ g v]
  have h1 : ∀ v ∈ S, ∑ i : ι, ((if v + Pi.single i 1 ∈ S then 0 else g v) +
      if v - Pi.single i 1 ∈ S then 0 else g v) ≤ 2 * Fintype.card ι * g v := fun v _ ↦ by
    have h2 := hg v
    refine (sum_le_sum (g := fun _ ↦ 2 * g v) fun i _ ↦ by split_ifs <;> linarith).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    ring
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg hg) (by positivity)

/-- The coupling of the random clusters. -/
def openWeight (t : ℝ) : ℝ := 2 * t / (1 - t)

theorem openWeight_nonneg {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) : 0 ≤ openWeight t :=
  div_nonneg (by linarith) (by linarith)

/-- **A seam costs a bounded amount per vertex of the other directions**, independently of its
length `r`, if the correlations decay exponentially. -/
theorem exp_mul_le_seam (hμν : μ ≠ ν) (hrμ : r < L μ) (hrν : r + 1 < L ν) (x : Box L) {t : ι → ℝ}
    (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i < 1) {C κ' X : ℝ} {κ : ι → ℝ} (hC : 0 ≤ C)
    (hκ0 : ∀ i, 0 ≤ κ i) (hκ1 : ∀ i, κ i < 1) (hκμ : κ μ ≤ κ') (hκν : κ ν ≤ κ') (hκ' : κ' < 1)
    (hdec : ∀ y z : Box L, mean (bsrc L) (bdst L) (dirCoupling L t) (pairSpin y z) ≤
      C * ∏ i, (κ i ^ torusDist (y i) (z i)) ^ 2)
    (hX : openWeight (t ν) * ((openWeight (t μ) + openWeight (t ν)) *
      (4 * Fintype.card ι * (C * ∏ i, 2 / (1 - κ i)))) ≤ X) (hX1 : X ≤ 1 / 2) :
    Real.exp (-(4 / (1 - κ') * X * ∏ i ∈ (univ.erase ν).erase μ, (L i : ℝ))) *
        ∑ σ, Ising.weight (bsrc L) (bdst L) (dirCoupling L t) σ ≤
      ∑ σ, coupledWeight (fun e ↦ symmDiff {bsrc L e} {bdst L e})
        (fun e ↦ sgnR (seamSign μ ν x r e) * dirCoupling L t e) σ := by
  have hκ'0 : 0 ≤ κ' := (hκ0 μ).trans hκμ
  set Aμ := openWeight (t μ) with hAμ
  set Aν := openWeight (t ν) with hAν
  have hAμ0 : 0 ≤ Aμ := openWeight_nonneg (ht0 μ) (ht1 μ)
  have hAν0 : 0 ≤ Aν := openWeight_nonneg (ht0 ν) (ht1 ν)
  have hgeo0 : 0 ≤ ∏ i, 2 / (1 - κ i) := prod_nonneg fun i _ ↦
    div_nonneg zero_le_two (sub_nonneg.2 (hκ1 i).le)
  have hX0 : 0 ≤ X := le_trans (by positivity) hX
  set f : Box L × ι → ℝ := fun e ↦ X * κ' ^ (seamDepth μ x r e.1 - 1) with hf
  have hf0 : ∀ e, 0 ≤ f e := fun e ↦ mul_nonneg hX0 (pow_nonneg hκ'0 _)
  have hf1 : ∀ e, f e ≤ 1 / 2 := fun e ↦
    (mul_le_of_le_one_right hX0 (pow_le_one₀ hκ'0 hκ'.le)).trans hX1
  -- the correlations with the boundary of the neighbourhood
  have hG : ∀ u : Box L, ∑ q : Box L, ∏ i, κ i ^ torusDist (u i) (q i) ≤ ∏ i, 2 / (1 - κ i) :=
    fun u ↦ by
      rw [sum_prod_box fun i z ↦ κ i ^ torusDist (u i) z]
      exact prod_le_prod₀ (fun i _ ↦ sum_nonneg fun z _ ↦ pow_nonneg (hκ0 i) _)
        fun i _ ↦ sum_pow_torusDist_le (u i) (hκ0 i) (hκ1 i)
  have hmain := prod_mul_sum_weight_le_signed (src := bsrc L) (dst := bdst L)
    (t := dirCoupling L t) (a := fun e ↦ openWeight (t e.2)) (J := seamSign μ ν x r)
    (fun e ↦ ht0 e.2) (fun e ↦ ht1 e.2)
    (fun e ↦ div_mul_cancel₀ _ (sub_pos.2 (ht1 e.2)).ne')
    (B := fun e ↦ seamBox μ ν x r e.1) (η := fun e ↦ seamSide μ ν x r e.1)
    (fun e he ↦ by
      obtain ⟨h1, h2, h3⟩ := seamSign_eq_neg_one.1 he
      obtain ⟨v, i⟩ := e
      change i = ν at h1
      subst h1
      exact seamBox_ends hμν hrν h2 h3)
    (fun e he e' h h' ↦ seamSign_eq_mul hμν hrν (seamSign_eq_neg_one.1 he).2.2 h h')
    (x := f) (fun e _ ↦ (hf1 e).trans (by norm_num)) fun e he ↦ by
      obtain ⟨h1, h2, h3⟩ := seamSign_eq_neg_one.1 he
      obtain ⟨v, i⟩ := e
      change i = ν at h1
      subst h1
      change v i + 1 = x i at h2
      change (v μ - x μ).val < r at h3
      set m := seamDepth μ x r v with hm
      have hu : ∀ u : Box L, u = v ∨ u = v + Pi.single i 1 → u μ = v μ → ∀ e ∈
          leaving (bsrc L) (bdst L) (seamBox μ i x r v), openWeight (t e.2) *
            mean (bsrc L) (bdst L) (dirCoupling L t)
              (pairSpin u (inEnd (bsrc L) (bdst L) (seamBox μ i x r v) e)) ≤
            (Aμ + Aν) * (C * κ' ^ (m - 1)) *
              ∏ j, κ j ^ torusDist (u j) (inEnd (bsrc L) (bdst L) (seamBox μ i x r v) e j) :=
        fun u hu huμ e he ↦ by
          set q := inEnd (bsrc L) (bdst L) (seamBox μ i x r v) e with hq
          have hqB : q ∈ seamBox μ i x r v := mem_of_mem_leaving he
          have hstep : ∃ q' ∉ seamBox μ i x r v,
              q' = q + Pi.single e.2 1 ∨ q = q' + Pi.single e.2 1 := by
            have h4 := (mem_filter.1 he).2
            by_cases h5 : bsrc L e ∈ seamBox μ i x r v
            · refine ⟨bdst L e, fun h6 ↦ h4 (iff_of_true h5 h6), .inl ?_⟩
              rw [hq, inEnd, ite_eq_left h5]
              rfl
            · refine ⟨bsrc L e, h5, .inr ?_⟩
              rw [hq, inEnd, ite_eq_right h5]
              rfl
          obtain ⟨q', hq', hstep⟩ := hstep
          obtain ⟨hdir, hdist⟩ := seamBox_boundary hrμ hrν h2 h3 hqB hq' hstep
          have h6 : openWeight (t e.2) ≤ Aμ + Aν := by
            rcases hdir with h | h <;> rw [h]
            · exact le_add_of_nonneg_right hAν0
            · exact le_add_of_nonneg_left hAμ0
          have h7 : ∀ j, κ j ≤ κ' → m - 1 ≤ torusDist (u j) (q j) →
              ∏ j, κ j ^ torusDist (u j) (q j) ≤ κ' ^ (m - 1) := fun j hj hd ↦ by
            rw [← mul_prod_erase _ _ (mem_univ j)]
            refine (mul_le_of_le_one_right (pow_nonneg (hκ0 j) _) (prod_le_one₀
              (fun j _ ↦ pow_nonneg (hκ0 j) _) fun j _ ↦
                pow_le_one₀ (hκ0 j) (hκ1 j).le)).trans ?_
            exact (pow_le_pow_left₀ (hκ0 j) hj _).trans (pow_le_pow_of_le_one hκ'0 hκ'.le hd)
          have h8 : ∏ j, κ j ^ torusDist (u j) (q j) ≤ κ' ^ (m - 1) :=
            (hdist u hu huμ).elim (h7 μ hκμ) (h7 i hκν)
          have h9 : 0 ≤ ∏ j, κ j ^ torusDist (u j) (q j) :=
            prod_nonneg fun j _ ↦ pow_nonneg (hκ0 j) _
          have h10 := hdec u q
          rw [prod_pow, sq] at h10
          have h11 : mean (bsrc L) (bdst L) (dirCoupling L t) (pairSpin u q) ≤
              C * κ' ^ (m - 1) * ∏ j, κ j ^ torusDist (u j) (q j) := by
            refine h10.trans ?_
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8 h9) hC
          have h12 : 0 ≤ C * κ' ^ (m - 1) * ∏ j, κ j ^ torusDist (u j) (q j) :=
            mul_nonneg (mul_nonneg hC (pow_nonneg hκ'0 _)) h9
          calc _ ≤ openWeight (t e.2) * (C * κ' ^ (m - 1) *
                ∏ j, κ j ^ torusDist (u j) (q j)) :=
                mul_le_mul_of_nonneg_left h11 (openWeight_nonneg (ht0 _) (ht1 _))
            _ ≤ (Aμ + Aν) * (C * κ' ^ (m - 1) * ∏ j, κ j ^ torusDist (u j) (q j)) :=
                mul_le_mul_of_nonneg_right h6 h12
            _ = _ := by ring
      have hsum : ∀ u : Box L, u = v ∨ u = v + Pi.single i 1 → u μ = v μ →
          ∑ e ∈ leaving (bsrc L) (bdst L) (seamBox μ i x r v), openWeight (t e.2) *
            mean (bsrc L) (bdst L) (dirCoupling L t)
              (pairSpin u (inEnd (bsrc L) (bdst L) (seamBox μ i x r v) e)) ≤
            (Aμ + Aν) * (C * κ' ^ (m - 1)) * (2 * Fintype.card ι * ∏ i, 2 / (1 - κ i)) :=
        fun u hu1 hu2 ↦ by
          refine (sum_le_sum (hu u hu1 hu2)).trans ?_
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left ((sum_leaving_le _ (g := fun q ↦
            ∏ j, κ j ^ torusDist (u j) (q j)) fun q ↦
              prod_nonneg fun j _ ↦ pow_nonneg (hκ0 j) _).trans
                (mul_le_mul_of_nonneg_left (hG u) (by positivity))) ?_
          exact mul_nonneg (by positivity) (mul_nonneg hC (pow_nonneg hκ'0 _))
      change Aν * ∑ e ∈ leaving (bsrc L) (bdst L) (seamBox μ i x r v), openWeight (t e.2) *
        (mean (bsrc L) (bdst L) (dirCoupling L t)
          (pairSpin v (inEnd (bsrc L) (bdst L) (seamBox μ i x r v) e)) +
          mean (bsrc L) (bdst L) (dirCoupling L t) (pairSpin (v + Pi.single i 1)
            (inEnd (bsrc L) (bdst L) (seamBox μ i x r v) e))) ≤ X * κ' ^ (m - 1)
      simp only [mul_add, sum_add_distrib]
      have h4 := hsum v (.inl rfl) rfl
      have h5 := hsum (v + Pi.single i 1) (.inr rfl) (by
        rw [Pi.add_apply, Pi.single_eq_of_ne hμν, add_zero])
      have h6 := mul_le_mul_of_nonneg_left (add_le_add h4 h5) hAν0
      have h7 := mul_le_mul_of_nonneg_right hX (pow_nonneg hκ'0 (m - 1))
      rw [← mul_add]
      refine h6.trans (le_trans (le_of_eq ?_) h7)
      ring
  refine le_trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun σ _ ↦ weight_nonneg (fun e : Box L × ι ↦ ht0 e.2)
      (fun e : Box L × ι ↦ (ht1 e.2).le) σ)) hmain
  -- the product over the seam
  have h1 : Real.exp (-(2 * ∑ e with seamSign μ ν x r e = -1, f e)) ≤
      ∏ e with seamSign μ ν x r e = -1, (1 - f e) := by
    rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
    exact prod_le_prod₀ (fun e _ ↦ (Real.exp_pos _).le) fun e _ ↦
      exp_neg_two_mul_le (hf0 e) (hf1 e)
  refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) h1
  -- the sum over the seam
  set g : ∀ i, ZMod (L i) → ℝ := fun i z ↦ if i = μ then
      (if (z - x i).val < r then κ' ^ min (z - x i).val (r - 1 - (z - x i).val) else 0)
    else if i = ν then (if z + 1 = x i then 1 else 0) else 1 with hg
  have hg0 : ∀ i z, 0 ≤ g i z := fun i z ↦ by
    have := fun n ↦ pow_nonneg hκ'0 n
    simp only [hg]
    split_ifs <;> first | exact this _ | norm_num
  have h2 : ∑ e with seamSign μ ν x r e = -1, f e ≤ X * ∑ v : Box L, ∏ i, g i (v i) := by
    have h3 : (univ.filter fun e : Box L × ι ↦ seamSign μ ν x r e = -1) ⊆
        (univ.filter fun v : Box L ↦ v ν + 1 = x ν ∧ (v μ - x μ).val < r) ×ˢ {ν} := fun e he ↦ by
      obtain ⟨h4, h5, h6⟩ := seamSign_eq_neg_one.1 (mem_filter.1 he).2
      exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h5, h6⟩, mem_singleton.2 h4⟩
    refine (sum_le_sum_of_subset_of_nonneg h3 fun e _ _ ↦ hf0 e).trans ?_
    rw [sum_product]
    simp only [sum_singleton, hf]
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hX0
    refine (sum_le_sum fun v hv ↦ ?_).trans (sum_le_univ_sum_of_nonneg fun v ↦
      prod_nonneg fun i _ ↦ hg0 i (v i))
    obtain ⟨h4, h5⟩ := (mem_filter.1 hv).2
    rw [← mul_prod_erase _ _ (mem_univ μ), prod_eq_one, mul_one]
    · simp only [hg, ite_true, h5, seamDepth, Nat.add_sub_cancel]
      exact le_rfl
    · intro i hi
      have h6 := (mem_erase.1 hi).1
      simp only [hg, ite_eq_right h6]
      split_ifs with h7 h8
      · rfl
      · subst h7
        exact (h8 h4).elim
      · rfl
  have h3 : ∑ v : Box L, ∏ i, g i (v i) ≤
      2 / (1 - κ') * ∏ i ∈ (univ.erase ν).erase μ, (L i : ℝ) := by
    rw [sum_prod_box, ← mul_prod_erase _ _ (mem_univ ν),
      ← mul_prod_erase (univ.erase ν) _ (mem_erase.2 ⟨hμν, mem_univ μ⟩)]
    have e1 : ∑ z, g ν z = 1 := by
      simp only [hg, ite_eq_right hμν.symm, ite_true]
      have h4 : ∀ z : ZMod (L ν), z + 1 = x ν ↔ z = x ν - 1 := fun z ↦ eq_sub_iff_add_eq.symm
      simp only [h4, sum_ite_eq', mem_univ, ite_true]
    have e2 : ∑ z, g μ z ≤ 2 / (1 - κ') := by
      simp only [hg, ite_true]
      exact sum_interval_le (x μ) r hκ'0 hκ'
    have e3 : ∏ i ∈ (univ.erase ν).erase μ, ∑ z, g i z =
        ∏ i ∈ (univ.erase ν).erase μ, (L i : ℝ) := prod_congr rfl fun i hi ↦ by
      obtain ⟨h4, h5⟩ := mem_erase.1 hi
      have h6 := (mem_erase.1 h5).1
      simp only [hg, ite_eq_right h4, ite_eq_right h6, sum_const, card_univ, ZMod.card,
        nsmul_eq_mul, mul_one]
    rw [e1, one_mul, e3]
    exact mul_le_mul_of_nonneg_right e2 (prod_nonneg fun i _ ↦ Nat.cast_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left h3 hX0
  calc _ ≤ 2 * (X * (2 / (1 - κ') * ∏ i ∈ (univ.erase ν).erase μ, (L i : ℝ))) := by linarith
    _ = _ := by ring

end LGT.Ising

end
