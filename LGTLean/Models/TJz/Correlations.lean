/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TJz.Binomial
import LGTLean.Models.TJz.Defs
import Mathlib.Algebra.BigOperators.Field

/-!
# Infinite-temperature averages for the `t-J_z` chain

Averages over all configurations of `L` sites, each empty or with a spin up or down (`avg`). The
number of fermions on `m` sites is binomial (`avg_count`), the site `j` holds the fermion `k` with
the probability `2 / 3 occ j k` (`avg_holds`), and the overlaps of the spins of the sites with the
spins of the fermions, times functions of the number of fermions, are averages over the occupied
sites alone (`avg_spin_mul_fermionSpin`, `avg_fermionSpin_mul`). The sites and the fermions are
numbered from `0`. -/

open Finset

namespace LGT.TJz

variable {L : ℕ}

/-- The average over all configurations, that is, at infinite temperature. -/
noncomputable def avg (F : Config L → ℝ) : ℝ := (∑ s, F s) / 3 ^ L

theorem avg_add (F G : Config L → ℝ) : avg (fun s ↦ F s + G s) = avg F + avg G := by
  simp only [avg, sum_add_distrib, add_div]

theorem avg_mul_left (c : ℝ) (F : Config L → ℝ) : avg (fun s ↦ c * F s) = c * avg F := by
  simp only [avg, ← mul_sum, mul_div_assoc]

theorem avg_sum {ι : Type*} (t : Finset ι) (F : ι → Config L → ℝ) :
    avg (fun s ↦ ∑ i ∈ t, F i s) = ∑ i ∈ t, avg (F i) := by
  simp only [avg]
  rw [sum_comm, sum_div]

theorem avg_nonneg {F : Config L → ℝ} (h : ∀ s, 0 ≤ F s) : 0 ≤ avg F :=
  div_nonneg (sum_nonneg fun s _ ↦ h s) (by positivity)

theorem avg_mono {F G : Config L → ℝ} (h : ∀ s, F s ≤ G s) : avg F ≤ avg G := by
  unfold avg
  gcongr with s
  exact h s

/-- The state of the site `i` is independent of the other sites. -/
theorem avg_mul_site (i : Fin L) (F : Config L → ℝ) (g : Option Bool → ℝ)
    (hF : ∀ s a, F (Function.update s i a) = F s) :
    avg (fun s ↦ F s * g (s i)) = avg F * ((g none + g (some true) + g (some false)) / 3) := by
  have h1 (h : Config L → ℝ) :
      ∑ s, ∑ a, h (Function.update s i a) = 3 * ∑ s, h s := by
    let e := Equiv.funSplitAt i (Option Bool)
    have e1 (s : Config L) (a : Option Bool) :
        Function.update s i a = e.symm (a, (e s).2) := by
      ext1 l
      rcases eq_or_ne l i with rfl | hl
      · simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
      · simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hl]
    simp only [e1]
    rw [← e.symm.sum_comp fun s ↦ ∑ a, h (e.symm (a, (e s).2)), ← e.symm.sum_comp h]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    rw [sum_const, card_univ, nsmul_eq_mul, sum_comm]
    simp
  have h2 := h1 fun s ↦ F s * g (s i)
  simp only [hF, Function.update_self, ← mul_sum, ← sum_mul] at h2
  have h3 : ∑ a, g a = g none + g (some true) + g (some false) := by
    simp [Fintype.sum_option, add_assoc]
  rw [h3] at h2
  unfold avg
  linear_combination (-1 / (3 * 3 ^ L) : ℝ) * h2

/-- The spins of different fermions are independent of each other and of the occupied sites. -/
theorem avg_eq_zero_of_flip (i : Fin L) (F : Config L → ℝ)
    (hF : ∀ s, F (Function.update s i ((s i).map not)) = -F s) : avg F = 0 := by
  let e : Config L ≃ Config L := Function.Involutive.toPerm
    (fun s ↦ Function.update s i ((s i).map not)) fun s ↦ by
      ext1 l
      rcases eq_or_ne l i with rfl | hl
      · simp only [Function.update_self, Option.map_map]
        cases s l <;> simp
      · simp [Function.update_of_ne hl]
  have h : ∑ s, F s = -∑ s, F s := by
    conv_lhs => rw [← e.sum_comp]
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun s _ ↦ hF s
  rw [avg, show ∑ s, F s = 0 by linarith, zero_div]

/-! ### The number of fermions -/

theorem count_update_of_le (s : Config L) (i : Fin L) (a : Option Bool) {m : ℕ} (h : m ≤ i) :
    count (Function.update s i a) m = count s m := by
  unfold count
  congr 1
  ext l
  simp only [mem_filter, mem_univ, true_and]
  refine and_congr_right fun hl ↦ ?_
  rw [Function.update_of_ne]
  rintro rfl
  omega

theorem count_succ (s : Config L) (i : Fin L) :
    count s (i + 1) = count s i + if (s i).isSome then 1 else 0 := by
  unfold count
  split_ifs with h
  · rw [← card_insert_of_notMem (a := i) (by simp)]
    congr 1
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_ne l i with rfl | hl
      · exact .inl rfl
      · exact .inr ⟨by have := Fin.val_ne_of_ne hl; omega, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨by omega, h⟩
      · exact ⟨by omega, h2⟩
  · rw [add_zero]
    congr 1
    ext l
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      have : l ≠ i := by rintro rfl; exact h h2
      have := Fin.val_ne_of_ne this
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩

theorem count_zero (s : Config L) : count s 0 = 0 := by simp [count]

theorem count_le (s : Config L) (m : ℕ) (hm : m ≤ L) : count s m ≤ m := by
  induction m with
  | zero => rw [count_zero]
  | succ m ih =>
    have h := count_succ s ⟨m, hm⟩
    simp only at h
    rw [h]
    have := ih (by omega)
    split_ifs <;> omega

/-- The number of fermions on `m` sites has a binomial distribution. -/
theorem avg_count (m : ℕ) (hm : m ≤ L) (g : ℕ → ℝ) :
    avg (fun s : Config L ↦ g (count s m)) = ∑ k ∈ range (m + 1), occ m k * g k := by
  induction m generalizing g with
  | zero =>
    have h3 : (3 : ℝ) ^ L ≠ 0 := by positivity
    simp [count_zero, avg, occ_zero_zero, h3]
  | succ m ih =>
    rw [sum_range_occ_mul, ← ih (by omega) fun k ↦ 2 / 3 * g (k + 1) + 1 / 3 * g k]
    let i : Fin L := ⟨m, hm⟩
    have h1 (s : Config L) : g (count s (m + 1)) =
        g (count s m + 1) * (if (s i).isSome then 1 else 0) +
          g (count s m) * (if (s i).isSome then 0 else 1) := by
      have h := count_succ s i
      simp only [i] at h ⊢
      rw [h]
      split_ifs <;> simp
    simp only [h1]
    rw [avg_add, avg_mul_site i (fun s ↦ g (count s m + 1)) (fun a ↦ if a.isSome then 1 else 0)
        fun s a ↦ by rw [count_update_of_le s i a le_rfl],
      avg_mul_site i (fun s ↦ g (count s m)) (fun a ↦ if a.isSome then 0 else 1)
        fun s a ↦ by rw [count_update_of_le s i a le_rfl], avg_add]
    rw [avg_mul_left, avg_mul_left]
    simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ite_false, ite_true]
    ring

/-- The indicator that the site `j` holds the fermion `k`. -/
def holds (k : ℕ) (j : Fin L) (s : Config L) : ℝ := if Holds s k j then 1 else 0

theorem holds_eq (k : ℕ) (j : Fin L) (s : Config L) :
    holds k j s = (if count s j = k then 1 else 0) * if (s j).isSome then 1 else 0 := by
  by_cases h : (s j).isSome <;> by_cases h' : count s j = k <;>
    simp [holds, Holds, h, h']

/-- The probability that the site `j` holds the fermion `k`. -/
theorem avg_holds (k : ℕ) (j : Fin L) : avg (holds k j) = 2 / 3 * occ j k := by
  have h : holds k j = fun s : Config L ↦
      (if count s j = k then 1 else 0) * if (s j).isSome then (1 : ℝ) else 0 := by
    ext s; exact holds_eq k j s
  rw [h, avg_mul_site j (fun s ↦ if count s j = k then 1 else 0)
    (fun a ↦ if a.isSome then 1 else 0) fun s a ↦ by rw [count_update_of_le s j a le_rfl],
    avg_count j j.isLt.le fun n ↦ if n = k then 1 else 0]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range, Option.isSome_none,
    Option.isSome_some, Bool.false_eq_true, ite_false, ite_true]
  split_ifs with h
  · ring
  · rw [occ_eq_zero (by omega)]
    ring

theorem holds_flip (k : ℕ) (i j : Fin L) (s : Config L) :
    holds k j (Function.update s i ((s i).map not)) = holds k j s := by
  have h (l : Fin L) : (Function.update s i ((s i).map not) l).isSome = (s l).isSome := by
    rcases eq_or_ne l i with rfl | hl
    · simp
    · rw [Function.update_of_ne hl]
  refine if_congr ?_ rfl rfl
  simp only [Holds, count, h]

theorem count_flip (m : ℕ) (i : Fin L) (s : Config L) :
    count (Function.update s i ((s i).map not)) m = count s m := by
  have h (l : Fin L) : (Function.update s i ((s i).map not) l).isSome = (s l).isSome := by
    rcases eq_or_ne l i with rfl | hl
    · simp
    · rw [Function.update_of_ne hl]
  simp only [count, h]

theorem spin_not (a : Option Bool) : spin (a.map not) = -spin a := by
  rcases a with _ | _ | _ <;> simp [spin]

theorem fermionSpin_eq (s : Config L) (k : ℕ) :
    fermionSpin s k = ∑ j, holds k j s * spin (s j) := by
  unfold fermionSpin holds
  exact sum_congr rfl fun j _ ↦ by split_ifs <;> simp

theorem holds_mul_spin_sq (k : ℕ) (j : Fin L) (s : Config L) :
    holds k j s * (spin (s j) * spin (s j)) = holds k j s := by
  unfold holds
  split_ifs with h
  · obtain ⟨h, -⟩ := h
    rcases hs : s j with _ | _ | _
    · simp [hs] at h
    · simp [spin]
    · simp [spin]
  · rw [zero_mul]

/-- Different sites have independent spins. -/
theorem avg_spin_mul_spin {i j : Fin L} (hij : i ≠ j) (G : Config L → ℝ)
    (hG : ∀ s, G (Function.update s i ((s i).map not)) = G s) :
    avg (fun s ↦ G s * (spin (s i) * spin (s j))) = 0 := by
  refine avg_eq_zero_of_flip i _ fun s ↦ ?_
  rw [hG, Function.update_self, Function.update_of_ne hij.symm, spin_not]
  ring

/-- The overlap of the spin on the site `j` with a conserved quantity. -/
theorem avg_spin_mul_fermionSpin (j : Fin L) (k : ℕ) (f : ℕ → ℝ) :
    avg (fun s : Config L ↦ spin (s j) * (fermionSpin s k * f (count s L))) =
      avg fun s ↦ holds k j s * f (count s L) := by
  have h1 (s : Config L) : spin (s j) * (fermionSpin s k * f (count s L)) =
      ∑ i, holds k i s * f (count s L) * (spin (s j) * spin (s i)) := by
    rw [fermionSpin_eq, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  simp only [h1]
  rw [avg_sum, sum_eq_single_of_mem j (mem_univ j) fun i _ hi ↦
    avg_spin_mul_spin hi.symm _ fun s ↦ by rw [holds_flip, count_flip]]
  congr 1
  ext s
  rw [mul_right_comm, holds_mul_spin_sq]

/-- Exactly one site holds the fermion `k`, if there are more than `k` fermions. -/
theorem sum_holds (k : ℕ) (s : Config L) : ∑ j, holds k j s = if k < count s L then 1 else 0 := by
  have hmono {i j : Fin L} (hij : i < j) (hi : (s i).isSome) : count s i < count s j := by
    unfold count
    refine card_lt_card ⟨fun l hl ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hl
      exact mem_filter.2 ⟨mem_univ l, by have := Fin.lt_def.1 hij; omega, h2⟩
    · have := (mem_filter.1 (h (mem_filter.2 ⟨mem_univ i, Fin.lt_def.1 hij, hi⟩))).2.1
      omega
  have hinj : Set.InjOn (fun j : Fin L ↦ count s j) {j | (s j).isSome} := by
    intro i hi j hj h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact absurd h (hmono h' hi).ne
    · exact h'
    · exact absurd h (hmono h' hj).ne'
  let O : Finset (Fin L) := {j | (s j).isSome}
  have hO : #O = count s L := by
    unfold count
    congr 1
    ext l
    simp [O]
  have himg : O.image (fun j : Fin L ↦ count s j) = range (count s L) := by
    refine eq_of_subset_of_card_le (fun n hn ↦ ?_) ?_
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hn
      rw [mem_range]
      refine card_lt_card ⟨fun l hl ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨-, h1, h2⟩ := mem_filter.1 hl
        exact mem_filter.2 ⟨mem_univ l, l.isLt, h2⟩
      · have := (mem_filter.1 (h (mem_filter.2 ⟨mem_univ j, j.isLt, (mem_filter.1 hj).2⟩))).2.1
        omega
    · have hinj' : Set.InjOn (fun j : Fin L ↦ count s j) (O : Set (Fin L)) := fun i hi j hj h ↦
        hinj (mem_filter.1 hi).2 (mem_filter.1 hj).2 h
      rw [card_range, card_image_of_injOn hinj', hO]
  split_ifs with h
  · obtain ⟨j, hj, hjk⟩ := mem_image.1 (himg ▸ mem_range.2 h)
    have hj' := (mem_filter.1 hj).2
    rw [sum_eq_single_of_mem j (mem_univ j) fun i _ hi ↦ ?_]
    · exact ite_eq_left ⟨hj', hjk⟩
    · refine ite_eq_right fun hi' ↦ hi (hinj hi'.1 hj' (hi'.2.trans hjk.symm))
  · refine sum_eq_zero fun j _ ↦ ite_eq_right fun hj ↦ h ?_
    rw [← mem_range, ← himg, mem_image]
    exact ⟨j, mem_filter.2 ⟨mem_univ j, hj.1⟩, hj.2⟩

/-- The conserved quantities for different fermions are orthogonal. -/
theorem avg_fermionSpin_mul (k l : ℕ) (f : ℕ → ℝ) :
    avg (fun s : Config L ↦ fermionSpin s k * fermionSpin s l * f (count s L)) =
      if k = l then avg fun s : Config L ↦ (if k < count s L then 1 else 0) * f (count s L)
      else 0 := by
  have h1 (s : Config L) : fermionSpin s k * fermionSpin s l * f (count s L) =
      ∑ i, ∑ j, holds k i s * holds l j s * f (count s L) * (spin (s i) * spin (s j)) := by
    rw [fermionSpin_eq, fermionSpin_eq, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_mul]
    exact sum_congr rfl fun j _ ↦ by ring
  simp only [h1]
  rw [avg_sum]
  have h2 (i : Fin L) : avg (fun s ↦ ∑ j, holds k i s * holds l j s * f (count s L) *
      (spin (s i) * spin (s j))) =
      avg fun s ↦ holds k i s * holds l i s * f (count s L) := by
    rw [avg_sum, sum_eq_single_of_mem i (mem_univ i) fun j _ hj ↦
      avg_spin_mul_spin hj.symm _ fun s ↦ by rw [holds_flip, holds_flip, count_flip]]
    congr 1
    ext s
    have := holds_mul_spin_sq k i s
    linear_combination holds l i s * f (count s L) * this
  simp only [h2]
  rw [← avg_sum]
  split_ifs with hkl
  · subst hkl
    congr 1
    ext s
    rw [← sum_holds, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    unfold holds
    split_ifs <;> simp
  · have : ∀ s : Config L, ∑ i, holds k i s * holds l i s * f (count s L) = 0 := fun s ↦ by
      refine sum_eq_zero fun i _ ↦ ?_
      unfold holds
      by_cases h : Holds s k i
      · rw [ite_eq_right (c := Holds s l i) fun h' ↦ hkl (h.2.symm.trans h'.2), mul_zero, zero_mul]
      · rw [ite_eq_right h, zero_mul, zero_mul]
    simp [this, avg]

/-- The mean of the number of fermions, if the site `j` holds the fermion `k`. -/
theorem avg_holds_mul_dev (k : ℕ) (j : Fin L) :
    avg (fun s ↦ holds k j s * dev L (count s L)) = 2 / 3 * occ j k * (dev j k + 1 / 3) := by
  have h (m : ℕ) (hm : (j : ℕ) + 1 ≤ m) (hL : m ≤ L) :
      avg (fun s ↦ holds k j s * count s m) =
        2 / 3 * occ j k * (k + 1 + 2 / 3 * ((m : ℝ) - j - 1)) := by
    induction m, hm using Nat.le_induction with
    | base =>
      have h1 (s : Config L) : holds k j s * count s (j + 1) = ((k : ℝ) + 1) * holds k j s := by
        unfold holds
        split_ifs with h
        · rw [count_succ, ite_eq_left h.1, h.2]
          push_cast
          ring
        · ring
      simp only [h1]
      rw [avg_mul_left, avg_holds]
      push_cast
      ring
    | succ m hm ih =>
      let i : Fin L := ⟨m, hL⟩
      have h1 (s : Config L) : holds k j s * (count s (m + 1) : ℝ) =
          holds k j s * count s m + holds k j s * if (s i).isSome then 1 else 0 := by
        have h2 := count_succ s i
        simp only [i] at h2 ⊢
        rw [h2]
        push_cast
        ring
      simp only [h1]
      rw [avg_add, ih (by omega), avg_mul_site i (holds k j) (fun a ↦ if a.isSome then 1 else 0)
        fun s a ↦ ?_, avg_holds]
      · simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ite_false, ite_true]
        push_cast
        ring
      · rw [holds_eq, holds_eq, count_update_of_le s i a (by simp only [i]; omega),
          Function.update_of_ne]
        rintro rfl
        simp only [i] at hm
        omega
  have h1 (s : Config L) : holds k j s * dev L (count s L) =
      holds k j s * count s L + -(2 / 3 * (L : ℝ)) * holds k j s := by
    rw [dev]; ring
  simp only [h1]
  rw [avg_add, avg_mul_left, h L j.isLt le_rfl, avg_holds, dev]
  ring

end LGT.TJz
