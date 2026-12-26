/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.EastModel.Count
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.LinearCombination

/-!
# Averages at a fixed number of particles

`avg L N F` is the average of `F` over all configurations of `N` particles on the sites `1, …, L`,
the average over a charge sector in arXiv:2307.01993v1, `main.tex`, line 121. The sites are
exchangeable (`avg_swap`), and two different sites are negatively correlated. So the number of
particles on a set of sites deviates from its mean by at most the square root of the number of
sites, on average (`avg_abs_fluct_le`).

The averages of the number of records and of the number of particles after a record follow
(`avg_numStarts`, `avg_numRecords_le`), and the average length of the full block at the end of the
chain is at most of the order `√L` (`avg_tail_le`).
-/

open Finset

namespace LGT.EastModel

/-- The configurations of `N` particles on the sites `1, …, L`. -/
def configs (L N : ℕ) : Finset (Finset ℕ) := powersetCard N (Icc 1 L)

/-- The average over the configurations of `N` particles on `L` sites. -/
noncomputable def avg (L N : ℕ) (F : Finset ℕ → ℝ) : ℝ := (∑ S ∈ configs L N, F S) / #(configs L N)

variable {L N r : ℕ}

theorem mem_configs {S : Finset ℕ} : S ∈ configs L N ↔ S ⊆ Icc 1 L ∧ #S = N := mem_powersetCard

theorem card_configs_pos (h : N ≤ L) : (0 : ℝ) < #(configs L N) := by
  rw [configs, card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]
  exact_mod_cast Nat.choose_pos h

theorem avg_add (F G : Finset ℕ → ℝ) : avg L N (fun S ↦ F S + G S) = avg L N F + avg L N G := by
  rw [avg, sum_add_distrib, add_div, avg, avg]

theorem avg_const_mul (c : ℝ) (F : Finset ℕ → ℝ) :
    avg L N (fun S ↦ c * F S) = c * avg L N F := by
  rw [avg, ← mul_sum, mul_div_assoc, avg]

theorem avg_sum {ι : Type*} (s : Finset ι) (F : ι → Finset ℕ → ℝ) :
    avg L N (fun S ↦ ∑ i ∈ s, F i S) = ∑ i ∈ s, avg L N (F i) := by
  simp only [avg]
  rw [sum_comm, sum_div]

theorem avg_const (h : N ≤ L) (c : ℝ) : avg L N (fun _ ↦ c) = c := by
  rw [avg, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (card_configs_pos h).ne']

theorem avg_mono {F G : Finset ℕ → ℝ} (h : ∀ S ∈ configs L N, F S ≤ G S) :
    avg L N F ≤ avg L N G := by
  unfold avg
  gcongr with S hS
  exact h S hS

theorem avg_congr {F G : Finset ℕ → ℝ} (h : ∀ S ∈ configs L N, F S = G S) :
    avg L N F = avg L N G := by
  rw [avg, avg, sum_congr rfl h]

theorem avg_nonneg {F : Finset ℕ → ℝ} (h : ∀ S ∈ configs L N, 0 ≤ F S) : 0 ≤ avg L N F :=
  div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

theorem abs_avg_le (F : Finset ℕ → ℝ) : |avg L N F| ≤ avg L N fun S ↦ |F S| := by
  rw [avg, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), avg]
  gcongr
  exact abs_sum_le_sum_abs _ _

/-- The sites are exchangeable. -/
theorem avg_swap {a b : ℕ} (ha : a ∈ Icc 1 L) (hb : b ∈ Icc 1 L) (F : Finset ℕ → ℝ) :
    avg L N (fun S ↦ F (S.map (Equiv.swap a b).toEmbedding)) = avg L N F := by
  have hmap (S : Finset ℕ) (hS : S ∈ configs L N) :
      S.map (Equiv.swap a b).toEmbedding ∈ configs L N := by
    obtain ⟨h1, h2⟩ := mem_configs.1 hS
    refine mem_configs.2 ⟨fun x hx ↦ ?_, by rw [card_map, h2]⟩
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
    rw [Equiv.coe_toEmbedding, Equiv.swap_apply_def]
    split_ifs
    · exact hb
    · exact ha
    · exact h1 hy
  have hinv (S : Finset ℕ) :
      (S.map (Equiv.swap a b).toEmbedding).map (Equiv.swap a b).toEmbedding = S := by
    ext x
    simp [mem_map_equiv]
  unfold avg
  congr 1
  exact sum_nbij' (fun S ↦ S.map (Equiv.swap a b).toEmbedding)
    (fun S ↦ S.map (Equiv.swap a b).toEmbedding) hmap hmap (fun S _ ↦ hinv S) (fun S _ ↦ hinv S)
    fun _ _ ↦ rfl

/-! ### Fluctuations -/

/-- The deviation of the occupation of the site `j` from the density. -/
noncomputable def dev (L N : ℕ) (S : Finset ℕ) (j : ℕ) : ℝ := (if j ∈ S then 1 else 0) - N / L

theorem density_le_one (h : N ≤ L) : (N : ℝ) / L ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem dev_sq_le (h : N ≤ L) (S : Finset ℕ) (j : ℕ) : dev L N S j ^ 2 ≤ 1 := by
  have h1 := density_le_one h
  have h2 : (0 : ℝ) ≤ N / L := by positivity
  rw [sq_le_one_iff_abs_le_one, abs_le, dev]
  split_ifs <;> constructor <;> linarith

theorem sum_dev {S : Finset ℕ} (hS : S ∈ configs L N) : ∑ j ∈ Icc 1 L, dev L N S j = 0 := by
  obtain ⟨h1, h2⟩ := mem_configs.1 hS
  simp only [dev]
  rw [sum_sub_distrib, sum_ite_mem, inter_eq_right.2 h1, sum_const, sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, h2, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have : N = 0 := by rw [← h2, card_eq_zero]; simpa using h1
    simp [this]
  · have : (L : ℝ) ≠ 0 := by positivity
    field_simp
    simp

theorem dev_map_swap (S : Finset ℕ) (a b j : ℕ) :
    dev L N (S.map (Equiv.swap a b).toEmbedding) j = dev L N S (Equiv.swap a b j) := by
  simp only [dev, mem_map_equiv, Equiv.symm_swap]

/-- Two different sites are negatively correlated. -/
theorem avg_dev_mul_dev_nonpos {i j : ℕ} (hi : i ∈ Icc 1 L) (hj : j ∈ Icc 1 L) (hij : i ≠ j) :
    avg L N (fun S ↦ dev L N S i * dev L N S j) ≤ 0 := by
  by_contra! hpos
  have h1 : ∀ k ∈ (Icc 1 L).erase i, avg L N (fun S ↦ dev L N S i * dev L N S k) =
      avg L N fun S ↦ dev L N S i * dev L N S j := by
    intro k hk
    obtain ⟨hki, hk⟩ := mem_erase.1 hk
    rw [← avg_swap hj hk fun S ↦ dev L N S i * dev L N S k]
    refine avg_congr fun S _ ↦ ?_
    rw [dev_map_swap, dev_map_swap, Equiv.swap_apply_of_ne_of_ne hij hki.symm,
      Equiv.swap_apply_right]
  have h2 : ∑ k ∈ Icc 1 L, avg L N (fun S ↦ dev L N S i * dev L N S k) = 0 := by
    rw [← avg_sum]
    have : avg L N (fun S ↦ ∑ k ∈ Icc 1 L, dev L N S i * dev L N S k) = avg L N fun _ ↦ 0 :=
      avg_congr fun S hS ↦ by rw [← mul_sum, sum_dev hS, mul_zero]
    rw [this, avg, sum_const_zero, zero_div]
  rw [← add_sum_erase _ _ hi, sum_congr rfl h1] at h2
  have h3 : 0 ≤ avg L N fun S ↦ dev L N S i * dev L N S i :=
    avg_nonneg fun S _ ↦ mul_self_nonneg _
  have h4 : 0 < ∑ k ∈ (Icc 1 L).erase i, avg L N fun S ↦ dev L N S i * dev L N S j :=
    sum_pos (fun _ _ ↦ hpos) ⟨j, mem_erase.2 ⟨hij.symm, hj⟩⟩
  linarith

/-- The deviation of the number of particles on a set of sites from its mean. -/
noncomputable def fluct (L N : ℕ) (A : Finset ℕ) (S : Finset ℕ) : ℝ := ∑ j ∈ A, dev L N S j

theorem avg_fluct_sq_le (h : N ≤ L) {A : Finset ℕ} (hA : A ⊆ Icc 1 L) :
    avg L N (fun S ↦ fluct L N A S ^ 2) ≤ #A := by
  have h1 (S : Finset ℕ) : fluct L N A S ^ 2 = ∑ i ∈ A, ∑ j ∈ A, dev L N S i * dev L N S j := by
    rw [fluct, sq, sum_mul_sum]
  simp only [h1]
  rw [avg_sum, card_eq_sum_ones, Nat.cast_sum]
  refine sum_le_sum fun i hi ↦ ?_
  rw [avg_sum, ← add_sum_erase _ _ hi]
  have h2 : avg L N (fun S ↦ dev L N S i * dev L N S i) ≤ 1 := by
    rw [← avg_const (L := L) h 1]
    exact avg_mono fun S _ ↦ by rw [← sq]; exact dev_sq_le h S i
  have h3 : ∑ j ∈ A.erase i, avg L N (fun S ↦ dev L N S i * dev L N S j) ≤ 0 :=
    sum_nonpos fun j hj ↦ avg_dev_mul_dev_nonpos (hA hi) (hA (mem_erase.1 hj).2)
      (mem_erase.1 hj).1.symm
  push_cast
  linarith

theorem avg_abs_fluct_le (h : N ≤ L) {A : Finset ℕ} (hA : A ⊆ Icc 1 L) :
    avg L N (fun S ↦ |fluct L N A S|) ≤ √(#A) := by
  refine Real.le_sqrt_of_sq_le (le_trans ?_ (avg_fluct_sq_le h hA))
  have hc := card_configs_pos h
  have h1 := sq_sum_le_card_mul_sum_sq (s := configs L N) (f := fun S ↦ |fluct L N A S|)
  simp only [sq_abs] at h1
  rw [avg, avg, div_pow, div_le_div_iff₀ (by positivity) hc]
  have h2 := mul_le_mul_of_nonneg_right h1 hc.le
  linear_combination h2

/-- The sum of the inverse square roots. -/
theorem sum_inv_sqrt_le (L : ℕ) : ∑ m ∈ Icc 1 L, 1 / √(m : ℝ) ≤ 2 * √(L : ℝ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [← insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp)]
    have h1 : √((L : ℝ) + 1) ^ 2 = L + 1 := Real.sq_sqrt (by positivity)
    have h2 : √(L : ℝ) ^ 2 = L := Real.sq_sqrt (by positivity)
    have h3 : 0 < √((L : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h4 : 1 / √((L : ℝ) + 1) ≤ 2 * √((L : ℝ) + 1) - 2 * √(L : ℝ) := by
      rw [div_le_iff₀ h3]
      linarith [sq_nonneg (√((L : ℝ) + 1) - √(L : ℝ))]
    push_cast
    linarith

theorem sum_inv_sqrt_sub_le (L : ℕ) :
    ∑ i ∈ range L, 1 / √((L - i : ℕ) : ℝ) ≤ 2 * √(L : ℝ) := by
  refine le_trans (le_of_eq ?_) (sum_inv_sqrt_le L)
  refine sum_nbij' (fun i ↦ L - i) (fun m ↦ L - m) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
  all_goals simp only [mem_range, mem_Icc]; omega

/-! ### Records -/

/-- The walk up to `i` depends on the sites up to `i` only. -/
theorem walk_congr {S S' : Finset ℕ} {i : ℕ} (h : ∀ j ≤ i, j ∈ S ↔ j ∈ S') :
    walk r S i = walk r S' i := by
  refine sum_congr rfl fun j hj ↦ ?_
  simp only [h (j + 1) (by have := mem_range.1 hj; omega)]

theorem isLow_congr {S S' : Finset ℕ} {i : ℕ} (h : ∀ j ≤ i, j ∈ S ↔ j ∈ S') :
    IsLow r S i ↔ IsLow r S' i := by
  refine or_congr_right (and_congr_right fun _ ↦ forall₂_congr fun k hk ↦ ?_)
  rw [walk_congr h, walk_congr fun j hj ↦ h j (by omega)]

open Classical in
/-- The indicator of a record or the left end of the chain. -/
noncomputable def low (r : ℕ) (i : ℕ) (S : Finset ℕ) : ℝ := if IsLow r S i then 1 else 0

theorem abs_low_le (i : ℕ) (S : Finset ℕ) : |low r i S| ≤ 1 := by
  unfold low
  split_ifs <;> simp

theorem low_congr {S S' : Finset ℕ} {i : ℕ} (h : ∀ j ≤ i, j ∈ S ↔ j ∈ S') :
    low r i S = low r i S' := by
  unfold low
  have h' := isLow_congr (r := r) h
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (h'.1 h1) h2
  · exact absurd (h'.2 h2) h1
  · rfl

/-- The site after a record is occupied with a probability close to the density. -/
theorem abs_avg_low_mul_dev_le (h : N ≤ L) {i : ℕ} (hi : i < L) :
    |avg L N fun S ↦ low r i S * dev L N S (i + 1)| ≤ 1 / √((L - i : ℕ) : ℝ) := by
  have hmem : ∀ l ∈ Ioc i L, l ∈ Icc 1 L := fun l hl ↦ by
    simp only [mem_Ioc, mem_Icc] at hl ⊢; omega
  have h1 : ∀ l ∈ Ioc i L, avg L N (fun S ↦ low r i S * dev L N S l) =
      avg L N fun S ↦ low r i S * dev L N S (i + 1) := by
    intro l hl
    rw [← avg_swap (hmem (i + 1) (by simp only [mem_Ioc]; omega)) (hmem l hl)
      fun S ↦ low r i S * dev L N S l]
    refine avg_congr fun S _ ↦ ?_
    rw [dev_map_swap, Equiv.swap_apply_right]
    congr 1
    refine low_congr fun j hj ↦ ?_
    rw [mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (by omega)
      (by have := (mem_Ioc.1 hl).1; omega)]
  have h2 : ((L - i : ℕ) : ℝ) * avg L N (fun S ↦ low r i S * dev L N S (i + 1)) =
      avg L N fun S ↦ low r i S * fluct L N (Ioc i L) S := by
    have h3 : ∀ S, low r i S * fluct L N (Ioc i L) S =
        ∑ l ∈ Ioc i L, low r i S * dev L N S l := fun S ↦ by rw [fluct, mul_sum]
    simp only [h3]
    rw [avg_sum, sum_congr rfl h1, sum_const, Nat.card_Ioc, nsmul_eq_mul]
  have h4 : |avg L N fun S ↦ low r i S * fluct L N (Ioc i L) S| ≤ √((L - i : ℕ) : ℝ) := by
    refine (abs_avg_le _).trans (le_trans (avg_mono fun S _ ↦ ?_)
      ((avg_abs_fluct_le h hmem).trans (by rw [Nat.card_Ioc])))
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_low_le i S)
  have h5 : (0 : ℝ) < ((L - i : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hi
  have h6 : √((L - i : ℕ) : ℝ) * √((L - i : ℕ) : ℝ) = ((L - i : ℕ) : ℝ) :=
    Real.mul_self_sqrt h5.le
  have h7 : 0 < √((L - i : ℕ) : ℝ) := Real.sqrt_pos.2 h5
  rw [← h2, abs_mul, abs_of_pos h5] at h4
  rw [le_div_iff₀ h7]
  refine le_of_mul_le_mul_left ?_ h7
  rw [mul_one]
  calc _ = √((L - i : ℕ) : ℝ) * √((L - i : ℕ) : ℝ) *
        |avg L N fun S ↦ low r i S * dev L N S (i + 1)| := by ring
    _ ≤ _ := by rw [h6]; exact h4

theorem sum_low (S : Finset ℕ) : ∑ i ∈ range L, low r i S + low r L S = numRecords r S L + 1 := by
  classical
  rw [← sum_range_succ, sum_range_succ', numRecords_eq_card_low, card_filter, Nat.cast_sum]
  congr 1
  · refine sum_congr rfl fun i _ ↦ ?_
    simp [low, IsLow]
  · simp [low, IsLow]

/-- The average number of particles after a record. -/
theorem avg_numStarts (h : N ≤ L) :
    |avg L N (fun S ↦ (numStarts r L S : ℝ)) - N / L * avg L N fun S ↦ (numRecords r S L : ℝ)| ≤
      2 * √(L : ℝ) + 1 := by
  classical
  have h1 (S : Finset ℕ) : (numStarts r L S : ℝ) =
      ∑ i ∈ range L, low r i S * dev L N S (i + 1) + N / L * ∑ i ∈ range L, low r i S := by
    rw [numStarts, card_filter, Nat.cast_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    unfold low dev
    by_cases h2 : IsLow r S i <;> by_cases h3 : i + 1 ∈ S <;> simp [h2, h3]
  have h2 (S : Finset ℕ) : (numStarts r L S : ℝ) =
      ∑ i ∈ range L, low r i S * dev L N S (i + 1) + (N / L * (numRecords r S L : ℝ) +
        N / L * (1 - low r L S)) := by
    rw [h1, eq_sub_of_add_eq (sum_low S)]
    ring
  simp only [h2]
  rw [avg_add, avg_add, avg_const_mul, avg_const_mul, avg_sum]
  have h3 : |∑ i ∈ range L, avg L N fun S ↦ low r i S * dev L N S (i + 1)| ≤ 2 * √(L : ℝ) :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi ↦
      abs_avg_low_mul_dev_le h (mem_range.1 hi)).trans (sum_inv_sqrt_sub_le L))
  have h4 : 0 ≤ avg L N (fun S ↦ 1 - low r L S) := avg_nonneg fun S _ ↦ by
    linarith [(abs_le.1 (abs_low_le (r := r) L S)).2]
  have h5 : avg L N (fun S ↦ 1 - low r L S) ≤ 1 := by
    refine (avg_mono (G := fun _ ↦ 1) fun S _ ↦ ?_).trans_eq (avg_const h 1)
    unfold low
    split_ifs <;> simp
  have h6 := density_le_one h
  have h7 : (0 : ℝ) ≤ N / L := by positivity
  have h8 := mul_le_mul h6 h5 h4 zero_le_one
  have h9 := mul_nonneg h7 h4
  rw [abs_le] at h3 ⊢
  constructor <;> linarith

theorem card_prefix (S : Finset ℕ) (k : ℕ) :
    (#{j ∈ Icc 1 k | j ∈ S} : ℝ) = fluct L N (Icc 1 k) S + N / L * k := by
  simp only [fluct, dev]
  rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, card_filter,
    Nat.cast_sum]
  push_cast
  ring

/-- The number of records is at least minus the final value of the walk. -/
theorem le_numRecords {S : Finset ℕ} (hS : S ∈ configs L N) :
    (L : ℝ) - (r + 1) * N ≤ numRecords r S L := by
  obtain ⟨h1, h2⟩ := mem_configs.1 hS
  have h3 := (walk_ge_neg_numRecords (r := r) (S := S) L).1 L le_rfl
  rw [walk_eq_card, filter_mem_eq_inter, inter_eq_right.2 h1, h2] at h3
  have h4 : (L : ℤ) - (r + 1) * N ≤ numRecords r S L := by linarith
  exact_mod_cast h4

/-- The fluctuations on all initial parts of the chain are bounded by the ones on a grid. -/
theorem abs_fluct_le_grid (h : N ≤ L) (S : Finset ℕ) {s : ℕ} (hs : 0 < s) {k : ℕ} (hk : k ≤ L) :
    |fluct L N (Icc 1 k) S| ≤
      ∑ g ∈ range (L / s + 1), |fluct L N (Icc 1 (g * s)) S| + s := by
  have h1 : k / s * s ≤ k := Nat.div_mul_le_self k s
  have h2 : k - k / s * s ≤ s := by
    have := Nat.lt_div_mul_add (a := k) hs
    omega
  have h3 : fluct L N (Icc 1 k) S = fluct L N (Icc 1 (k / s * s)) S +
      fluct L N (Ioc (k / s * s) k) S := by
    rw [fluct, fluct, fluct, ← sum_union]
    · congr 1
      ext j
      simp only [mem_Icc, mem_union, mem_Ioc]
      omega
    · rw [disjoint_left]
      intro j hj hj'
      simp only [mem_Icc, mem_Ioc] at hj hj'
      omega
  have h4 : |fluct L N (Ioc (k / s * s) k) S| ≤ s := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ ↦
      (sq_le_one_iff_abs_le_one _).1 (dev_sq_le h S j)).trans ?_)
    rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
    exact_mod_cast h2
  have h5 : |fluct L N (Icc 1 (k / s * s)) S| ≤
      ∑ g ∈ range (L / s + 1), |fluct L N (Icc 1 (g * s)) S| :=
    single_le_sum (f := fun g ↦ |fluct L N (Icc 1 (g * s)) S|) (fun _ _ ↦ abs_nonneg _)
      (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right hk)))
  rw [h3]
  exact (abs_add_le _ _).trans (add_le_add h5 h4)

/-- The upper bound for the average number of records. -/
theorem avg_numRecords_le (h : N ≤ L) {s : ℕ} (hs : 0 < s) :
    avg L N (fun S ↦ (numRecords r S L : ℝ)) ≤ max 0 ((L : ℝ) - (r + 1) * N) +
      (r + 1) * (((L / s : ℕ) + 1) * √(L : ℝ) + s) := by
  have h1 : ∀ S ∈ configs L N, (numRecords r S L : ℝ) ≤ max 0 ((L : ℝ) - (r + 1) * N) +
      (r + 1) * (∑ g ∈ range (L / s + 1), |fluct L N (Icc 1 (g * s)) S| + s) := by
    intro S _
    obtain ⟨-, k, hk, h2⟩ := walk_ge_neg_numRecords (r := r) (S := S) L
    rw [walk_eq_card] at h2
    have h3 : ((r : ℝ) + 1) * #{j ∈ Icc 1 k | j ∈ S} - k = -(numRecords r S L : ℝ) := by
      exact_mod_cast h2
    rw [card_prefix (L := L) (N := N)] at h3
    have h4 := abs_fluct_le_grid h S hs hk
    have h5 := neg_abs_le (fluct L N (Icc 1 k) S)
    have h6 : (k : ℝ) - (r + 1) * (N / L * k) ≤ max 0 ((L : ℝ) - (r + 1) * N) := by
      rcases Nat.eq_zero_or_pos L with rfl | hL
      · obtain rfl := Nat.le_zero.1 hk
        simp
      · have hL' : (0 : ℝ) < L := by exact_mod_cast hL
        have h7 : (k : ℝ) - (r + 1) * (N / L * k) = k / L * ((L : ℝ) - (r + 1) * N) := by
          field_simp
        have h8 : (k : ℝ) / L ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hL'.le
        rw [h7]
        exact (mul_le_mul_of_nonneg_left (le_max_right 0 _) (by positivity)).trans
          (mul_le_of_le_one_left (le_max_left _ _) h8)
    have h9 : ((r : ℝ) + 1) * -fluct L N (Icc 1 k) S ≤
        (r + 1) * (∑ g ∈ range (L / s + 1), |fluct L N (Icc 1 (g * s)) S| + s) := by
      gcongr
      linarith
    linarith
  refine (avg_mono h1).trans ?_
  rw [avg_add, avg_const h, avg_const_mul, avg_add, avg_const h, avg_sum]
  gcongr
  refine (sum_le_sum fun g hg ↦ ?_).trans (le_of_eq ?_) (b := ∑ g ∈ range (L / s + 1), √(L : ℝ))
  · have h2 : g * s ≤ L := (Nat.mul_le_mul_right s (Nat.lt_succ_iff.1 (mem_range.1 hg))).trans
      (Nat.div_mul_le_self L s)
    refine (avg_abs_fluct_le h (Icc_subset_Icc_right h2)).trans ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Real.sqrt_le_sqrt (by exact_mod_cast h2)
  · rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring

/-- All sites after `i` are occupied. -/
def IsFullAfter (L : ℕ) (S : Finset ℕ) (i : ℕ) : Prop := ∀ k ∈ Icc (i + 1) L, k ∈ S

instance (S : Finset ℕ) (i : ℕ) : Decidable (IsFullAfter L S i) :=
  inferInstanceAs (Decidable (∀ k ∈ Icc (i + 1) L, k ∈ S))

/-- The average length of the full block at the right end of the chain. -/
theorem avg_tail_le (h : N ≤ L) (hN : (N : ℝ) / L < 1) :
    avg L N (fun S ↦ (tail L S : ℝ)) ≤ 2 * √(L : ℝ) / (1 - N / L) := by
  have h0 : (0 : ℝ) < 1 - N / L := by linarith
  have h1 : ∀ S ∈ configs L N, (tail L S : ℝ) ≤
      ∑ i ∈ range L, 1 / ((1 - N / L) * (L - i : ℕ)) * |fluct L N (Ioc i L) S| := by
    intro S _
    have h2 : tail L S = ∑ i ∈ range L, if IsFullAfter L S i then 1 else 0 := by
      rw [tail, card_filter]
      refine (sum_nbij' (fun i ↦ i + 1) (fun j ↦ j - 1) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl).symm
      all_goals simp only [mem_range, mem_Icc]; omega
    rw [h2, Nat.cast_sum]
    refine sum_le_sum fun i hi ↦ ?_
    have h3 : (0 : ℝ) < ((L - i : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt (mem_range.1 hi)
    split_ifs with h4
    · have h5 : fluct L N (Ioc i L) S = (1 - N / L) * (L - i : ℕ) := by
        rw [fluct, sum_congr rfl (g := fun _ ↦ 1 - (N : ℝ) / L) fun j hj ↦ ?_, sum_const,
          Nat.card_Ioc, nsmul_eq_mul, mul_comm]
        rw [dev, ite_eq_left (h4 j (by simp only [mem_Ioc, mem_Icc] at hj ⊢; omega))]
      rw [h5, abs_of_pos (by positivity)]
      push_cast
      rw [one_div, inv_mul_cancel₀ (by positivity)]
    · push_cast
      positivity
  refine (avg_mono h1).trans ?_
  rw [avg_sum]
  have h2 : ∀ i ∈ range L, avg L N (fun S ↦ 1 / ((1 - N / L) * (L - i : ℕ)) *
      |fluct L N (Ioc i L) S|) ≤ 1 / (1 - N / L) * (1 / √((L - i : ℕ) : ℝ)) := by
    intro i hi
    have h3 : (0 : ℝ) < ((L - i : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt (mem_range.1 hi)
    have h4 := avg_abs_fluct_le h (A := Ioc i L) fun l hl ↦ by
      simp only [mem_Ioc, mem_Icc] at hl ⊢; omega
    rw [Nat.card_Ioc] at h4
    rw [avg_const_mul]
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
    have h5 : √((L - i : ℕ) : ℝ) * √((L - i : ℕ) : ℝ) = ((L - i : ℕ) : ℝ) :=
      Real.mul_self_sqrt h3.le
    have h6 : √((L - i : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 h3).ne'
    rw [div_mul_div_comm, one_mul, div_mul_eq_mul_div, one_mul,
      div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (1 - (N : ℝ) / L) * h5
  refine (sum_le_sum h2).trans ?_
  rw [← mul_sum, one_div, ← div_eq_inv_mul]
  gcongr
  exact sum_inv_sqrt_sub_le L

end LGT.EastModel
