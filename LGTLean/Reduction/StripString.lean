/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.StripConnected
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic

/-!
# The string and the broken string as chains of Young diagrams

A chain with `2 m + 4` vertices has a static charge at each end: one box in the strip `0`, in the
row `0`, and all other rows in the last strip. The `2 m + 2` vertices between them have the
staggered filling: the odd ones are full, with a box in each of the `N` rows, and the even ones are
empty. The deviations from it are the quarks (`LGT.StripString.quarks`).

* `LGT.StripString.linkEnergy`: the energy of the flux of a link, the quadratic Casimir number of
  the diagram. It vanishes if all rows have the same length, and is at least that of one box, `C_F`,
  otherwise (`LGT.StripString.linkEnergy_ge`).
* `LGT.StripString.gap`: near the resonance all chains other than the string, without quarks, and
  the broken string, with one quark next to each static charge and no flux, have a higher energy.
* `LGT.StripString.step`: the chains between the string and the broken string. The hop from each one
  to the next has an element of at least `1 / √N` (`LGT.StripString.coef_step`).

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset

namespace LGT

namespace StripString

open StripPaths

noncomputable section

variable {N m : ℕ}

/-! ### The energy of the flux -/

/-- The quadratic Casimir number of a diagram with rows `d`, for the generators with
`tr (T_a T_b) = δ_{ab} / 2`. -/
def linkEnergy (N : ℕ) (d : Fin N → ℤ) : ℝ :=
  1 / 2 * (∑ r, (d r : ℝ) ^ 2 - (∑ r, (d r : ℝ)) ^ 2 / N + ∑ r : Fin N, ((N : ℝ) - 1 - 2 * r) * d r)

/-- The Casimir number of one box. -/
def boxEnergy (N : ℕ) : ℝ := ((N : ℝ) ^ 2 - 1) / (2 * N)

theorem boxEnergy_pos (hN : 2 ≤ N) : 0 < boxEnergy N := by
  have h1 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact div_pos (by nlinarith) (by linarith)

theorem sum_linear (N : ℕ) : ∑ r : Fin N, ((N : ℝ) - 1 - 2 * r) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ (N : ℝ) - 1 - 2 * r)]
  have h1 : ∀ j : ℕ, ∑ r ∈ range j, ((N : ℝ) - 1 - 2 * r) = j * (N - j) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [h1]
  ring

/-- A constant added to all rows does not change the Casimir number. -/
theorem linkEnergy_add [NeZero N] (d : Fin N → ℤ) (c : ℤ) :
    linkEnergy N (fun r ↦ d r + c) = linkEnergy N d := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h1 : ∑ r : Fin N, ((N : ℝ) - 1 - 2 * r) * ((d r + c : ℤ) : ℝ) =
      ∑ r : Fin N, ((N : ℝ) - 1 - 2 * r) * d r := by
    push_cast
    simp only [mul_add, sum_add_distrib, ← sum_mul]
    rw [sum_linear, zero_mul, add_zero]
  have h2 : ∑ r, ((d r + c : ℤ) : ℝ) = ∑ r, (d r : ℝ) + N * c := by
    push_cast
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : ∑ r, ((d r + c : ℤ) : ℝ) ^ 2 =
      ∑ r, (d r : ℝ) ^ 2 + 2 * c * ∑ r, (d r : ℝ) + N * c ^ 2 := by
    push_cast
    simp only [add_sq, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_sum]
    congr 2
    exact sum_congr rfl fun r _ ↦ by ring
  rw [linkEnergy, linkEnergy, h1, h2, h3]
  field_simp
  ring

theorem linkEnergy_zero : linkEnergy N 0 = 0 := by simp [linkEnergy]

theorem linkEnergy_of_const [NeZero N] {d : Fin N → ℤ} (h : ∀ r s, d r = d s) :
    linkEnergy N d = 0 := by
  have h1 : d = fun r ↦ (0 : Fin N → ℤ) r + d 0 := funext fun r ↦ by simp [h r 0]
  rw [h1, linkEnergy_add, linkEnergy_zero]

/-- The Casimir number of one box, with full columns before it. -/
theorem linkEnergy_box [NeZero N] (c : ℤ) :
    linkEnergy N (fun r ↦ (if r = 0 then 1 else 0) + c) = boxEnergy N := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [linkEnergy_add, linkEnergy, boxEnergy]
  simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, ite_pow, one_pow, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ite_true, Fin.val_zero, Nat.cast_zero, sub_zero]
  field_simp
  ring

/-- The linear part of the Casimir number as a sum over the pairs of rows. -/
theorem sum_abs_sub {d : Fin N → ℤ} (hd : Antitone d) :
    ∑ r, ∑ s, |(d r : ℝ) - d s| = 2 * ∑ r : Fin N, ((N : ℝ) - 1 - 2 * r) * d r := by
  set σ : Fin N → Fin N → ℝ := fun r s ↦ (if r < s then 1 else 0) - if s < r then 1 else 0 with hσ
  have h1 : ∀ r s, |(d r : ℝ) - d s| = σ r s * (d r - d s) := fun r s ↦ by
    simp only [hσ]
    rcases lt_trichotomy r s with h | rfl | h
    · have h2 : (d s : ℝ) ≤ d r := by exact_mod_cast hd h.le
      rw [ite_eq_left h, ite_eq_right h.not_gt, abs_of_nonneg (by linarith)]
      ring
    · simp
    · have h2 : (d r : ℝ) ≤ d s := by exact_mod_cast hd h.le
      rw [ite_eq_right h.not_gt, ite_eq_left h, abs_of_nonpos (by linarith)]
      ring
  have h2 : ∀ r : Fin N, ∑ s, σ r s = (N : ℝ) - 1 - 2 * r := fun r ↦ by
    simp only [hσ, sum_sub_distrib, sum_boole]
    have e1 : (univ.filter fun s ↦ r < s) = Ioi r := by ext; simp
    have e2 : (univ.filter fun s ↦ s < r) = Iio r := by ext; simp
    have h3 := r.is_lt
    rw [e1, e2, Fin.card_Ioi, Fin.card_Iio, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have h3 : ∀ r s, σ s r = -σ r s := fun r s ↦ by simp only [hσ]; ring
  have h4 : ∑ r, ∑ s, σ r s * (d s : ℝ) = -∑ r, ∑ s, σ r s * (d r : ℝ) := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun r _ ↦ by rw [h3]; ring
  simp only [h1, mul_sub, sum_sub_distrib]
  rw [h4]
  have h5 : ∑ r, ∑ s, σ r s * (d r : ℝ) = ∑ r : Fin N, ((N : ℝ) - 1 - 2 * r) * d r :=
    sum_congr rfl fun r _ ↦ by rw [← sum_mul, h2]
  rw [h5]
  ring

/-- The Casimir number as a sum over the pairs of rows. -/
theorem linkEnergy_eq [NeZero N] {d : Fin N → ℤ} (hd : Antitone d) :
    linkEnergy N d = ∑ r, ∑ s, (((d r : ℝ) - d s) ^ 2 / (4 * N) + |(d r : ℝ) - d s| / 4) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h1 := sum_abs_sub hd
  have h2 : ∑ r, ∑ s, ((d r : ℝ) - d s) ^ 2 =
      2 * N * ∑ r, (d r : ℝ) ^ 2 - 2 * (∑ r, (d r : ℝ)) ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum, ← sum_mul]
    ring
  simp only [sum_add_distrib, ← sum_div]
  rw [h1, h2, linkEnergy]
  field_simp
  ring

/-- **Every other flux has at least the energy of one box.** -/
theorem linkEnergy_ge [NeZero N] {d : Fin N → ℤ} (hd : Antitone d) (h : ∃ r s, d r ≠ d s) :
    boxEnergy N ≤ linkEnergy N d := by
  classical
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  obtain ⟨r₀, s₀, h0⟩ := h
  set B := univ.filter fun r ↦ d r = d r₀ with hB
  have hB1 : 1 ≤ #B := card_pos.2 ⟨r₀, by simp [hB]⟩
  have hB2 : 1 ≤ #Bᶜ := card_pos.2 ⟨s₀, by simp [hB, Ne.symm h0]⟩
  have hB3 : #B + #Bᶜ = N := by rw [card_add_card_compl, Fintype.card_fin]
  set c : ℝ := 1 / (4 * N) + 1 / 4 with hc
  have hc0 : 0 ≤ c := by positivity
  have h1 : ∀ r s, c * ((if r ∈ B then 1 else 0) * (if s ∈ Bᶜ then 1 else 0) +
      (if r ∈ Bᶜ then 1 else 0) * if s ∈ B then 1 else 0) ≤
        ((d r : ℝ) - d s) ^ 2 / (4 * N) + |(d r : ℝ) - d s| / 4 := fun r s ↦ by
    by_cases hrs : d r = d s
    · have h2 : (r ∈ B ↔ s ∈ B) := by simp [hB, hrs]
      rw [hrs, sub_self, abs_zero]
      by_cases h3 : s ∈ B <;> simp [h2, h3]
    · have h2 : (1 : ℝ) ≤ |(d r : ℝ) - d s| := by
        have h3 : 1 ≤ |d r - d s| := Int.one_le_abs (sub_ne_zero.2 hrs)
        exact_mod_cast h3
      have h3 : (1 : ℝ) ≤ ((d r : ℝ) - d s) ^ 2 := by
        rw [← sq_abs]
        nlinarith
      have h4 : c ≤ ((d r : ℝ) - d s) ^ 2 / (4 * N) + |(d r : ℝ) - d s| / 4 := by
        rw [hc]
        gcongr
      refine le_trans ?_ h4
      by_cases h5 : r ∈ B <;> by_cases h6 : s ∈ B <;> simp [h5, h6, hc0]
  rw [linkEnergy_eq hd]
  refine le_trans ?_ (sum_le_sum fun r _ ↦ sum_le_sum fun s _ ↦ h1 r s)
  have h2 : ∑ r, ∑ s, c * ((if r ∈ B then 1 else 0) * (if s ∈ Bᶜ then 1 else 0) +
      (if r ∈ Bᶜ then 1 else 0) * if s ∈ B then (1 : ℝ) else 0) = 2 * c * (#B * #Bᶜ) := by
    simp only [← mul_sum, sum_add_distrib, ← sum_mul, sum_boole, filter_mem_eq_inter, univ_inter]
    ring
  rw [h2]
  have h3 : (N : ℝ) - 1 ≤ #B * #Bᶜ := by
    have h4 : (#B : ℝ) + #Bᶜ = N := by exact_mod_cast hB3
    have h5 : (1 : ℝ) ≤ #B := by exact_mod_cast hB1
    have h6 : (1 : ℝ) ≤ #Bᶜ := by exact_mod_cast hB2
    nlinarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * c))
  rw [boxEnergy, hc]
  field_simp
  ring

theorem linkEnergy_nonneg [NeZero N] {d : Fin N → ℤ} (hd : Antitone d) : 0 ≤ linkEnergy N d := by
  by_cases h : ∃ r s, d r ≠ d s
  · refine le_trans ?_ (linkEnergy_ge hd h)
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
    exact div_nonneg (by nlinarith) (by linarith)
  · push Not at h
    exact (linkEnergy_of_const h).ge

/-! ### Quarks -/

/-- The chains of diagrams between the two static charges. -/
abbrev Chains (N m : ℕ) : Type := Chain N (2 * m + 4) (m + 2)

/-- The rows of a strip without quarks. -/
def fill (N v : ℕ) : Finset (Fin N) := if v % 2 = 1 then univ else ∅

/-- The sector: the first strip is the box in the row `0`, the last one has all other rows. -/
def sector (N m : ℕ) [NeZero N] : Set (Chains N m) :=
  {x | x.val 0 = {0} ∧ x.val (2 * m + 3) = {0}ᶜ}

/-- The number of quarks of a strip. -/
def quarks (x : ℕ → Finset (Fin N)) (v : ℕ) : ℕ := if v % 2 = 1 then N - #(x v) else #(x v)

/-- The number of quarks of a chain. -/
def quarkNumber (m : ℕ) (x : ℕ → Finset (Fin N)) : ℕ := ∑ v ∈ Ico 1 (2 * m + 3), quarks x v

/-- The number of the links with quarks at both ends. -/
def pairs (m : ℕ) (x : ℕ → Finset (Fin N)) : ℕ :=
  #((Ico 1 (2 * m + 2)).filter fun v ↦ quarks x v ≠ 0 ∧ quarks x (v + 1) ≠ 0)

/-- The energy of the flux on the `2 m + 1` links between the vertices `1, …, 2 m + 2`. -/
def electric (m : ℕ) (a : ℝ) (x : ℕ → Finset (Fin N)) : ℝ :=
  ∑ v ∈ Ico 2 (2 * m + 3), a * linkEnergy N (count x v)

/-- The deviation of the number of boxes from the filling. -/
def excess (x : ℕ → Finset (Fin N)) (v : ℕ) : ℤ := #(x v) - #(fill N v)

variable {x : ℕ → Finset (Fin N)} {v : ℕ}

theorem card_fill (N v : ℕ) : #(fill N v) = if v % 2 = 1 then N else 0 := by
  rw [fill]
  split_ifs <;> simp

theorem card_le (x : ℕ → Finset (Fin N)) (v : ℕ) : #(x v) ≤ N :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)

theorem quarks_eq_abs (x : ℕ → Finset (Fin N)) (v : ℕ) : (quarks x v : ℤ) = |excess x v| := by
  have h1 := card_le x v
  rw [quarks, excess, card_fill]
  split_ifs
  · rw [abs_of_nonpos (by omega)]
    omega
  · rw [abs_of_nonneg (by omega)]
    omega

theorem eq_fill (h : quarks x v = 0) : x v = fill N v := by
  have h1 := card_le x v
  rw [quarks] at h
  rw [fill]
  split_ifs at h ⊢
  · refine (Finset.card_eq_iff_eq_univ _).1 ?_
    rw [Fintype.card_fin]
    omega
  · exact card_eq_zero.1 h

theorem sum_count (x : ℕ → Finset (Fin N)) (v : ℕ) :
    ∑ r, count x v r = ∑ w ∈ range v, (#(x w) : ℤ) := by
  simp only [count]
  rw [sum_comm]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [sum_boole, filter_mem_eq_inter, univ_inter]

theorem sum_card_fill (N v : ℕ) :
    ∑ w ∈ Ico 1 (v + 1), (#(fill N w) : ℤ) = N * ((v + 1) / 2 : ℕ) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [sum_Ico_succ_top (by omega), ih, card_fill]
    split_ifs with h
    · rw [show (v + 1 + 1) / 2 = (v + 1) / 2 + 1 by omega]
      push_cast
      ring
    · rw [show (v + 1 + 1) / 2 = (v + 1) / 2 by omega]
      simp

section

variable [NeZero N]

/-- The number of the boxes after `v` strips. -/
theorem sum_count_eq (h0 : x 0 = {0}) (hv : 1 ≤ v) :
    ∑ r, count x v r = 1 + N * (v / 2 : ℕ) + ∑ w ∈ Ico 1 v, excess x w := by
  obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
  rw [sum_count, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), h0]
  simp only [excess, sum_sub_distrib]
  rw [zero_add, sum_card_fill, card_singleton]
  push_cast
  ring

theorem sum_excess {x : Chains N m} (hx : x ∈ sector N m) :
    ∑ w ∈ Ico 1 (2 * m + 3), excess x.val w = 0 := by
  have h1 := sum_count_eq hx.1 (by omega : 1 ≤ 2 * m + 3)
  have h2 : ∑ r, count x.val (2 * m + 4) r = N * (m + 2) := by
    rw [sum_congr rfl fun r _ ↦ x.property.last r, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  have hN := NeZero.pos N
  rw [sum_count, sum_range_succ, ← sum_count, h1, hx.2, card_compl, card_singleton,
    Fintype.card_fin, show (2 * m + 3) / 2 = m + 1 by omega, Nat.cast_sub hN] at h2
  push_cast at h2
  linarith

/-- **A link without flux** needs quarks to its left. -/
theorem dvd_of_const (h0 : x 0 = {0}) (hv : 1 ≤ v) (h : ∀ r s, count x v r = count x v s) :
    (N : ℤ) ∣ 1 + ∑ w ∈ Ico 1 v, excess x w := by
  have h1 := sum_count_eq h0 hv
  rw [sum_congr rfl fun r _ ↦ h r 0, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  exact ⟨count x v 0 - (v / 2 : ℕ), by linarith⟩

omit [NeZero N] in
theorem quarkNumber_eq (x : ℕ → Finset (Fin N)) :
    (quarkNumber m x : ℤ) = ∑ v ∈ Ico 1 (2 * m + 3), |excess x v| := by
  rw [quarkNumber]
  push_cast
  exact sum_congr rfl fun v _ ↦ quarks_eq_abs x v

/-- The number of quarks is even. -/
theorem even_quarkNumber {x : Chains N m} (hx : x ∈ sector N m) :
    Even (quarkNumber m x.val) := by
  have h1 : (∑ v ∈ Ico 1 (2 * m + 3), (|excess x.val v| - excess x.val v)) % 2 = 0 := by
    refine Int.emod_eq_zero_of_dvd (dvd_sum fun v _ ↦ ?_)
    rcases abs_cases (excess x.val v) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · simp
    · exact ⟨-excess x.val v, by ring⟩
  rw [sum_sub_distrib, sum_excess hx, sub_zero, ← quarkNumber_eq] at h1
  rw [Nat.even_iff]
  omega

end

/-! ### The path from the string to the broken string -/

section

variable [NeZero N]

/-- Whether the row `0` has a box in the strip `v` of the chain `i` between the string and the
broken string. -/
def pathZero (m i v : ℕ) : Prop :=
  v = 0 ∨ (v % 2 = 1 ∧ v < 2 * m + 3 ∧ (i = 0 ∨ (v ≠ 1 ∧ (i % 2 = 1 ∨ v ≠ i + 1)))) ∨
    (i ≠ 0 ∧ ((i % 2 = 1 ∧ v = i + 1) ∨ (i % 2 = 0 ∧ (v = i ∨ v = i + 2))))

instance (m i v : ℕ) : Decidable (pathZero m i v) := by
  unfold pathZero
  infer_instance

/-- **The chains from the string to the broken string.** For `i = 0` there are no quarks. For an odd
`i` there is one quark at the vertex `1` and one at `i + 1`, and for an even `i` there is one more
at each of the vertices `i + 1` and `i + 2`. The rows other than the row `0` are those of the string
for all `i`. -/
def pathVal (N m i : ℕ) [NeZero N] (v : ℕ) : Finset (Fin N) :=
  univ.filter fun r ↦ if r = 0 then pathZero m i v else v % 2 = 1 ∧ v ≤ 2 * m + 3

theorem mem_pathVal {i : ℕ} {r : Fin N} : r ∈ pathVal N m i v ↔
    if r = 0 then pathZero m i v else v % 2 = 1 ∧ v ≤ 2 * m + 3 := by
  rw [pathVal, mem_filter]
  simp only [mem_univ, true_and]

/-- Whether the row `0` is longer than the others after `v` strips. -/
def pathBox (i v : ℕ) : ℤ :=
  if i = 0 ∨ v = 1 ∨ (i % 2 = 1 ∧ i + 2 ≤ v) ∨ (i % 2 = 0 ∧ (v = i + 1 ∨ i + 3 ≤ v)) then 1 else 0

theorem count_pathVal {i : ℕ} (hi : i ≤ 2 * m + 1) (hv : 1 ≤ v) (hv' : v ≤ 2 * m + 3) (r : Fin N) :
    count (pathVal N m i) v r = (v / 2 : ℕ) + if r = 0 then pathBox i v else 0 := by
  induction v, hv using Nat.le_induction with
  | base =>
    rw [count_succ]
    simp only [mem_pathVal, count, range_zero, sum_empty, pathBox, pathZero]
    by_cases hr : r = 0 <;> simp [hr]
  | succ v hv ih =>
    rw [count_succ, ih (by omega)]
    by_cases hr : r = 0
    · simp only [mem_pathVal, hr, ite_true, pathBox, pathZero]
      split_ifs <;> omega
    · simp only [mem_pathVal, hr, ite_false]
      split_ifs <;> omega

theorem pathVal_zero (i : ℕ) : pathVal N m i 0 = {0} := by
  ext r
  rw [mem_pathVal, mem_singleton]
  by_cases hr : r = 0 <;> simp [hr, pathZero]

theorem pathVal_last {i : ℕ} (hi : i ≤ 2 * m + 1) : pathVal N m i (2 * m + 3) = {0}ᶜ := by
  ext r
  rw [mem_pathVal, mem_compl, mem_singleton]
  by_cases hr : r = 0
  · simp only [hr, eq_self, ite_true, pathZero, not_true_eq_false, iff_false]
    omega
  · simp only [hr, ite_false, not_false_eq_true, iff_true]
    omega

theorem isChain_pathVal {i : ℕ} (hi : i ≤ 2 * m + 1) :
    IsChain (2 * m + 4) (m + 2) (pathVal N m i) := by
  have h1 : ∀ v, 2 * m + 4 ≤ v → pathVal N m i v = ∅ := fun v hv ↦ by
    ext r
    rw [mem_pathVal]
    simp only [notMem_empty, iff_false]
    by_cases hr : r = 0
    · simp only [hr, ite_true, pathZero]
      omega
    · simp only [hr, ite_false]
      omega
  have h2 : ∀ j r, count (pathVal N m i) (2 * m + 4 + j) r = m + 2 := fun j r ↦ by
    induction j with
    | zero =>
      rw [add_zero, count_succ, count_pathVal hi (by omega) le_rfl, pathVal_last hi]
      have h3 : pathBox i (2 * m + 3) = 1 := by
        rw [pathBox]
        split_ifs <;> omega
      by_cases hr : r = 0 <;> simp [hr, h3] <;> omega
    | succ j ih => rw [← add_assoc, count_succ, ih, h1 _ (by omega), ite_eq_right (notMem_empty r),
        add_zero]
  refine ⟨h1, fun v r s hrs ↦ ?_, fun r ↦ by rw [← add_zero (2 * m + 4), h2]; push_cast; rfl⟩
  have hrs' : (r : ℕ) < s := hrs
  rw [level, level]
  rcases Nat.lt_or_ge (2 * m + 3) v with hv | hv
  · obtain ⟨u, rfl⟩ : ∃ u, v = 2 * m + 4 + u := ⟨v - (2 * m + 4), by omega⟩
    rw [h2, h2]
    omega
  · rcases Nat.eq_zero_or_pos v with rfl | hv0
    · simp [count]
      omega
    · have hs : s ≠ 0 := fun h ↦ by rw [h] at hrs'; simp at hrs'
      rw [count_pathVal hi hv0 hv, count_pathVal hi hv0 hv, ite_eq_right hs]
      have h3 : 0 ≤ pathBox i v := by rw [pathBox]; split_ifs <;> omega
      split_ifs <;> omega

/-- The chains from the string to the broken string, as elements of the sector. -/
def step (N m : ℕ) [NeZero N] (i : ℕ) : Chains N m :=
  ⟨pathVal N m (min i (2 * m + 1)), isChain_pathVal (min_le_right _ _)⟩

theorem coe_step {i : ℕ} (hi : i ≤ 2 * m + 1) : (step N m i).val = pathVal N m i := by
  change pathVal N m (min i (2 * m + 1)) = _
  rw [min_eq_left hi]

theorem step_mem (i : ℕ) : step N m i ∈ sector N m :=
  ⟨pathVal_zero _, pathVal_last (min_le_right _ _)⟩

/-- The link of the hop from the chain `i` to the chain `i + 1`. -/
def stepLink (i : ℕ) : ℕ := if i = 0 then 1 else if i % 2 = 1 then i + 2 else i

theorem stepLink_cases (i : ℕ) : (i = 0 ∧ stepLink i = 1) ∨ (i % 2 = 1 ∧ stepLink i = i + 2) ∨
    (i ≠ 0 ∧ i % 2 = 0 ∧ stepLink i = i) := by
  rw [stepLink]
  split_ifs <;> omega

theorem canMove_step {i : ℕ} (hi : i < 2 * m + 1) :
    CanMove (step N m (i + 1)).val (stepLink i) 0 ∧
      (step N m i).val = up (step N m (i + 1)).val (stepLink i) 0 := by
  rw [coe_step (by omega), coe_step hi.le]
  have hL := stepLink_cases i
  generalize stepLink i = w at hL ⊢
  have h1 : CanMove (pathVal N m (i + 1)) w (0 : Fin N) := by
    rw [CanMove, mem_pathVal, mem_pathVal]
    simp only [eq_self, ite_true, pathZero]
    omega
  refine ⟨h1, funext fun v ↦ Finset.ext fun r ↦ ?_⟩
  rw [mem_up h1, mem_pathVal, mem_pathVal]
  by_cases hr : r = 0
  · simp only [hr, eq_self, ite_true, and_true, pathZero]
    omega
  · simp only [hr, ite_false, and_false, not_false_eq_true, and_true, or_false]

theorem moment_step {i : ℕ} (hi : i < 2 * m + 1) :
    moment (2 * m + 4) (step N m i).val + 1 = moment (2 * m + 4) (step N m (i + 1)).val := by
  obtain ⟨h1, h2⟩ := canMove_step (N := N) hi
  rw [h2]
  exact moment_up h1 (by rw [stepLink]; split_ifs <;> omega)

/-- The chains of the path are different. -/
theorem step_injOn : Set.InjOn (step N m) (Set.Iic (2 * m + 1)) := by
  have h1 : ∀ i ≤ 2 * m + 1, moment (2 * m + 4) (step N m i).val =
      moment (2 * m + 4) (step N m 0).val + i := fun i ↦ by
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [← moment_step (by omega), ih (by omega)]
      ring
  intro i hi j hj h
  have h2 := h1 i hi
  rw [h, h1 j hj] at h2
  omega

/-! ### The elements of the hops along the path -/

theorem prod_succ_div (n : ℕ) : ∏ s : Fin n, (((s : ℕ) : ℝ) + 1 + 1) / ((s : ℕ) + 1) = n + 1 := by
  rw [Fin.prod_univ_eq_prod_range (fun s ↦ ((s : ℝ) + 1 + 1) / (s + 1))]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih]
    push_cast
    field_simp

/-- **The elements of the hops along the path**: a hop that creates a pair of quarks has the square
`1 / N`, and one that annihilates a pair has the square `N`. -/
theorem coef_step {i : ℕ} (hi : i < 2 * m + 1) :
    1 / (N : ℝ) ≤ coef (step N m (i + 1)).val (stepLink i) 0 := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 1 ≤ stepLink i ∧ stepLink i + 1 < 2 * m + 3 := by
    rw [stepLink]
    split_ifs <;> omega
  -- the difference of the row `0` and another one
  have hd : ∀ s : Fin N, s ≠ 0 → level (step N m (i + 1)).val (stepLink i) 0 -
      level (step N m (i + 1)).val (stepLink i) s = pathBox (i + 1) (stepLink i) + s :=
        fun s hs ↦ by
    rw [coe_step (by omega), level, level, count_pathVal (by omega) hL.1 (by omega),
      count_pathVal (by omega) hL.1 (by omega), ite_eq_left rfl, ite_eq_right hs]
    simp only [Fin.val_zero, Nat.cast_zero]
    ring
  have hmem : ∀ v (s : Fin N), s ≠ 0 → v ≤ 2 * m + 3 →
      (s ∈ (step N m (i + 1)).val v ↔ v % 2 = 1) := fun v s hs hv ↦ by
    rw [coe_step (by omega), mem_pathVal, ite_eq_right hs]
    omega
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
  rw [coef, Fin.prod_univ_succ, show (0 : Fin (n + 1)) = 0 from rfl, factor_self, one_mul]
  by_cases hv : stepLink i % 2 = 1
  · -- a pair is created
    have hbox : pathBox (i + 1) (stepLink i) = 1 := by
      rw [pathBox, ite_eq_left (by have := stepLink_cases i; omega)]
    have h1 : ∀ s : Fin n, factor (step (n + 1) m (i + 1)).val (stepLink i) 0 s.succ =
        ((((s : ℕ) : ℝ) + 1 + 1) / ((s : ℕ) + 1))⁻¹ := fun s ↦ by
      have hs := Fin.succ_ne_zero s
      rw [factor, ite_eq_right hs, ite_eq_right fun h ↦ by
          have := (hmem _ _ hs (by omega)).1 h.1; omega,
        ite_eq_left ⟨(hmem _ _ hs (by omega)).2 hv, fun h ↦ by
          have := (hmem _ _ hs (by omega)).1 h; omega⟩, hd _ hs, hbox, inv_div]
      push_cast [Fin.val_succ]
      congr 1 <;> ring
    rw [prod_congr rfl fun s _ ↦ h1 s, prod_inv_distrib, prod_succ_div, one_div]
    push_cast
    exact le_rfl
  · have hbox : pathBox (i + 1) (stepLink i) = 0 := by
      rw [pathBox, ite_eq_right (by have := stepLink_cases i; omega)]
    have h1 : ∀ s : Fin n, factor (step (n + 1) m (i + 1)).val (stepLink i) 0 s.succ =
        (((s : ℕ) : ℝ) + 1 + 1) / ((s : ℕ) + 1) := fun s ↦ by
      have hs := Fin.succ_ne_zero s
      rw [factor, ite_eq_right hs, ite_eq_left ⟨(hmem _ _ hs (by omega)).2 (by omega), fun h ↦
        hv ((hmem _ _ hs (by omega)).1 h)⟩, hd _ hs, hbox]
      push_cast [Fin.val_succ]
      congr 1 <;> ring
    rw [prod_congr rfl fun s _ ↦ h1 s, prod_succ_div]
    push_cast at hN hN0 ⊢
    rw [div_le_iff₀ hN0]
    nlinarith

/-! ### The energies -/

variable {x : Chains N m} {a : ℝ}

theorem electric_step_le (ha : 0 ≤ a) {i : ℕ} (hi : i ≤ 2 * m + 1) :
    electric m a (step N m i).val ≤ (2 * m + 1 : ℕ) * (a * boxEnergy N) := by
  have h1 : ∀ v ∈ Ico 2 (2 * m + 3), a * linkEnergy N (count (step N m i).val v) ≤
      a * boxEnergy N := fun v hv ↦ by
    have hv := mem_Ico.1 hv
    refine mul_le_mul_of_nonneg_left ?_ ha
    rw [coe_step hi, show count (pathVal N m i) v = fun r ↦
      (if r = 0 then pathBox i v else 0) + ((v / 2 : ℕ) : ℤ) from
        funext fun r ↦ by rw [count_pathVal hi (by omega) (by omega), add_comm]]
    rw [pathBox]
    split_ifs
    · exact (linkEnergy_box _).le
    · rw [linkEnergy_of_const fun r s ↦ by simp]
      have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
      exact div_nonneg (by nlinarith) (by linarith)
  refine (sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
  rw [Nat.card_Ico, nsmul_eq_mul]
  rfl

theorem electric_string : electric m a (step N m 0).val = (2 * m + 1 : ℕ) * (a * boxEnergy N) := by
  have h1 : ∀ v ∈ Ico 2 (2 * m + 3), a * linkEnergy N (count (step N m 0).val v) =
      a * boxEnergy N := fun v hv ↦ by
    have hv := mem_Ico.1 hv
    rw [coe_step (by omega), show count (pathVal N m 0) v = fun r ↦
      (if r = 0 then 1 else 0) + ((v / 2 : ℕ) : ℤ) from
        funext fun r ↦ by
          rw [count_pathVal (by omega) (by omega) (by omega), add_comm]
          simp [pathBox],
      linkEnergy_box]
  rw [electric, sum_congr rfl h1, sum_const, Nat.card_Ico, nsmul_eq_mul]
  rfl

theorem electric_broken : electric m a (step N m (2 * m + 1)).val = 0 := by
  refine sum_eq_zero fun v hv ↦ ?_
  have hv := mem_Ico.1 hv
  rw [coe_step le_rfl, linkEnergy_of_const fun r s ↦ ?_, mul_zero]
  have h1 : pathBox (2 * m + 1) v = 0 := by
    rw [pathBox, ite_eq_right (by omega)]
  rw [count_pathVal le_rfl (by omega) (by omega), count_pathVal le_rfl (by omega) (by omega), h1]
  simp

/-- The number of quarks of the chains of the path. -/
theorem quarks_step {i v : ℕ} (hi : i ≤ 2 * m + 1) (hv : 1 ≤ v) (hv' : v < 2 * m + 3) :
    quarks (step N m i).val v = if i ≠ 0 ∧ (v = 1 ∨ (i % 2 = 1 ∧ v = i + 1) ∨
      (i % 2 = 0 ∧ i ≤ v ∧ v ≤ i + 2)) then 1 else 0 := by
  have hN := NeZero.pos N
  rw [coe_step hi, quarks]
  by_cases hz : pathZero m i v <;> by_cases hv2 : v % 2 = 1
  · have h1 : pathVal N m i v = univ := by
      ext r
      rw [mem_pathVal]
      simp only [mem_univ, iff_true]
      split_ifs
      · exact hz
      · exact ⟨hv2, by omega⟩
    rw [h1, ite_eq_left hv2, card_univ, Fintype.card_fin, Nat.sub_self]
    rw [pathZero] at hz
    rw [ite_eq_right (by omega)]
  · have h1 : pathVal N m i v = {0} := by
      ext r
      rw [mem_pathVal, mem_singleton]
      by_cases hr : r = 0 <;> simp [hr, hz, hv2]
    rw [h1, ite_eq_right hv2, card_singleton]
    rw [pathZero] at hz
    rw [ite_eq_left (by omega)]
  · have h1 : pathVal N m i v = {0}ᶜ := by
      ext r
      rw [mem_pathVal, mem_compl, mem_singleton]
      by_cases hr : r = 0
      · simp [hr, hz]
      · simp only [hr, ite_false, not_false_eq_true, iff_true]
        omega
    rw [h1, ite_eq_left hv2, card_compl, card_singleton, Fintype.card_fin]
    rw [pathZero] at hz
    rw [ite_eq_left (by omega)]
    omega
  · have h1 : pathVal N m i v = ∅ := by
      ext r
      rw [mem_pathVal]
      by_cases hr : r = 0 <;> simp [hr, hz, hv2]
    rw [h1, ite_eq_right hv2, card_empty]
    rw [pathZero] at hz
    rw [ite_eq_right (by omega)]

theorem quarkNumber_step_le {i : ℕ} (hi : i ≤ 2 * m + 1) :
    quarkNumber m (step N m i).val ≤ 4 := by
  rw [quarkNumber, sum_congr rfl fun v hv ↦ quarks_step hi (mem_Ico.1 hv).1 (mem_Ico.1 hv).2,
    ← sum_filter, sum_const, smul_eq_mul, mul_one]
  refine (card_le_card (t := {1, i, i + 1, i + 2}) fun v hv ↦ ?_).trans card_le_four
  have := (mem_filter.1 hv).2
  simp only [mem_insert, mem_singleton]
  omega

theorem quarks_string {v : ℕ} (hv : 1 ≤ v) (hv' : v < 2 * m + 3) :
    quarks (step N m 0).val v = 0 := by
  rw [quarks_step (by omega) hv hv', ite_eq_right (by simp)]

theorem quarkNumber_string : quarkNumber m (step N m 0).val = 0 :=
  sum_eq_zero fun v hv ↦ quarks_string (mem_Ico.1 hv).1 (mem_Ico.1 hv).2

theorem pairs_string : pairs m (step N m 0).val = 0 :=
  card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv ↦ by
    have hv := mem_Ico.1 hv
    rw [quarks_string hv.1 (by omega)]
    simp)

theorem quarkNumber_broken : quarkNumber m (step N m (2 * m + 1)).val = 2 := by
  rw [quarkNumber, sum_congr rfl fun v hv ↦
    quarks_step le_rfl (mem_Ico.1 hv).1 (mem_Ico.1 hv).2, ← sum_filter, sum_const, smul_eq_mul,
    mul_one, show (Ico 1 (2 * m + 3)).filter (fun v ↦ 2 * m + 1 ≠ 0 ∧ (v = 1 ∨
      ((2 * m + 1) % 2 = 1 ∧ v = 2 * m + 1 + 1) ∨ ((2 * m + 1) % 2 = 0 ∧ 2 * m + 1 ≤ v ∧
        v ≤ 2 * m + 1 + 2))) = {1, 2 * m + 2} by
      ext v
      simp only [mem_filter, mem_Ico, mem_insert, mem_singleton]
      omega, card_pair (by omega)]

theorem pairs_broken (hm : 1 ≤ m) : pairs m (step N m (2 * m + 1)).val = 0 :=
  card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv ↦ by
    have hv := mem_Ico.1 hv
    rw [quarks_step le_rfl hv.1 (by omega), quarks_step le_rfl (by omega) (by omega)]
    split_ifs <;> simp <;> omega)

/-! ### All other chains -/

theorem electric_nonneg (ha : 0 ≤ a) (x : Chains N m) : 0 ≤ electric m a x.val :=
  sum_nonneg fun v _ ↦ mul_nonneg ha (linkEnergy_nonneg (count_antitone (x.property.anti v)))

/-- Some flux costs at least the energy of one box on one link. -/
theorem electric_ge (ha : 0 ≤ a) {v : ℕ} (hv : v ∈ Ico 2 (2 * m + 3))
    (h : ∃ r s, count x.val v r ≠ count x.val v s) : a * boxEnergy N ≤ electric m a x.val :=
  (mul_le_mul_of_nonneg_left (linkEnergy_ge (count_antitone (x.property.anti v)) h) ha).trans
    (single_le_sum (f := fun v ↦ a * linkEnergy N (count x.val v)) (fun v _ ↦
      mul_nonneg ha (linkEnergy_nonneg (count_antitone (x.property.anti v)))) hv)

omit [NeZero N] in
theorem pairs_le : pairs m x.val ≤ quarkNumber m x.val := by
  rw [pairs, card_filter, quarkNumber]
  refine (sum_le_sum fun v _ ↦ ?_).trans
    (sum_le_sum_of_subset (Ico_subset_Ico le_rfl (by omega : 2 * m + 2 ≤ 2 * m + 3)))
  split_ifs with h
  all_goals omega

/-- A chain without quarks is the string. -/
theorem eq_string (hx : x ∈ sector N m) (h : quarkNumber m x.val = 0) : x = step N m 0 := by
  refine Subtype.ext (funext fun v ↦ ?_)
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · rw [hx.1, (step_mem 0).1]
  rcases Nat.lt_or_ge v (2 * m + 3) with hv' | hv'
  · have h1 := (sum_eq_zero_iff.1 h) v (mem_Ico.2 ⟨hv, hv'⟩)
    rw [eq_fill h1, eq_fill (quarks_string hv hv')]
  rcases hv'.eq_or_lt with rfl | hv'
  · rw [hx.2, (step_mem 0).2]
  · rw [x.property.empty v (by omega), (step N m 0).property.empty v (by omega)]

/-- With two quarks the deviations are at most one. -/
theorem abs_excess_le (hx : x ∈ sector N m) (h : quarkNumber m x.val = 2) {v : ℕ}
    (hv : v ∈ Ico 1 (2 * m + 3)) : |excess x.val v| ≤ 1 := by
  have h1 := quarkNumber_eq (m := m) x.val
  have h2 := sum_excess hx
  have h3 := single_le_sum (f := fun w ↦ |excess x.val w| + excess x.val w)
    (fun w _ ↦ by have := neg_abs_le (excess x.val w); linarith) hv
  have h4 := single_le_sum (f := fun w ↦ |excess x.val w| - excess x.val w)
    (fun w _ ↦ by have := le_abs_self (excess x.val w); linarith) hv
  rw [sum_add_distrib, ← h1, h2, h] at h3
  rw [sum_sub_distrib, ← h1, h2, h] at h4
  rw [abs_le]
  rcases abs_cases (excess x.val v) with ⟨h5, _⟩ | ⟨h5, _⟩ <;> rw [h5] at h3 h4 <;> constructor <;>
    push_cast at * <;> omega

omit [NeZero N] in
/-- With two quarks at two vertices there are no others. -/
theorem quarks_eq_zero (h : quarkNumber m x.val = 2) {u w v : ℕ} (huw : u ≠ w)
    (hu : u ∈ Ico 1 (2 * m + 3)) (hw : w ∈ Ico 1 (2 * m + 3)) (hu' : quarks x.val u ≠ 0)
    (hw' : quarks x.val w ≠ 0) (hv : v ∈ Ico 1 (2 * m + 3)) (hvu : v ≠ u) (hvw : v ≠ w) :
    quarks x.val v = 0 := by
  rw [quarkNumber, ← add_sum_erase _ _ hu, ← add_sum_erase _ _ (mem_erase.2 ⟨huw.symm, hw⟩),
    ← add_sum_erase _ _ (mem_erase.2 ⟨hvw, mem_erase.2 ⟨hvu, hv⟩⟩)] at h
  omega

omit [NeZero N] in
theorem excess_eq_zero {x : ℕ → Finset (Fin N)} {v : ℕ} (h : quarks x v = 0) : excess x v = 0 := by
  have h1 := quarks_eq_abs x v
  rw [h] at h1
  exact abs_eq_zero.1 (by simpa using h1.symm)

/-- **Two quarks without any flux between the vertices**: one quark is next to each static
charge. -/
theorem eq_broken (hN : 2 ≤ N) (hx : x ∈ sector N m) (h : quarkNumber m x.val = 2)
    (hflux : ∀ v ∈ Ico 2 (2 * m + 3), ∀ r s, count x.val v r = count x.val v s) :
    x = step N m (2 * m + 1) := by
  have h1 : 1 ∈ Ico 1 (2 * m + 3) := mem_Ico.2 (by omega)
  have h2 : 2 * m + 2 ∈ Ico 1 (2 * m + 3) := mem_Ico.2 (by omega)
  have hN' : ¬(N : ℤ) ∣ 1 := fun h3 ↦ by
    have := Int.le_of_dvd one_pos h3
    omega
  -- one quark at the vertex `1`
  have hq1 : quarks x.val 1 ≠ 0 := fun h3 ↦ by
    have h4 := dvd_of_const hx.1 (by omega) (hflux 2 (mem_Ico.2 (by omega)))
    rw [show Ico 1 2 = {1} from rfl, sum_singleton, excess_eq_zero h3, add_zero] at h4
    exact hN' h4
  have hq2 : quarks x.val (2 * m + 2) ≠ 0 := fun h3 ↦ by
    have h4 := dvd_of_const hx.1 (by omega) (hflux (2 * m + 2) (mem_Ico.2 (by omega)))
    have h5 := sum_excess hx
    rw [sum_Ico_succ_top (by omega), excess_eq_zero h3, add_zero] at h5
    rw [h5, add_zero] at h4
    exact hN' h4
  have hrest : ∀ v ∈ Ico 1 (2 * m + 3), v ≠ 1 → v ≠ 2 * m + 2 → quarks x.val v = 0 :=
    fun v hv h3 h4 ↦ quarks_eq_zero h (by omega) h1 h2 hq1 hq2 hv h3 h4
  have hB : ∀ v ∈ Ico 1 (2 * m + 3), v ≠ 1 → v ≠ 2 * m + 2 →
      quarks (step N m (2 * m + 1)).val v = 0 := fun v hv h3 h4 ↦ by
    rw [quarks_step le_rfl (mem_Ico.1 hv).1 (mem_Ico.1 hv).2, ite_eq_right (by omega)]
  -- the strips next to the static charges are fixed by the flux
  have hone : ∀ y ∈ sector N m, quarks y.val 1 ≠ 0 → (∀ r s, count y.val 2 r = count y.val 2 s) →
      y.val 1 = {0}ᶜ := fun y hy hq hc ↦ by
    have h3 : ∀ r, (if r ∈ y.val 1 then (1 : ℤ) else 0) = 1 - (if r = 0 then 1 else 0) +
        (if (0 : Fin N) ∈ y.val 1 then 1 else 0) := fun r ↦ by
      have h4 := hc r 0
      simp only [count, sum_range_succ, range_zero, sum_empty, hy.1, mem_singleton, ite_true,
        zero_add] at h4
      split_ifs at h4 ⊢ <;> simp_all
    have h4 : (0 : Fin N) ∉ y.val 1 := fun h5 ↦ hq (by
      have h6 : y.val 1 = univ := by
        refine eq_univ_of_forall fun r ↦ ?_
        have h7 := h3 r
        by_contra h8
        rw [ite_eq_right h8, ite_eq_left h5] at h7
        split_ifs at h7 <;> omega
      rw [quarks, h6, ite_eq_left rfl, card_univ, Fintype.card_fin, Nat.sub_self])
    ext r
    have h5 := h3 r
    rw [ite_eq_right h4] at h5
    rw [mem_compl, mem_singleton]
    by_cases hr : r = 0
    · simp [hr, h4]
    · rw [ite_eq_right hr] at h5
      simp only [hr, not_false_eq_true, iff_true]
      by_contra h6
      rw [ite_eq_right h6] at h5
      norm_num at h5
  have hlast : ∀ y ∈ sector N m, quarks y.val (2 * m + 2) ≠ 0 →
      (∀ r s, count y.val (2 * m + 2) r = count y.val (2 * m + 2) s) →
      y.val (2 * m + 2) = {0} := fun y hy hq hc ↦ by
    have h3 : ∀ r, count y.val (2 * m + 2) r + (if r ∈ y.val (2 * m + 2) then 1 else 0) +
        (if r = 0 then 0 else 1) = (m + 2 : ℕ) := fun r ↦ by
      have h4 := y.property.last r
      have h5 : count y.val (2 * m + 4) r = count y.val (2 * m + 2) r +
          (if r ∈ y.val (2 * m + 2) then 1 else 0) + if r ∈ y.val (2 * m + 3) then 1 else 0 := by
        rw [count_succ y.val (2 * m + 3), count_succ y.val (2 * m + 2)]
      rw [h5, hy.2] at h4
      rw [← h4]
      by_cases hr : r = 0 <;> simp [hr]
    have h30 := h3 0
    rw [ite_eq_left rfl, add_zero] at h30
    have h4 : (0 : Fin N) ∈ y.val (2 * m + 2) := by
      by_contra h5
      refine hq ?_
      have h6 : y.val (2 * m + 2) = ∅ := by
        refine eq_empty_of_forall_notMem fun r h7 ↦ ?_
        have h8 := h3 r
        rw [ite_eq_left h7, hc r 0] at h8
        rw [ite_eq_right h5] at h30
        split_ifs at h8 <;> omega
      rw [quarks, h6, ite_eq_right (by omega), card_empty]
    ext r
    rw [mem_singleton]
    constructor
    · intro h7
      by_contra hr
      have h8 := h3 r
      rw [ite_eq_left h7, hc r 0, ite_eq_right hr] at h8
      rw [ite_eq_left h4] at h30
      omega
    · rintro rfl
      exact h4
  have hSmem := step_mem (N := N) (m := m) (2 * m + 1)
  have hSflux : ∀ v ∈ Ico 2 (2 * m + 3), ∀ r s, count (step N m (2 * m + 1)).val v r =
      count (step N m (2 * m + 1)).val v s := fun v hv r s ↦ by
    have hv := mem_Ico.1 hv
    have h3 : pathBox (2 * m + 1) v = 0 := by rw [pathBox, ite_eq_right (by omega)]
    rw [coe_step le_rfl, count_pathVal le_rfl (by omega) (by omega),
      count_pathVal le_rfl (by omega) (by omega), h3]
    simp
  refine Subtype.ext (funext fun v ↦ ?_)
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · rw [hx.1, hSmem.1]
  rcases Nat.lt_or_ge v (2 * m + 3) with hv' | hv'
  · have hv2 := mem_Ico.2 ⟨hv, hv'⟩
    by_cases h3 : v = 1
    · subst h3
      rw [hone x hx hq1 (hflux 2 (mem_Ico.2 (by omega))), hone _ hSmem (by
        rw [quarks_step le_rfl le_rfl (by omega), ite_eq_left (by omega)]
        exact one_ne_zero) (hSflux 2 (mem_Ico.2 (by omega)))]
    by_cases h4 : v = 2 * m + 2
    · subst h4
      rw [hlast x hx hq2 (hflux _ (mem_Ico.2 (by omega))), hlast _ hSmem (by
        rw [quarks_step le_rfl (by omega) (by omega), ite_eq_left (by omega)]
        exact one_ne_zero) (hSflux _ (mem_Ico.2 (by omega)))]
    · rw [eq_fill (hrest v hv2 h3 h4), eq_fill (hB v hv2 h3 h4)]
  rcases hv'.eq_or_lt with rfl | hv'
  · rw [hx.2, hSmem.2]
  · rw [x.property.empty v (by omega), (step N m (2 * m + 1)).property.empty v (by omega)]

/-- Two neighbouring quarks leave the flux on all other links. -/
theorem electric_ge_of_pair (hN : 2 ≤ N) (ha : 0 ≤ a) (hx : x ∈ sector N m)
    (h : quarkNumber m x.val = 2) (hp : pairs m x.val ≠ 0) :
    ((2 * m + 1 : ℕ) - 1) * (a * boxEnergy N) ≤ electric m a x.val := by
  obtain ⟨w, hw⟩ := card_ne_zero.1 hp
  obtain ⟨hw, hw1, hw2⟩ := mem_filter.1 hw
  have hw := mem_Ico.1 hw
  have hN' : ¬(N : ℤ) ∣ 1 := fun h3 ↦ by
    have := Int.le_of_dvd one_pos h3
    omega
  have hrest : ∀ v ∈ Ico 1 (2 * m + 3), v ≠ w → v ≠ w + 1 → excess x.val v = 0 :=
    fun v hv h3 h4 ↦ excess_eq_zero (quarks_eq_zero h (by omega : w ≠ w + 1)
      (mem_Ico.2 (by omega)) (mem_Ico.2 (by omega)) hw1 hw2 hv h3 h4)
  -- the deviations to the left of the other links add up to zero
  have hsum : ∀ v ∈ Ico 2 (2 * m + 3), v ≠ w + 1 → ∑ u ∈ Ico 1 v, excess x.val u = 0 :=
    fun v hv hvw ↦ by
      have hv := mem_Ico.1 hv
      rcases Nat.lt_or_ge v (w + 1) with h3 | h3
      · refine sum_eq_zero fun u hu ↦ ?_
        have hu := mem_Ico.1 hu
        exact hrest u (mem_Ico.2 (by omega)) (by omega) (by omega)
      · have h4 := sum_excess hx
        rw [← sum_Ico_consecutive _ (by omega : 1 ≤ v) hv.2.le, sum_eq_zero (s := Ico v _)
          fun u hu ↦ ?_, add_zero] at h4
        · exact h4
        · have hu := mem_Ico.1 hu
          exact hrest u (mem_Ico.2 (by omega)) (by omega) (by omega)
  have h1 : ∀ v ∈ (Ico 2 (2 * m + 3)).erase (w + 1), a * boxEnergy N ≤
      a * linkEnergy N (count x.val v) := fun v hv ↦ by
    obtain ⟨hv1, hv⟩ := mem_erase.1 hv
    refine mul_le_mul_of_nonneg_left (linkEnergy_ge (count_antitone (x.property.anti v)) ?_) ha
    by_contra h3
    push Not at h3
    have h4 := dvd_of_const hx.1 (by have := mem_Ico.1 hv; omega) h3
    rw [hsum v hv hv1, add_zero] at h4
    exact hN' h4
  have h2 := card_nsmul_le_sum _ _ _ h1
  have h3 : w + 1 ∈ Ico 2 (2 * m + 3) := mem_Ico.2 (by omega)
  rw [card_erase_of_mem h3, Nat.card_Ico, nsmul_eq_mul,
    show 2 * m + 3 - 2 - 1 = 2 * m by omega] at h2
  have h4 : (((2 * m + 1 : ℕ) : ℝ) - 1) = (2 * m : ℕ) := by push_cast; ring
  rw [h4]
  refine h2.trans ?_
  rw [electric, ← add_sum_erase _ _ h3]
  have h5 := mul_nonneg ha (linkEnergy_nonneg (count_antitone (x.property.anti (w + 1))))
  linarith

/-- **All chains other than the string and the broken string have a higher energy** near the
resonance `2 M = k a`, `k = 2 m + 1`, `a` the energy of one box, with a part of the energy of the
neighbouring quarks to spare. -/
theorem gap (hN : 2 ≤ N) (hm : 1 ≤ m) {a₀ M : ℝ} (ha : 0 ≤ a) (ha₀ : a * boxEnergy N = a₀)
    (ha' : 0 < a₀) (hres : |(2 * m + 1 : ℕ) * a₀ - 2 * M| ≤ a₀ / 4) (hx : x ∈ sector N m)
    (h0 : x ≠ step N m 0) (h1 : x ≠ step N m (2 * m + 1)) :
    max ((2 * m + 1 : ℕ) * a₀) (2 * M) + a₀ / 2 ≤
      electric m a x.val + M * quarkNumber m x.val - M / 8 * pairs m x.val := by
  obtain ⟨r1, r2⟩ := abs_le.1 hres
  have hk3' : (3 : ℝ) ≤ (2 * m + 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ 2 * m + 1)
  have hka : 3 * a₀ ≤ (2 * m + 1 : ℕ) * a₀ := by gcongr
  have hM : 0 < M := by linarith
  have hE := electric_nonneg ha x
  have hP : (pairs m x.val : ℝ) ≤ quarkNumber m x.val := by exact_mod_cast pairs_le
  have hP' : M / 8 * pairs m x.val ≤ M / 8 * quarkNumber m x.val := by gcongr
  have hmax : max ((2 * m + 1 : ℕ) * a₀) (2 * M) ≤ 2 * M + a₀ / 4 :=
    max_le (by linarith) (by linarith)
  obtain ⟨j, hj⟩ := even_quarkNumber hx
  have hj0 : j ≠ 0 := fun h ↦ h0 (eq_string hx (by omega))
  rcases Nat.lt_or_ge 1 j with h2 | h2
  · have h3 : (4 : ℝ) ≤ quarkNumber m x.val := by exact_mod_cast (by omega)
    nlinarith
  · have h3 : quarkNumber m x.val = 2 := by omega
    rw [h3] at hP' ⊢
    push_cast at hP' ⊢
    by_cases hp : pairs m x.val = 0
    · have h4 : ∃ v ∈ Ico 2 (2 * m + 3), ∃ r s, count x.val v r ≠ count x.val v s := by
        by_contra h5
        push Not at h5
        exact h1 (eq_broken hN hx h3 h5)
      obtain ⟨v, hv, hv'⟩ := h4
      have h5 := electric_ge ha hv hv'
      rw [hp, Nat.cast_zero, mul_zero, sub_zero]
      push_cast at hmax
      linarith
    · have h5 := electric_ge_of_pair hN ha hx h3 hp
      rw [ha₀] at h5
      push_cast at h5 hmax r1 r2 hka
      linarith

/-- Above the resonance the string has the lowest energy. -/
theorem above (hN : 2 ≤ N) (hm : 1 ≤ m) {a₀ M : ℝ} (ha : 0 ≤ a) (ha₀ : a * boxEnergy N = a₀)
    (ha' : 0 < a₀) {Δ : ℝ} (hΔ : 0 < Δ) (hΔa : Δ ≤ a₀ / 4)
    (hM : (2 * m + 1 : ℕ) * a₀ + Δ ≤ 2 * M) (hx : x ∈ sector N m) (h0 : x ≠ step N m 0) :
    (2 * m + 1 : ℕ) * a₀ + Δ ≤
      electric m a x.val + M * quarkNumber m x.val - M / 8 * pairs m x.val := by
  have hk3' : (3 : ℝ) ≤ (2 * m + 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ 2 * m + 1)
  have hka : 3 * a₀ ≤ (2 * m + 1 : ℕ) * a₀ := by gcongr
  have hM0 : 0 < M := by linarith
  have hE := electric_nonneg ha x
  have hP : (pairs m x.val : ℝ) ≤ quarkNumber m x.val := by exact_mod_cast pairs_le
  have hP' : M / 8 * pairs m x.val ≤ M / 8 * quarkNumber m x.val := by gcongr
  obtain ⟨j, hj⟩ := even_quarkNumber hx
  have hj0 : j ≠ 0 := fun h ↦ h0 (eq_string hx (by omega))
  rcases Nat.lt_or_ge 1 j with h2 | h2
  · have h3 : (4 : ℝ) ≤ quarkNumber m x.val := by exact_mod_cast (by omega)
    nlinarith
  · have h3 : quarkNumber m x.val = 2 := by omega
    rw [h3] at hP' ⊢
    push_cast at hP' ⊢
    by_cases hp : pairs m x.val = 0
    · rw [hp, Nat.cast_zero, mul_zero, sub_zero]
      push_cast at hM
      linarith
    · have h5 := electric_ge_of_pair hN ha hx h3 hp
      rw [ha₀] at h5
      push_cast at h5 hM hka
      linarith

end

end

end StripString

end LGT
