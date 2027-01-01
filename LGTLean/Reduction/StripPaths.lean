/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Analysis.Real.Sqrt

/-!
# Chains of Young diagrams and the hops between them

A chain of Young diagrams with at most `N` rows grows by a vertical strip at each vertex: `x v` is
the set of the rows in which the strip `v` has a box (`LGT.StripPaths.IsChain`). A hop moves a box
from the strip `v + 1` to the strip `v` (`LGT.StripPaths.up`). With `d_{rs}` the difference of the
numbers `λ_r - r` of two rows before the strip `v`, the square of its element is

`Π_s (d_{rs} + 1) / d_{rs} · Π_{s'} (d_{rs'} - 1) / d_{rs'}`,

`s` the other rows with a box in the strip `v + 1` only and `s'` those with a box in the strip `v`
only (`LGT.StripPaths.coef`). The factors are nonnegative, since the `d_{rs}` are integers different
from zero. A hop out of the set of the chains of diagrams has the element zero
(`LGT.StripPaths.strictAnti_up`, `LGT.StripPaths.strictAnti_of_up`).

The formula is the one of Young's seminormal form and of the basis of Gelfand and Tsetlin; it is
proved here from the relations that it has to satisfy, and no source was used.

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset

namespace LGT

namespace StripPaths

noncomputable section

/-! ### A sum of partial fractions -/

/-- **A sum of partial fractions**: for different numbers `z_r`,
`Σ_r ε_r Π_{s ≠ r} (z_r - z_s + ε_s) / (z_r - z_s) = Σ_r ε_r`. -/
theorem sum_mul_prod_div {ι : Type*} [DecidableEq ι] (t : Finset ι) {z : ι → ℝ}
    (hz : Set.InjOn z t) (ε : ι → ℝ) :
    ∑ r ∈ t, ε r * ∏ s ∈ t.erase r, (z r - z s + ε s) / (z r - z s) = ∑ r ∈ t, ε r := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp
  open Polynomial in
  set p : ℝ[X] := ∏ s ∈ t, (X - C (z s - ε s)) - ∏ s ∈ t, (X - C (z s)) with hp
  have hdeg : p.degree < #t := by
    have h1 : (∏ s ∈ t, (Polynomial.X - Polynomial.C (z s - ε s))).degree = (#t : WithBot ℕ) := by
      rw [← Lagrange.nodal_eq t fun s ↦ z s - ε s, Lagrange.degree_nodal]
    have h2 : (∏ s ∈ t, (Polynomial.X - Polynomial.C (z s))).degree = (#t : WithBot ℕ) := by
      rw [← Lagrange.nodal_eq t z, Lagrange.degree_nodal]
    rw [← h1]
    refine Polynomial.degree_sub_lt_left (h1.trans h2.symm) ?_ ?_
    · rw [← Lagrange.nodal_eq t fun s ↦ z s - ε s]
      exact Lagrange.nodal_ne_zero
    · rw [← Lagrange.nodal_eq t fun s ↦ z s - ε s, ← Lagrange.nodal_eq t z,
        Lagrange.nodal_monic.leadingCoeff, Lagrange.nodal_monic.leadingCoeff]
  have h3 : p.coeff (#t - 1) = ∑ r ∈ t, ε r := by
    rw [hp, Polynomial.coeff_sub, Polynomial.prod_X_sub_C_coeff_card_pred t _ (card_pos.2 ht),
      Polynomial.prod_X_sub_C_coeff_card_pred t _ (card_pos.2 ht), sum_sub_distrib]
    ring
  rw [← h3, Lagrange.coeff_eq_sum hz hdeg]
  refine sum_congr rfl fun r hr ↦ ?_
  have h4 : p.eval (z r) = ε r * ∏ s ∈ t.erase r, (z r - z s + ε s) := by
    have h5 : ∏ s ∈ t, Polynomial.eval (z r) (Polynomial.X - Polynomial.C (z s)) = 0 :=
      prod_eq_zero hr (by simp)
    rw [hp, Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_prod, h5, sub_zero,
      ← mul_prod_erase t _ hr]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    congr 1
    · ring
    · exact prod_congr rfl fun s _ ↦ by ring
  rw [h4, prod_div_distrib, mul_div_assoc]

/-! ### Chains of diagrams -/

variable {N : ℕ}

/-- The number of the boxes in the row `r` after the first `v` strips. -/
def count (x : ℕ → Finset (Fin N)) (v : ℕ) (r : Fin N) : ℤ :=
  ∑ w ∈ range v, if r ∈ x w then 1 else 0

/-- The length of the row minus its number. -/
def level (x : ℕ → Finset (Fin N)) (v : ℕ) (r : Fin N) : ℤ := count x v r - r

/-- A chain of diagrams with at most `N` rows, given by `n` vertical strips, that ends at the
rectangle with rows of length `k`. -/
structure IsChain (n k : ℕ) (x : ℕ → Finset (Fin N)) : Prop where
  empty : ∀ v, n ≤ v → x v = ∅
  anti : ∀ v, StrictAnti (level x v)
  last : ∀ r, count x n r = k

/-- The box in the row `r` moves from the strip `v + 1` to the strip `v`. -/
def up (x : ℕ → Finset (Fin N)) (v : ℕ) (r : Fin N) : ℕ → Finset (Fin N) :=
  Function.update (Function.update x v (insert r (x v))) (v + 1) ((x (v + 1)).erase r)

/-- The box in the row `r` can move from the strip `v + 1` to the strip `v`, as far as these two
strips are concerned. -/
def CanMove (x : ℕ → Finset (Fin N)) (v : ℕ) (r : Fin N) : Prop := r ∈ x (v + 1) ∧ r ∉ x v

/-- The factor of the row `s` in the square of the element of the hop of a box in the row `r`. -/
def factor (x : ℕ → Finset (Fin N)) (v : ℕ) (r s : Fin N) : ℝ :=
  if s = r then 1 else
    if s ∈ x (v + 1) ∧ s ∉ x v then
      ((level x v r - level x v s : ℤ) + 1) / (level x v r - level x v s : ℤ)
    else if s ∈ x v ∧ s ∉ x (v + 1) then
      ((level x v r - level x v s : ℤ) - 1) / (level x v r - level x v s : ℤ)
    else 1

/-- **The square of the element of the hop** of a box in the row `r` from the strip `v + 1` to the
strip `v`. -/
def coef (x : ℕ → Finset (Fin N)) (v : ℕ) (r : Fin N) : ℝ := ∏ s, factor x v r s

variable {x z : ℕ → Finset (Fin N)} {v w n k : ℕ} {r s : Fin N}

theorem up_self (z : ℕ → Finset (Fin N)) (v : ℕ) (r : Fin N) : up z v r v = insert r (z v) := by
  rw [up, Function.update_of_ne (by omega), Function.update_self]

theorem up_succ (z : ℕ → Finset (Fin N)) (v : ℕ) (r : Fin N) :
    up z v r (v + 1) = (z (v + 1)).erase r := by
  rw [up, Function.update_self]

theorem up_of_ne (h1 : w ≠ v) (h2 : w ≠ v + 1) : up z v r w = z w := by
  rw [up, Function.update_of_ne h2, Function.update_of_ne h1]

theorem count_succ (x : ℕ → Finset (Fin N)) (v : ℕ) (r : Fin N) :
    count x (v + 1) r = count x v r + if r ∈ x v then 1 else 0 := sum_range_succ _ _

theorem level_succ (x : ℕ → Finset (Fin N)) (v : ℕ) (r : Fin N) :
    level x (v + 1) r = level x v r + if r ∈ x v then 1 else 0 := by
  rw [level, level, count_succ]
  ring

theorem count_up (h : CanMove z v r) (w : ℕ) (s : Fin N) :
    count (up z v r) w s = count z w s + if w = v + 1 ∧ s = r then 1 else 0 := by
  have h0 : ∀ w ≤ v, count (up z v r) w s = count z w s := fun w hw ↦
    sum_congr rfl fun u hu ↦ by
      have := mem_range.1 hu
      rw [up_of_ne (by omega) (by omega)]
  have h1 : count (up z v r) (v + 1) s = count z (v + 1) s + if s = r then 1 else 0 := by
    rw [count_succ, count_succ, h0 v le_rfl, up_self]
    by_cases hs : s = r
    · subst hs
      simp [h.2]
    · simp [hs]
  have h2 : ∀ j, count (up z v r) (v + 2 + j) s = count z (v + 2 + j) s := fun j ↦ by
    induction j with
    | zero =>
      rw [add_zero, count_succ, count_succ z, h1, up_succ]
      by_cases hs : s = r
      · subst hs
        simp [h.1]
      · simp [hs]
    | succ j ih => rw [← add_assoc, count_succ, count_succ z, ih, up_of_ne (by omega) (by omega)]
  rcases lt_trichotomy w (v + 1) with hw | rfl | hw
  · rw [h0 w (by omega), ite_eq_right (by omega), add_zero]
  · simp [h1]
  · obtain ⟨j, rfl⟩ : ∃ j, w = v + 2 + j := ⟨w - (v + 2), by omega⟩
    rw [h2, ite_eq_right (by omega), add_zero]

theorem level_up (h : CanMove z v r) (w : ℕ) (s : Fin N) :
    level (up z v r) w s = level z w s + if w = v + 1 ∧ s = r then 1 else 0 := by
  rw [level, level, count_up h]
  ring

theorem level_up_of_ne (h : CanMove z v r) (hw : w ≠ v + 1) (s : Fin N) :
    level (up z v r) w s = level z w s := by
  rw [level_up h, ite_eq_right (by simp [hw]), add_zero]

theorem factor_self (x : ℕ → Finset (Fin N)) (v : ℕ) (r : Fin N) : factor x v r r = 1 :=
  ite_eq_left rfl

theorem factor_nonneg (hx : StrictAnti (level x v)) (r s : Fin N) : 0 ≤ factor x v r s := by
  rcases eq_or_ne s r with h1 | h1
  · rw [factor, ite_eq_left h1]
    exact zero_le_one
  have h2 : level x v r - level x v s ≠ 0 := sub_ne_zero.2 (hx.injective.ne h1.symm)
  rw [factor, ite_eq_right h1]
  generalize level x v r - level x v s = d at h2
  have h3 : (d : ℝ) ≤ -1 ∨ (1 : ℝ) ≤ d := by
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · exact .inl (by exact_mod_cast (by omega : d ≤ -1))
    · exact .inr (by exact_mod_cast (by omega : 1 ≤ d))
  split_ifs
  · rcases h3 with h3 | h3
    · exact div_nonneg_of_nonpos (by linarith) (by linarith)
    · exact div_nonneg (by linarith) (by linarith)
  · rcases h3 with h3 | h3
    · exact div_nonneg_of_nonpos (by linarith) (by linarith)
    · exact div_nonneg (by linarith) (by linarith)
  · exact zero_le_one

theorem coef_nonneg (hx : StrictAnti (level x v)) (r : Fin N) : 0 ≤ coef x v r :=
  prod_nonneg fun s _ ↦ factor_nonneg hx r s

/-! ### Hops out of the diagrams have the element zero -/

/-- **A hop to a chain that is no chain of diagrams has the element zero.** -/
theorem strictAnti_up (h0 : StrictAnti (level z v)) (h1 : StrictAnti (level z (v + 1)))
    (h2 : StrictAnti (level z (v + 2))) (h : CanMove z v r) (hc : coef z v r ≠ 0) :
    ∀ w, StrictAnti (level z w) → StrictAnti (level (up z v r) w) := by
  intro w hw
  rcases eq_or_ne w (v + 1) with rfl | hw'
  swap
  · rwa [show level (up z v r) w = level z w from funext fun s ↦ level_up_of_ne h hw' s]
  intro a b hab
  have ha := h1 hab
  rw [level_up h, level_up h]
  by_cases hb : b = r
  · subst hb
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right fun h' ↦ hab.ne h'.2, add_zero]
    refine lt_of_le_of_ne ha fun h3 ↦ hc (prod_eq_zero (mem_univ a) ?_)
    have h4 := h0 hab
    have h5 := h2 hab
    rw [level_succ, level_succ z v a, ite_eq_right h.2] at h3
    rw [level_succ, level_succ z (v + 1), level_succ z v, level_succ z v, ite_eq_right h.2,
      ite_eq_left h.1] at h5
    have h6 : a ∉ z v := fun h6 ↦ by
      rw [ite_eq_left h6] at h3
      omega
    rw [ite_eq_right h6] at h3 h5
    have h7 : a ∈ z (v + 1) := by
      by_contra h7
      rw [ite_eq_right h7] at h5
      omega
    rw [factor, ite_eq_right hab.ne, ite_eq_left ⟨h7, h6⟩,
      show level z v b - level z v a = -1 by omega]
    simp
  · rw [ite_eq_right fun h' ↦ hb h'.2, add_zero]
    split_ifs <;> omega

/-- **A hop from a chain that is no chain of diagrams has the element zero.** -/
theorem strictAnti_of_up (h0 : StrictAnti (level z v)) (h2 : StrictAnti (level z (v + 2)))
    (h : CanMove z v r) (h1 : StrictAnti (level (up z v r) (v + 1))) (hc : coef z v r ≠ 0) :
    StrictAnti (level z (v + 1)) := by
  intro a b hab
  have ha := h1 hab
  rw [level_up h, level_up h] at ha
  by_cases hb : a = r
  · subst hb
    rw [ite_eq_right (c := _ ∧ b = a) fun h' ↦ hab.ne' h'.2, ite_eq_left ⟨rfl, rfl⟩, add_zero] at ha
    refine lt_of_le_of_ne (by omega) fun h3 ↦ hc (prod_eq_zero (mem_univ b) ?_)
    have h4 := h0 hab
    have h5 := h2 hab
    rw [level_succ, level_succ z v a, ite_eq_right h.2] at h3
    rw [level_succ, level_succ z (v + 1), level_succ z v, level_succ z v, ite_eq_right h.2,
      ite_eq_left h.1] at h5
    have h6 : b ∈ z v := by
      by_contra h6
      rw [ite_eq_right h6] at h3
      omega
    rw [ite_eq_left h6] at h3 h5
    have h7 : b ∉ z (v + 1) := fun h7 ↦ by
      rw [ite_eq_left h7] at h5
      omega
    rw [factor, ite_eq_right hab.ne', ite_eq_right (by simp [h7]), ite_eq_left ⟨h6, h7⟩,
      show level z v a - level z v b = 1 by omega]
    simp
  · rw [ite_eq_right (c := _ ∧ a = r) fun h' ↦ hb h'.2, add_zero] at ha
    split_ifs at ha <;> omega

/-! ### The relations of the hops -/

theorem CanMove.ne_of_succ (h : CanMove z v r) (h' : CanMove z (v + 1) s) : r ≠ s := by
  rintro rfl
  exact h'.2 h.1

/-- A product over the rows of which all but two factors agree. -/
theorem prod_eq_prod_of_pair {f g : Fin N → ℝ} (hrs : r ≠ s)
    (h : ∀ a, a ≠ r → a ≠ s → f a = g a) (h' : f r * f s = g r * g s) : ∏ a, f a = ∏ a, g a := by
  rw [← mul_prod_erase _ f (mem_univ r), ← mul_prod_erase _ g (mem_univ r),
    ← mul_prod_erase _ f (mem_erase.2 ⟨hrs.symm, mem_univ s⟩),
    ← mul_prod_erase _ g (mem_erase.2 ⟨hrs.symm, mem_univ s⟩), ← mul_assoc, ← mul_assoc, h']
  congr 1
  refine prod_congr rfl fun a ha ↦ ?_
  simp only [mem_erase] at ha
  exact h a ha.2.1 ha.1

/-- Two hops at the same link. -/
theorem coef_mul_coef_same (h0 : StrictAnti (level z v)) (hrs : r ≠ s) (h : CanMove z v r)
    (h' : CanMove z v s) :
    coef z v r * coef z v s = coef (up z v s) v r * coef (up z v r) v s := by
  rw [coef, coef, coef, coef, ← prod_mul_distrib, ← prod_mul_distrib]
  have hl : ∀ {r}, CanMove z v r → ∀ a, level (up z v r) v a = level z v a := fun h ↦
    level_up_of_ne h (by omega)
  refine prod_eq_prod_of_pair hrs (fun a har has ↦ ?_) ?_
  · simp only [factor, hl h, hl h', up_self, up_succ, mem_insert, mem_erase, har, has, false_or,
      ne_eq, not_false_eq_true, true_and]
  · have hd : level z v r - level z v s ≠ 0 := sub_ne_zero.2 (h0.injective.ne hrs)
    have hd' : ((level z v r - level z v s : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 hd
    have hd2 : ((level z v s - level z v r : ℤ) : ℝ) = -((level z v r - level z v s : ℤ) : ℝ) := by
      push_cast
      ring
    simp only [factor_self, one_mul, mul_one]
    simp only [factor, hl h, hl h', up_self, up_succ, mem_insert, mem_erase, hrs, hrs.symm, h.1,
      h.2, h'.1, h'.2, hd2, ite_true, ite_false, ne_eq, not_true_eq_false, not_false_eq_true,
      and_true, or_false, and_self]
    field_simp
    ring

/-- Two hops at neighbouring links. -/
theorem coef_mul_coef_succ (h : CanMove z v r) (h' : CanMove z (v + 1) s)
    (h0 : StrictAnti (level z v)) (h1 : StrictAnti (level z (v + 1)))
    (h1' : StrictAnti (level (up z v r) (v + 1))) :
    coef z v r * coef z (v + 1) s =
      coef (up z (v + 1) s) v r * coef (up z v r) (v + 1) s := by
  have hrs := h.ne_of_succ h'
  rw [coef, coef, coef, coef, ← prod_mul_distrib, ← prod_mul_distrib]
  have hl : ∀ a, level (up z (v + 1) s) v a = level z v a := level_up_of_ne h' (by omega)
  have e1 : up z (v + 1) s v = z v := up_of_ne (by omega) (by omega)
  have e2 : up z v r (v + 2) = z (v + 2) := up_of_ne (by omega) (by omega)
  refine prod_eq_prod_of_pair hrs (fun a har has ↦ ?_) ?_
  · simp only [factor, hl, level_up h, e1, e2, up_self, up_succ, mem_insert, mem_erase, har, has,
      hrs.symm, false_or, ne_eq, not_false_eq_true, true_and, and_false, ite_false, add_zero]
  · have hd := h0.injective.ne hrs
    have hd1 := h1.injective.ne hrs
    have hd2 := h1'.injective.ne hrs
    have e3 : level z (v + 1) r = level z v r := by
      rw [level_succ, ite_eq_right h.2, add_zero]
    have e4 := level_succ z v s
    rw [level_up h, level_up h, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by simp [hrs.symm]),
      add_zero] at hd2
    simp only [factor_self, one_mul, mul_one]
    simp only [factor, hl, level_up h, e1, e2, up_self, up_succ, mem_insert, mem_erase, hrs,
      hrs.symm, h.1, h'.2, ite_true, ite_false, ne_eq, not_true_eq_false, not_false_eq_true,
      and_true, true_and, and_false, false_and, or_false, and_self, add_zero, e3, e4]
      at hd hd1 hd2 ⊢
    generalize level z v r = p at *
    generalize level z v s = q at *
    by_cases hs : s ∈ z v
    · have k1 : ((p - q : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 hd)
      simp only [hs, ite_true] at hd1 hd2 ⊢
      have k2 : ((q + 1 - p : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 (Ne.symm hd1))
      have k3 : ((q + 1 - (p + 1) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 (Ne.symm hd2))
      push_cast at k1 k2 k3 ⊢
      rw [add_sub_add_right_eq_sub] at k3 ⊢
      by_cases h3 : r ∈ z (v + 2)
      · simp [h3]
        field_simp
        ring
      · simp [h3]
        field_simp
        ring
    · have k1 : ((p - q : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 hd)
      simp only [hs, ite_false, add_zero] at hd1 hd2 ⊢
      have k2 : ((q - p : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 (Ne.symm hd1))
      have k3 : ((q - (p + 1) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 (Ne.symm hd2))
      push_cast at k1 k2 k3 ⊢
      by_cases h3 : r ∈ z (v + 2)
      · simp [h3]
        field_simp
        ring
      · simp [h3]
        field_simp
        ring

/-- Two hops at distant links. -/
theorem coef_mul_coef_of_lt (h : CanMove z v r) (h' : CanMove z w s) (hvw : v + 2 ≤ w) :
    coef z v r * coef z w s = coef (up z w s) v r * coef (up z v r) w s := by
  simp only [coef, factor, level_up_of_ne h' (by omega : v ≠ w + 1),
    level_up_of_ne h (by omega : w ≠ v + 1), up_of_ne (by omega : v ≠ w) (by omega : v ≠ w + 1),
    up_of_ne (by omega : v + 1 ≠ w) (by omega : v + 1 ≠ w + 1),
    up_of_ne (by omega : w ≠ v) (by omega : w ≠ v + 1),
    up_of_ne (by omega : w + 1 ≠ v) (by omega : w + 1 ≠ v + 1)]

/-! ### The inverse of a hop -/

/-- The box in the row `r` moves from the strip `v` to the strip `v + 1`. -/
def down (x : ℕ → Finset (Fin N)) (v : ℕ) (r : Fin N) : ℕ → Finset (Fin N) :=
  Function.update (Function.update x v ((x v).erase r)) (v + 1) (insert r (x (v + 1)))

theorem down_self (x : ℕ → Finset (Fin N)) (v : ℕ) (r : Fin N) :
    down x v r v = (x v).erase r := by
  rw [down, Function.update_of_ne (by omega), Function.update_self]

theorem down_succ (x : ℕ → Finset (Fin N)) (v : ℕ) (r : Fin N) :
    down x v r (v + 1) = insert r (x (v + 1)) := by
  rw [down, Function.update_self]

theorem down_of_ne (h1 : w ≠ v) (h2 : w ≠ v + 1) : down x v r w = x w := by
  rw [down, Function.update_of_ne h2, Function.update_of_ne h1]

/-- The box in the row `r` can move from the strip `v` to the strip `v + 1`. -/
def CanReturn (x : ℕ → Finset (Fin N)) (v : ℕ) (r : Fin N) : Prop := r ∈ x v ∧ r ∉ x (v + 1)

theorem CanMove.up (_ : CanMove z v r) : CanReturn (up z v r) v r := by
  rw [CanReturn, up_self, up_succ]
  exact ⟨mem_insert_self _ _, notMem_erase _ _⟩

theorem CanReturn.down (_ : CanReturn x v r) : CanMove (down x v r) v r := by
  rw [CanMove, down_self, down_succ]
  exact ⟨mem_insert_self _ _, notMem_erase _ _⟩

theorem down_up (h : CanMove z v r) : down (up z v r) v r = z := by
  funext w
  by_cases h1 : w = v
  · subst h1
    rw [down_self, up_self, erase_insert h.2]
  by_cases h2 : w = v + 1
  · subst h2
    rw [down_succ, up_succ, insert_erase h.1]
  · rw [down_of_ne h1 h2, up_of_ne h1 h2]

theorem up_down (h : CanReturn x v r) : up (down x v r) v r = x := by
  funext w
  by_cases h1 : w = v
  · subst h1
    rw [up_self, down_self, insert_erase h.1]
  by_cases h2 : w = v + 1
  · subst h2
    rw [up_succ, down_succ, erase_insert h.2]
  · rw [up_of_ne h1 h2, down_of_ne h1 h2]

/-! ### Two hops -/

theorem mem_up {a : Fin N} (h : CanMove z v r) :
    a ∈ up z v r w ↔ (a ∈ z w ∧ ¬(w = v + 1 ∧ a = r)) ∨ (w = v ∧ a = r) := by
  by_cases h1 : w = v
  · subst h1
    rw [up_self, mem_insert]
    have : ¬w = w + 1 := by omega
    tauto
  by_cases h2 : w = v + 1
  · subst h2
    rw [up_succ, mem_erase]
    tauto
  · rw [up_of_ne h1 h2]
    tauto

private theorem exchange {A P Q R S : Prop} (h : ¬(R ∧ P)) (h' : ¬(S ∧ Q)) :
    (((A ∧ ¬P) ∨ S) ∧ ¬Q) ∨ R ↔ (((A ∧ ¬Q) ∨ R) ∧ ¬P) ∨ S := by
  tauto

/-- Two different hops can be done in both orders. -/
theorem up_up (h : CanMove z v r) (h' : CanMove z w s) (hne : v ≠ w ∨ r ≠ s) :
    CanMove (up z w s) v r ∧ up (up z w s) v r = up (up z v r) w s := by
  have hr : ∀ {v w : ℕ} {r s : Fin N}, CanMove z v r → CanMove z w s → v ≠ w ∨ r ≠ s →
      CanMove (up z w s) v r := fun {v w r s} h h' hne ↦ by
    refine ⟨(mem_up h').2 (.inl ⟨h.1, fun h1 ↦ ?_⟩), fun h1 ↦ ?_⟩
    · rcases hne with h2 | h2
      · exact h2 (by omega)
      · exact h2 h1.2
    · rcases (mem_up h').1 h1 with h2 | h2
      · exact h.2 h2.1
      · rcases hne with h3 | h3
        · exact h3 h2.1
        · exact h3 h2.2
  have h1 := hr h h' hne
  have h2 := hr h' h (hne.imp Ne.symm Ne.symm)
  refine ⟨h1, funext fun u ↦ Finset.ext fun a ↦ ?_⟩
  rw [mem_up h1, mem_up h2, mem_up h, mem_up h']
  refine exchange (fun ⟨⟨g1, g2⟩, g3, g4⟩ ↦ ?_) fun ⟨⟨g1, g2⟩, g3, g4⟩ ↦ ?_
  · subst g1 g2 g4
    exact h.2 (g3 ▸ h'.1)
  · subst g1 g2 g4
    exact h'.2 (g3 ▸ h.1)

theorem mem_down {a : Fin N} (h : CanReturn x v r) :
    a ∈ down x v r w ↔ (a ∈ x w ∧ ¬(w = v ∧ a = r)) ∨ (w = v + 1 ∧ a = r) := by
  by_cases h1 : w = v
  · subst h1
    rw [down_self, mem_erase]
    have : ¬w = w + 1 := by omega
    tauto
  by_cases h2 : w = v + 1
  · subst h2
    rw [down_succ, mem_insert]
    tauto
  · rw [down_of_ne h1 h2]
    tauto

/-- Two chains with a common image under two different hops have a common origin. -/
theorem exists_common_origin {y : ℕ → Finset (Fin N)} (h : CanMove x v r) (h' : CanMove y w s)
    (hne : v ≠ w ∨ r ≠ s) (hxy : up x v r = up y w s) :
    ∃ z, CanMove z v r ∧ CanMove z w s ∧ up z w s = x ∧ up z v r = y := by
  set t := up x v r with ht
  have hr : CanReturn t v r := h.up
  have hs : CanReturn t w s := hxy ▸ h'.up
  have key : ∀ {v w : ℕ} {r s : Fin N}, CanReturn t v r → CanReturn t w s → v ≠ w ∨ r ≠ s →
      CanReturn (down t w s) v r := fun {v w r s} h h' hne ↦ by
    refine ⟨(mem_down h').2 (.inl ⟨h.1, fun h1 ↦ ?_⟩), fun h1 ↦ ?_⟩
    · rcases hne with h2 | h2
      · exact h2 h1.1
      · exact h2 h1.2
    · rcases (mem_down h').1 h1 with h2 | h2
      · exact h.2 h2.1
      · rcases hne with h3 | h3
        · exact h3 (by omega)
        · exact h3 h2.2
  have h1 := key hr hs hne
  have h2 := key hs hr (hne.imp Ne.symm Ne.symm)
  have h3 : down (down t w s) v r = down (down t v r) w s := by
    refine funext fun u ↦ Finset.ext fun a ↦ ?_
    rw [mem_down h1, mem_down h2, mem_down hr, mem_down hs]
    refine exchange (fun ⟨⟨g1, g2⟩, g3, g4⟩ ↦ ?_) fun ⟨⟨g1, g2⟩, g3, g4⟩ ↦ ?_
    · subst g2 g4
      exact hr.2 (g1 ▸ g3 ▸ hs.1)
    · subst g2 g4
      exact hs.2 (g1 ▸ g3 ▸ hr.1)
  have hx : down t v r = x := by rw [ht, down_up h]
  have hy : down t w s = y := by rw [hxy, down_up h']
  refine ⟨down (down t w s) v r, h1.down, h3 ▸ h2.down, ?_, ?_⟩
  · rw [h3, up_down h2, hx]
  · rw [up_down h1, hy]

end

end StripPaths

end LGT
