/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.StripHops
import Mathlib.Analysis.Complex.Basic

/-!
# The functions on chains of Young diagrams that the hops annihilate

A function on the chains that the hops between the first `v` strips annihilate vanishes on all
chains of which these strips do not decrease (`LGT.StripPaths.nested_of_ne_zero`). Decreasing strips
are the columns of the diagram after them, so they are determined by it
(`LGT.StripPaths.Nested.eq_of_count`). For all strips only one chain is left, the one with the full
columns first (`LGT.StripPaths.eq_topChain`).

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset

namespace LGT

namespace StripPaths

noncomputable section

variable {N n k : ℕ} {x y : ℕ → Finset (Fin N)} {v w : ℕ} {r s : Fin N}

/-- The rows of a diagram do not increase. -/
theorem count_antitone (hx : StrictAnti (level x v)) : Antitone (count x v) := by
  have key : ∀ (j : ℕ) (a b : Fin N), (b : ℕ) = a + j → count x v b ≤ count x v a := fun j ↦ by
    induction j with
    | zero => exact fun a b h ↦ by rw [Fin.ext (h.trans (add_zero _))]
    | succ j ih =>
      intro a b h
      have hlt := b.is_lt
      obtain ⟨c, hc⟩ : ∃ c : Fin N, (c : ℕ) = a + j := ⟨⟨a + j, by omega⟩, rfl⟩
      have h1 := ih a c hc
      have h2 : level x v b < level x v c := hx (Fin.lt_def.2 (by omega))
      rw [level, level] at h2
      omega
  exact fun a b hab ↦ key (b - a) a b (by have := Fin.le_def.1 hab; omega)

/-- The first `v` strips decrease: they are the columns of the diagram after them. -/
def Nested (v : ℕ) (x : ℕ → Finset (Fin N)) : Prop := ∀ w, w + 1 < v → x (w + 1) ⊆ x w

theorem count_le (x : ℕ → Finset (Fin N)) (v : ℕ) (r : Fin N) : count x v r ≤ v := by
  refine (sum_le_sum fun w _ ↦ ?_).trans (le_of_eq (sum_const (1 : ℤ))) |>.trans (by simp)
  split_ifs <;> omega

theorem Nested.subset (h : Nested v x) {w u : ℕ} (hwu : w ≤ u) (hu : u < v) : x u ⊆ x w := by
  induction u, hwu using Nat.le_induction with
  | base => exact subset_rfl
  | succ u _ ih => exact (h u hu).trans (ih (by omega))

/-- **The strips are determined by the diagram after them** if they decrease. -/
theorem Nested.mem_iff (h : Nested v x) (hw : w < v) (r : Fin N) :
    r ∈ x w ↔ (w : ℤ) < count x v r := by
  induction v with
  | zero => omega
  | succ v ih =>
    have h1 : Nested v x := fun u hu ↦ h u (by omega)
    rw [count_succ]
    by_cases hr : r ∈ x v
    · have h2 : count x v r = v := by
        rw [count, sum_congr rfl fun u hu ↦ ite_eq_left (h.subset
          (mem_range.1 hu).le (Nat.lt_succ_self v) hr)]
        simp
      rw [ite_eq_left hr, h2]
      exact ⟨fun _ ↦ by omega, fun _ ↦ h.subset (by omega) (Nat.lt_succ_self v) hr⟩
    · rw [ite_eq_right hr, add_zero]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hw with h2 | rfl
      · exact ih h1 h2
      · exact ⟨fun h3 ↦ absurd h3 hr, fun h3 ↦ absurd (count_le x w r) (not_le.2 h3)⟩

/-- A strip of a decreasing family contains with a row all rows above it. -/
theorem Nested.isLower (h : Nested v x) (hx : StrictAnti (level x v)) (hw : w < v) (hs : s ∈ x w)
    (hrs : r ≤ s) : r ∈ x w :=
  (h.mem_iff hw r).2 (((h.mem_iff hw s).1 hs).trans_le (count_antitone hx hrs))

/-- Decreasing families with the same diagram after them agree. -/
theorem Nested.eq_of_count (h : Nested v x) (h' : Nested v y) (hc : count x v = count y v)
    (hw : w < v) : x w = y w :=
  Finset.ext fun r ↦ by rw [h.mem_iff hw, h'.mem_iff hw, hc]

/-- No box can move between the decreasing strips. -/
theorem Nested.not_canMove (h : Nested v x) (hw : w + 1 < v) : ¬CanMove x w r := fun h1 ↦
  h1.2 (h w hw h1.1)

/-- **A box can always move to the left**: the hop of the first row that is in the strip `v + 1` and
not in the strip `v` has an element different from zero. -/
theorem coef_ne_zero_of_min (hx : StrictAnti (level x v)) (hx' : StrictAnti (level x (v + 1)))
    (h : CanMove x v r) (hmin : ∀ s, CanMove x v s → r ≤ s) : coef x v r ≠ 0 := by
  refine prod_ne_zero_iff.2 fun s _ ↦ ?_
  by_cases hsr : s = r
  · rw [hsr, factor_self]
    exact one_ne_zero
  have h1 : level x v r - level x v s ≠ 0 := sub_ne_zero.2 (hx.injective.ne (Ne.symm hsr))
  rw [factor, ite_eq_right hsr]
  split_ifs with h2 h3
  · have h4 := hx (lt_of_le_of_ne (hmin s h2) (Ne.symm hsr))
    refine div_ne_zero ?_ (Int.cast_ne_zero.2 h1)
    have h5 : level x v r - level x v s + 1 ≠ 0 := by omega
    exact_mod_cast h5
  · have h4 := hx'.injective.ne hsr
    rw [level_succ, level_succ x v r, ite_eq_left h3.1, ite_eq_right h.2, add_zero] at h4
    refine div_ne_zero ?_ (Int.cast_ne_zero.2 h1)
    have h6 : level x v r - level x v s - 1 ≠ 0 := by omega
    exact_mod_cast h6
  · exact one_ne_zero

/-- **The functions that the hops annihilate**: if the hops between the first `v` strips annihilate
`f`, then `f` vanishes on all chains of which the first `v` strips do not decrease. -/
theorem nested_of_ne_zero (hv : v ≤ n) {f : Chain N n k → ℂ}
    (hf : ∀ w, w + 1 < v → ∀ y, ∑ x, (hopMatrix N n k w y x : ℂ) * f x = 0) {x : Chain N n k}
    (hx : f x ≠ 0) : Nested v x.val := by
  induction v generalizing x with
  | zero => exact fun w hw ↦ by omega
  | succ v ih =>
    rcases v with _ | u
    · exact fun w hw ↦ by omega
    have ih' : ∀ {x : Chain N n k}, f x ≠ 0 → Nested (u + 1) x.val :=
      ih (by omega) fun w hw ↦ hf w (by omega)
    intro w hw
    rcases Nat.lt_or_ge (w + 1) (u + 1) with h1 | h1
    · exact ih' hx w h1
    obtain rfl : w = u := by omega
    by_contra hsub
    have hlow : ∀ {x : Chain N n k}, f x ≠ 0 → ∀ r s, s ∈ x.val w → r ≤ s → r ∈ x.val w :=
      fun {x} hx r s hs hrs ↦ (ih' hx).isLower (x.property.anti _) (Nat.lt_succ_self w) hs hrs
    obtain ⟨r₀, hr₀⟩ := not_subset.1 hsub
    have hne : (univ.filter fun r ↦ r ∈ x.val (w + 1) ∧ r ∉ x.val w).Nonempty :=
      ⟨r₀, by simpa using hr₀⟩
    obtain ⟨r, hr, hmin⟩ := exists_min_image _ id hne
    have hr : CanMove x.val w r := (mem_filter.1 hr).2
    have hc := coef_ne_zero_of_min (x.property.anti w) (x.property.anti _) hr fun s hs ↦
      hmin s (mem_filter.2 ⟨mem_univ s, hs⟩)
    have hY := x.property.up hr (by omega) hc
    have h2 := hf w hw ⟨_, hY⟩
    rw [sum_eq_single x] at h2
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · have h4 : 0 < hopMatrix N n k w ⟨_, hY⟩ x := by
          rw [hopMatrix, Matrix.of_apply]
          refine lt_of_lt_of_le ?_ (single_le_sum (f := fun r ↦ rowHop n k w r ⟨_, hY⟩ x)
            (fun s _ ↦ rowHop_nonneg w s _ x) (mem_univ r))
          rw [rowHop_of_up hr rfl]
          exact Real.sqrt_pos.2 (lt_of_le_of_ne (coef_nonneg (x.property.anti w) r) (Ne.symm hc))
        exact h4.ne' (Complex.ofReal_eq_zero.1 h3)
      · exact hx h3
    · intro x' _ hx'
      by_contra h3
      have hfx' := right_ne_zero_of_mul h3
      have h4 : hopMatrix N n k w ⟨_, hY⟩ x' ≠ 0 :=
        Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul h3)
      rw [hopMatrix, Matrix.of_apply] at h4
      obtain ⟨s, -, hs⟩ := exists_ne_zero_of_sum_ne_zero h4
      obtain ⟨k1, k2⟩ := rowHop_ne_zero hs
      change up x.val w r = up x'.val w s at k2
      have hsr : s = r := by
        by_contra hsr
        have k3 := congrFun k2 w
        rw [up_self, up_self] at k3
        have k4 : r ∈ x'.val w := (mem_insert.1 (k3 ▸ mem_insert_self r _)).resolve_left
          (Ne.symm hsr)
        have k5 : s ∈ x.val w := (mem_insert.1 (k3.symm ▸ mem_insert_self s _)).resolve_left hsr
        rcases le_total r s with h5 | h5
        · exact hr.2 (hlow hx r s k5 h5)
        · exact k1.2 (hlow hfx' s r k4 h5)
      subst hsr
      exact hx' (Subtype.ext (by rw [← down_up k1, ← k2, down_up hr]))
    · exact fun h3 ↦ absurd (mem_univ _) h3

/-- The chain with the full columns first. -/
def topChain (N k : ℕ) (w : ℕ) : Finset (Fin N) := if w < k then univ else ∅

theorem count_topChain (v : ℕ) (r : Fin N) : count (topChain N k) v r = min v k := by
  induction v with
  | zero => simp [count]
  | succ v ih =>
    rw [count_succ, ih, topChain]
    split_ifs with h1 h2 h2
    · push_cast
      omega
    · exact absurd (mem_univ r) h2
    · exact absurd h2 (notMem_empty r)
    · push_cast
      omega

theorem isChain_topChain (hk : k ≤ n) : IsChain n k (topChain N k) where
  empty v hv := ite_eq_right (by omega)
  anti v a b hab := by
    have := Fin.lt_def.1 hab
    rw [level, level, count_topChain, count_topChain]
    omega
  last r := by rw [count_topChain, min_eq_right (by exact_mod_cast hk)]

theorem nested_topChain (v : ℕ) : Nested v (topChain N k) := fun w _ ↦ by
  rw [topChain, topChain]
  split_ifs with h1 h2
  · exact subset_rfl
  · omega
  · exact empty_subset _
  · exact subset_rfl

/-- **The only chain with decreasing strips is the one with the full columns first.** -/
theorem eq_topChain (hk : k ≤ n) (hx : IsChain n k x) (h : Nested n x) : x = topChain N k := by
  funext w
  rcases Nat.lt_or_ge w n with hw | hw
  · exact h.eq_of_count (nested_topChain n) (funext fun r ↦ by
      rw [hx.last, (isChain_topChain hk).last]) hw
  · rw [hx.empty w hw, (isChain_topChain hk).empty w hw]

end

end StripPaths

end LGT
