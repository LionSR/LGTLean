/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.StripPaths

/-!
# The commutators of the hops on chains of Young diagrams

The hop `T_v` moves one box from the strip `v + 1` to the strip `v` of a chain of diagrams
(`LGT.StripPaths.hopMatrix`); its element is the square root of the product
`LGT.StripPaths.coef`. With the numbers `n_v` of the boxes in the strips

`[T_v, T_w†] = δ_{vw} (n_v - n_{v+1})`

(`LGT.StripPaths.hopMatrix_commutator`). For two different boxes the two orders of the hops have the
same product of elements (`LGT.StripPaths.coef_mul_coef`); for the same box the squares of the
elements add up by the sum of partial fractions `LGT.StripPaths.sum_mul_prod_div`.

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset

namespace LGT

namespace StripPaths

noncomputable section

variable {N n k : ℕ} {x y z : ℕ → Finset (Fin N)} {v w : ℕ} {r s : Fin N}

variable (N n k) in
/-- The chains of diagrams, as a type. -/
abbrev Chain : Type := {x : ℕ → Finset (Fin N) // IsChain n k x}

instance : Finite (Chain N n k) :=
  Finite.of_injective (fun (x : Chain N n k) (i : Fin n) ↦ x.val i) fun x y h ↦ by
    refine Subtype.ext (funext fun v ↦ ?_)
    rcases lt_or_ge v n with hv | hv
    · exact congrFun h ⟨v, hv⟩
    · rw [x.property.empty v hv, y.property.empty v hv]

instance : Fintype (Chain N n k) := Fintype.ofFinite _

/-! ### Which images are chains -/

theorem IsChain.up (hx : IsChain n k x) (h : CanMove x v r) (hv : v + 1 < n)
    (hc : coef x v r ≠ 0) : IsChain n k (up x v r) where
  empty w hw := by rw [up_of_ne (by omega) (by omega), hx.empty w hw]
  anti w := strictAnti_up (hx.anti _) (hx.anti _) (hx.anti _) h hc w (hx.anti w)
  last s := by rw [count_up h, ite_eq_right (by omega), add_zero, hx.last]

theorem isChain_of_up (hy : IsChain n k (StripPaths.up x v r)) (h : CanMove x v r) (hv : v + 1 < n)
    (hc : coef x v r ≠ 0) : IsChain n k x := by
  have hl : ∀ w, w ≠ v + 1 → StrictAnti (level x w) := fun w hw ↦ by
    have h1 := hy.anti w
    rwa [show level (StripPaths.up x v r) w = level x w from funext fun s ↦
      level_up_of_ne h hw s] at h1
  refine ⟨fun w hw ↦ ?_, fun w ↦ ?_, fun s ↦ ?_⟩
  · have h1 := hy.empty w hw
    rwa [up_of_ne (by omega) (by omega)] at h1
  · rcases eq_or_ne w (v + 1) with rfl | hw
    · exact strictAnti_of_up (hl v (by omega)) (hl (v + 2) (by omega)) h (hy.anti _) hc
    · exact hl w hw
  · have h1 := hy.last s
    rwa [count_up h, ite_eq_right (by omega), add_zero] at h1

/-- The levels of the origin of a hop, except at the changed diagram. -/
theorem strictAnti_level_of_up (hy : IsChain n k (StripPaths.up x v r)) (h : CanMove x v r)
    (hw : w ≠ v + 1) : StrictAnti (level x w) := by
  have h1 := hy.anti w
  rwa [show level (StripPaths.up x v r) w = level x w from funext fun s ↦
    level_up_of_ne h hw s] at h1

theorem coef_nonneg_of_up (hy : IsChain n k (StripPaths.up x v r)) (h : CanMove x v r) :
    0 ≤ coef x v r :=
  coef_nonneg (strictAnti_level_of_up hy h (by omega)) r

/-- **The relation of the two orders of two different hops.** -/
theorem coef_mul_coef (hx : IsChain n k (StripPaths.up z w s))
    (hy : IsChain n k (StripPaths.up z v r)) (h : CanMove z v r) (h' : CanMove z w s)
    (hne : v ≠ w ∨ r ≠ s) :
    coef z v r * coef z w s =
      coef (StripPaths.up z w s) v r * coef (StripPaths.up z v r) w s := by
  have key : ∀ {v w : ℕ} {r s : Fin N}, IsChain n k (StripPaths.up z w s) →
      IsChain n k (StripPaths.up z v r) → CanMove z v r → CanMove z w s → v < w →
      coef z v r * coef z w s =
        coef (StripPaths.up z w s) v r * coef (StripPaths.up z v r) w s :=
    fun {v w r s} hx hy h h' hvw ↦ by
      rcases Nat.lt_or_ge (v + 1) w with h1 | h1
      · exact coef_mul_coef_of_lt h h' h1
      · obtain rfl : w = v + 1 := by omega
        exact coef_mul_coef_succ h h' (strictAnti_level_of_up hy h (by omega))
          (strictAnti_level_of_up hx h' (by omega)) (hy.anti _)
  rcases lt_trichotomy v w with h1 | rfl | h1
  · exact key hx hy h h' h1
  · exact coef_mul_coef_same (strictAnti_level_of_up hy h (by omega))
      (hne.resolve_left fun h ↦ h rfl) h h'
  · rw [mul_comm, mul_comm (coef (StripPaths.up z w s) v r)]
    exact key hy hx h' h h1

/-! ### The matrices of the hops -/

open Classical in
/-- The element of the hop of the box in the row `r` from the strip `v + 1` to the strip `v`. -/
def rowHop (n k v : ℕ) (r : Fin N) (y x : Chain N n k) : ℝ :=
  if CanMove x.val v r ∧ y.val = up x.val v r then √(coef x.val v r) else 0

/-- **The hop from the vertex `v + 1` to the vertex `v`** on the chains of diagrams. -/
def hopMatrix (N n k v : ℕ) : Matrix (Chain N n k) (Chain N n k) ℝ :=
  Matrix.of fun y x ↦ ∑ r, rowHop n k v r y x

theorem rowHop_nonneg (v : ℕ) (r : Fin N) (y x : Chain N n k) : 0 ≤ rowHop n k v r y x := by
  rw [rowHop]
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

theorem rowHop_of_up {x y : Chain N n k} (h : CanMove x.val v r) (hy : y.val = up x.val v r) :
    rowHop n k v r y x = √(coef x.val v r) := ite_eq_left ⟨h, hy⟩

theorem rowHop_ne_zero {x y : Chain N n k} (h : rowHop n k v r y x ≠ 0) :
    CanMove x.val v r ∧ y.val = up x.val v r := by
  by_contra h1
  exact h (ite_eq_right h1)

/-- **Two hops, one of them reversed, commute** if they are at different links or move boxes in
different rows. -/
theorem sum_rowHop_mul (hv : v + 1 < n) (hne : v ≠ w ∨ r ≠ s)
    (y x : Chain N n k) :
    ∑ z, rowHop n k v r y z * rowHop n k w s x z =
      ∑ t, rowHop n k w s t y * rowHop n k v r t x := by
  classical
  by_cases h : ∃ z, CanMove z v r ∧ CanMove z w s ∧ up z w s = x.val ∧ up z v r = y.val
  · obtain ⟨z, h1, h2, hx, hy⟩ := h
    obtain ⟨g1, g2⟩ := up_up h1 h2 hne
    obtain ⟨g3, -⟩ := up_up h2 h1 (hne.imp Ne.symm Ne.symm)
    have hX : IsChain n k (up z w s) := hx ▸ x.property
    have hY : IsChain n k (up z v r) := hy ▸ y.property
    have hc := coef_mul_coef hX hY h1 h2 hne
    have hl : ∑ z', rowHop n k v r y z' * rowHop n k w s x z' = √(coef z v r) * √(coef z w s) := by
      by_cases hz : IsChain n k z
      · rw [sum_eq_single ⟨z, hz⟩]
        · rw [rowHop_of_up h1 hy.symm, rowHop_of_up h2 hx.symm]
        · intro z' _ hz'
          by_contra h3
          obtain ⟨k1, k2⟩ := rowHop_ne_zero (left_ne_zero_of_mul h3)
          exact hz' (Subtype.ext (by rw [← down_up k1, ← k2, ← hy, down_up h1]))
        · exact fun h3 ↦ absurd (mem_univ _) h3
      · have h4 : coef z v r = 0 := by
          by_contra h4
          exact hz (isChain_of_up hY h1 hv h4)
        rw [h4, Real.sqrt_zero, zero_mul]
        refine sum_eq_zero fun z' _ ↦ ?_
        by_contra h3
        obtain ⟨k1, k2⟩ := rowHop_ne_zero (left_ne_zero_of_mul h3)
        have h5 : z'.val = z := by rw [← down_up k1, ← k2, ← hy, down_up h1]
        exact hz (h5 ▸ z'.property)
    have hr : ∑ t, rowHop n k w s t y * rowHop n k v r t x =
        √(coef y.val w s) * √(coef x.val v r) := by
      have k1 : CanMove x.val v r := hx ▸ g1
      have k2 : CanMove y.val w s := hy ▸ g3
      have k3 : up x.val v r = up y.val w s := by rw [← hx, ← hy, g2]
      by_cases ht : IsChain n k (up x.val v r)
      · rw [sum_eq_single ⟨_, ht⟩]
        · rw [rowHop_of_up k2 k3, rowHop_of_up k1 rfl]
        · intro t _ ht'
          by_contra h3
          exact ht' (Subtype.ext (rowHop_ne_zero (right_ne_zero_of_mul h3)).2)
        · exact fun h3 ↦ absurd (mem_univ _) h3
      · have h4 : coef x.val v r = 0 := by
          by_contra h4
          exact ht (x.property.up k1 hv h4)
        rw [h4, Real.sqrt_zero, mul_zero]
        refine sum_eq_zero fun t _ ↦ ?_
        by_contra h3
        exact ht ((rowHop_ne_zero (right_ne_zero_of_mul h3)).2 ▸ t.property)
    rw [hl, hr, ← Real.sqrt_mul (coef_nonneg_of_up hY h1),
      ← Real.sqrt_mul (coef_nonneg (y.property.anti w) s), hc, hx, hy, mul_comm]
  · rw [sum_eq_zero, sum_eq_zero]
    · intro t _
      by_contra h3
      obtain ⟨k1, k2⟩ := rowHop_ne_zero (left_ne_zero_of_mul h3)
      obtain ⟨k3, k4⟩ := rowHop_ne_zero (right_ne_zero_of_mul h3)
      exact h (exists_common_origin k3 k1 hne (k4.symm.trans k2))
    · intro z _
      by_contra h3
      obtain ⟨k1, k2⟩ := rowHop_ne_zero (left_ne_zero_of_mul h3)
      obtain ⟨k3, k4⟩ := rowHop_ne_zero (right_ne_zero_of_mul h3)
      exact h ⟨z.val, k1, k3, k4.symm, k2.symm⟩

open Classical in
/-- A hop and its reverse in the same row. -/
theorem sum_rowHop_mul_self (hv : v + 1 < n) (r : Fin N) (y x : Chain N n k) :
    ∑ z, rowHop n k v r y z * rowHop n k v r x z =
      if y = x ∧ CanReturn x.val v r then coef (down x.val v r) v r else 0 := by
  split_ifs with h
  · obtain ⟨rfl, h1⟩ := h
    have h2 := up_down h1
    have hy : IsChain n k (up (down y.val v r) v r) := h2.symm ▸ y.property
    by_cases hz : IsChain n k (down y.val v r)
    · rw [sum_eq_single ⟨_, hz⟩]
      · rw [rowHop_of_up h1.down h2.symm, Real.mul_self_sqrt (coef_nonneg_of_up hy h1.down)]
      · intro z' _ hz'
        by_contra h3
        obtain ⟨k1, k2⟩ := rowHop_ne_zero (left_ne_zero_of_mul h3)
        exact hz' (Subtype.ext ((congrArg (fun q ↦ down q v r) k2).trans (down_up k1)).symm)
      · exact fun h3 ↦ absurd (mem_univ _) h3
    · have h4 : coef (down y.val v r) v r = 0 := by
        by_contra h4
        exact hz (isChain_of_up hy h1.down hv h4)
      rw [h4]
      refine sum_eq_zero fun z' _ ↦ ?_
      by_contra h3
      obtain ⟨k1, k2⟩ := rowHop_ne_zero (left_ne_zero_of_mul h3)
      exact hz (by rw [k2, down_up k1]; exact z'.property)
  · refine sum_eq_zero fun z _ ↦ ?_
    by_contra h3
    obtain ⟨k1, k2⟩ := rowHop_ne_zero (left_ne_zero_of_mul h3)
    obtain ⟨-, k4⟩ := rowHop_ne_zero (right_ne_zero_of_mul h3)
    exact h ⟨Subtype.ext (k2.trans k4.symm), k4 ▸ k1.up⟩

open Classical in
/-- The reverse of a hop and the hop in the same row. -/
theorem sum_rowHop_self_mul (hv : v + 1 < n) (r : Fin N) (y x : Chain N n k) :
    ∑ t, rowHop n k v r t y * rowHop n k v r t x =
      if y = x ∧ CanMove x.val v r then coef x.val v r else 0 := by
  split_ifs with h
  · obtain ⟨rfl, h1⟩ := h
    by_cases hz : IsChain n k (up y.val v r)
    · rw [sum_eq_single ⟨_, hz⟩]
      · rw [rowHop_of_up h1 rfl, Real.mul_self_sqrt (coef_nonneg (y.property.anti v) r)]
      · intro z' _ hz'
        by_contra h3
        exact hz' (Subtype.ext (rowHop_ne_zero (left_ne_zero_of_mul h3)).2)
      · exact fun h3 ↦ absurd (mem_univ _) h3
    · have h4 : coef y.val v r = 0 := by
        by_contra h4
        exact hz (y.property.up h1 hv h4)
      rw [h4]
      refine sum_eq_zero fun z' _ ↦ ?_
      by_contra h3
      exact hz ((rowHop_ne_zero (left_ne_zero_of_mul h3)).2 ▸ z'.property)
  · refine sum_eq_zero fun z _ ↦ ?_
    by_contra h3
    obtain ⟨k1, k2⟩ := rowHop_ne_zero (left_ne_zero_of_mul h3)
    obtain ⟨k3, k4⟩ := rowHop_ne_zero (right_ne_zero_of_mul h3)
    refine h ⟨Subtype.ext ?_, k3⟩
    rw [← down_up k1, ← k2, k4, down_up k3]

open Classical in
/-- **The sum of the squares of the elements** out of a chain, in both directions. -/
theorem sum_coef (hx : StrictAnti (level x v)) :
    ∑ r, (if CanReturn x v r then coef (down x v r) v r else 0) -
      ∑ r, (if CanMove x v r then coef x v r else 0) = #(x v) - (#(x (v + 1)) : ℝ) := by
  set A := x (v + 1) \ x v with hA
  set B := x v \ x (v + 1) with hB
  have hAB : Disjoint A B := disjoint_left.2 fun a ha hb ↦
    (mem_sdiff.1 ha).2 (mem_sdiff.1 hb).1
  set ε : Fin N → ℝ := fun r ↦ if r ∈ A then 1 else -1 with hε
  have hinj : Set.InjOn (fun r ↦ (level x v r : ℝ)) (A ∪ B : Finset (Fin N)) := fun a _ b _ h ↦
    hx.injective (Int.cast_injective h)
  have key := sum_mul_prod_div (A ∪ B) hinj ε
  -- the factors of the other rows
  have hfac : ∀ (u : ℕ → Finset (Fin N)) (r : Fin N), (∀ s, level u v s = level x v s) →
      (∀ s, s ≠ r → (s ∈ u v ↔ s ∈ x v) ∧ (s ∈ u (v + 1) ↔ s ∈ x (v + 1))) →
      coef u v r = ∏ s ∈ (A ∪ B).erase r,
        ((level x v r : ℝ) - level x v s + ε s) / (level x v r - level x v s) := fun u r h1 h2 ↦ by
    have hu : ∀ s, s ≠ r → factor u v r s = factor x v r s := fun s hsr ↦ by
      simp only [factor, h1, (h2 s hsr).1, (h2 s hsr).2]
    rw [coef]
    refine (prod_subset (subset_univ _) fun s _ hs ↦ ?_).symm.trans (prod_congr rfl fun s hs ↦ ?_)
    · by_cases hsr : s = r
      · rw [hsr, factor_self]
      · simp only [mem_erase, ne_eq, hsr, not_false_eq_true, true_and, mem_union, hA, hB,
          mem_sdiff, not_or] at hs
        rw [hu s hsr, factor, ite_eq_right hsr, ite_eq_right hs.1, ite_eq_right hs.2]
    · obtain ⟨hsr, hs⟩ := mem_erase.1 hs
      rw [hu s hsr, factor, ite_eq_right hsr]
      by_cases hsA : s ∈ A
      · rw [ite_eq_left (mem_sdiff.1 hsA), hε]
        simp only [hsA, ite_true]
        push_cast
        rfl
      · have hsB : s ∈ B := (mem_union.1 hs).resolve_left hsA
        rw [ite_eq_right (mt mem_sdiff.2 hsA), ite_eq_left (mem_sdiff.1 hsB), hε]
        simp only [hsA, ite_false]
        push_cast
        rfl
  rw [sum_union hAB, sum_union hAB] at key
  have h1 : ∑ r, (if CanMove x v r then coef x v r else 0) = ∑ r ∈ A, ε r *
      ∏ s ∈ (A ∪ B).erase r, ((level x v r : ℝ) - level x v s + ε s) /
        (level x v r - level x v s) := by
    rw [← sum_filter]
    refine sum_congr (Finset.ext fun r ↦ by
      rw [mem_filter, hA, mem_sdiff, CanMove]
      simp only [mem_univ, true_and]) fun r hr ↦ ?_
    rw [hε]
    simp only [hr, ite_true, one_mul]
    exact hfac x r (fun _ ↦ rfl) fun _ _ ↦ ⟨Iff.rfl, Iff.rfl⟩
  have h2 : ∑ r, (if CanReturn x v r then coef (down x v r) v r else 0) = -∑ r ∈ B, ε r *
      ∏ s ∈ (A ∪ B).erase r, ((level x v r : ℝ) - level x v s + ε s) /
        (level x v r - level x v s) := by
    rw [← sum_filter, ← sum_neg_distrib]
    refine sum_congr (Finset.ext fun r ↦ by
      rw [mem_filter, hB, mem_sdiff, CanReturn]
      simp only [mem_univ, true_and]) fun r hr ↦ ?_
    have hrA : r ∉ A := fun h ↦ disjoint_left.1 hAB h hr
    have hr' : CanReturn x v r := mem_sdiff.1 hr
    rw [hε]
    simp only [hrA, ite_false, neg_mul, one_mul, neg_neg]
    refine hfac _ r (fun s ↦ ?_) fun s hs ↦ ?_
    · have h3 := level_up_of_ne hr'.down (by omega : v ≠ v + 1) s
      rw [up_down hr'] at h3
      exact h3.symm
    · rw [down_self, down_succ, mem_erase, mem_insert]
      simp [hs]
  have h3 : ∑ r ∈ A, ε r = #A := by
    rw [sum_congr rfl fun r hr ↦ (ite_eq_left hr : ε r = 1), sum_const, nsmul_eq_mul, mul_one]
  have h4 : ∑ r ∈ B, ε r = -(#B : ℝ) := by
    rw [sum_congr rfl fun r hr ↦ (ite_eq_right fun h ↦ disjoint_left.1 hAB h hr : ε r = -1),
      sum_const, nsmul_eq_mul, mul_neg, mul_one]
  have h5 : (#A : ℝ) + #(x v) = #B + #(x (v + 1)) := by
    have := card_sdiff_add_card (x (v + 1)) (x v)
    have h6 := card_sdiff_add_card (x v) (x (v + 1))
    rw [union_comm, ← this] at h6
    exact_mod_cast h6.symm
  rw [h1, h2]
  rw [h3, h4] at key
  linarith

open Classical in
/-- **The commutators of the hops**: `[T_v, T_w†] = 0` for different links, and
`[T_v, T_v†] = n_v - n_{v+1}`. -/
theorem hopMatrix_commutator (hv : v + 1 < n) (hw : w + 1 < n) (y x : Chain N n k) :
    (hopMatrix N n k v * (hopMatrix N n k w).transpose -
      (hopMatrix N n k w).transpose * hopMatrix N n k v) y x =
      if v = w ∧ y = x then #(x.val v) - (#(x.val (v + 1)) : ℝ) else 0 := by
  have h1 : (hopMatrix N n k v * (hopMatrix N n k w).transpose) y x =
      ∑ r, ∑ s, ∑ z, rowHop n k v r y z * rowHop n k w s x z := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hopMatrix, Matrix.of_apply, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun r _ ↦ sum_comm
  have h2 : ((hopMatrix N n k w).transpose * hopMatrix N n k v) y x =
      ∑ r, ∑ s, ∑ t, rowHop n k w s t y * rowHop n k v r t x := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hopMatrix, Matrix.of_apply, sum_mul_sum]
    rw [sum_congr rfl fun t _ ↦ sum_comm, sum_comm]
    exact sum_congr rfl fun r _ ↦ sum_comm
  rw [Matrix.sub_apply, h1, h2]
  by_cases hvw : v = w
  · subst hvw
    rw [← sum_sub_distrib]
    have h3 : ∀ r, ∑ s, ∑ z, rowHop n k v r y z * rowHop n k v s x z -
        ∑ s, ∑ t, rowHop n k v s t y * rowHop n k v r t x =
        (if y = x ∧ CanReturn x.val v r then coef (down x.val v r) v r else 0) -
          if y = x ∧ CanMove x.val v r then coef x.val v r else 0 := fun r ↦ by
      rw [← sum_sub_distrib, sum_eq_single r]
      · rw [sum_rowHop_mul_self hv, sum_rowHop_self_mul hv]
      · intro s _ hs
        rw [sum_rowHop_mul hv (.inr hs.symm), sub_self]
      · exact fun h ↦ absurd (mem_univ _) h
    rw [sum_congr rfl fun r _ ↦ h3 r]
    by_cases hyx : y = x
    · simp only [hyx, true_and, and_self, ite_true]
      rw [sum_sub_distrib, sum_coef (x.property.anti v)]
    · simp [hyx]
  · rw [ite_eq_right (by simp [hvw]), sub_eq_zero]
    exact sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ sum_rowHop_mul hv (.inl hvw) y x

end

end StripPaths

end LGT
