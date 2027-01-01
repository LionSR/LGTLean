/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.LoopMinor
import LGTLean.Gauge.Lattices.SquareTorusBox

/-!
# A lower bound on the order of the Wilson loops around large rectangles

For the pure gauge `SU(2)` state of arXiv:1607.08115 with `t = x = 0` on the `L × L` torus and for
real `z`, the Wilson loop around an `l × w` rectangle with `2 ≤ l, w < L - 1` is
`⟨W(l × w)⟩ = O(z^{3 P - 8})` with the perimeter `P = 2 (l + w)`
(`LGT.LoopOrder.expect_wilsonLoop_boxPath_isBigO`).

The links of the loop carry an odd number of virtual fermions. At a vertex of the loop that is not a
corner the loop goes straight, and the balance of the two directions asks for two more fermions on
the links across the loop. The source draws the configuration at such a
vertex, line 1592 and the figure after it.

## Main definitions

* `LGT.LoopOrder.IsLoopUse` — the numbers of uses of the links allowed by parity and balance.

## Main results

* `LGT.LoopOrder.le_card` — at least `6 (l + w) - 8` directed links.
* `LGT.LoopOrder.expect_wilsonLoop_boxPath_isBigO`.
-/

open Finset Matrix ManyBody MeasureTheory Asymptotics Topology ManyBody.FibreL2

noncomputable section

namespace LGT

namespace LoopOrder

open LoopMinor PlaquetteExpansion RectangleTransfer RectangleAverage RectangleMinor
  RectangleExpansion FermionicPEPS FermionFock FermionicPEPS.SU2 FermionicPEPS.GaugedSU2 SU2Half
  SU2Irreps SquareTorus
open scoped FermionFock

/-! ### The count of the links -/

section Count

variable {L l w : ℕ} {h v : ℕ → ℕ → ℕ}

/-- The uses `h i j`, `v i j` of the horizontal and of the vertical link that starts at `(i, j)`,
for the rectangle with the corners `(1, 1)` and `(l + 1, w + 1)`: odd on the sides, and balanced at
every vertex. -/
structure IsLoopUse (l w : ℕ) (h v : ℕ → ℕ → ℕ) : Prop where
  bottom : ∀ i, 1 ≤ i → i ≤ l → 1 ≤ h i 1
  top : ∀ i, 1 ≤ i → i ≤ l → 1 ≤ h i (w + 1)
  left : ∀ j, 1 ≤ j → j ≤ w → 1 ≤ v 1 j
  right : ∀ j, 1 ≤ j → j ≤ w → 1 ≤ v (l + 1) j
  balance : ∀ i j, h (i + 1) (j + 1) + h i (j + 1) = v (i + 1) (j + 1) + v (i + 1) j

theorem IsLoopUse.swap (hu : IsLoopUse l w h v) :
    IsLoopUse w l (fun i j ↦ v j i) fun i j ↦ h j i where
  bottom := hu.left
  top := hu.right
  left := hu.bottom
  right := hu.top
  balance i j := (hu.balance j i).symm

theorem sum_two_ends {m : ℕ} (hm : 1 ≤ m) (b c : ℕ) :
    ∑ i ∈ Icc 1 (m + 1), (if i = 1 ∨ i = m + 1 then b else c) = 2 * b + (m - 1) * c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [sum_Icc_succ_top (by lia), ← Nat.add_sub_cancel_left (n := 1) (m := k),
    ← sum_Ioc_add_eq_sum_Icc (by lia)]
  rw [sum_congr rfl (g := fun _ ↦ c) fun i hi ↦ by
    rw [mem_Ioc] at hi
    exact ite_eq_right (by lia)]
  simp
  ring

variable (hu : IsLoopUse l w h v)
include hu

/-- Two uses at each end of an inner column. -/
theorem IsLoopUse.inner {i : ℕ} (hi : 1 < i) (hil : i ≤ l) :
    2 ≤ v i 0 + v i 1 ∧ 2 ≤ v i w + v i (w + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi.le
  have h1 := hu.balance k 0
  have h2 := hu.balance k w
  have h3 := hu.bottom k (by lia) (by lia)
  have h4 := hu.bottom (k + 1) (by lia) (by lia)
  have h5 := hu.top k (by lia) (by lia)
  have h6 := hu.top (k + 1) (by lia) (by lia)
  rw [Nat.zero_add] at h1
  lia

variable (hw : 2 ≤ w) (hwL : w + 1 < L)
include hw hwL

omit hu in
theorem sum_four_add (f : ℕ → ℕ) : ∑ j ∈ range L, f j =
    f 0 + f 1 + (f w + f (w + 1)) + ∑ j ∈ range L \ {0, 1, w, w + 1}, f j := by
  rw [← sum_sdiff (s₁ := {0, 1, w, w + 1}) (s₂ := range L)
    (fun j hj ↦ by simp only [mem_insert, mem_singleton] at hj; rw [mem_range]; lia), add_comm]
  congr 1
  rw [sum_insert (by simp; lia), sum_insert (by simp; lia), sum_insert (by simp), sum_singleton]
  ring

/-- The least number of uses of the column `i`. -/
theorem IsLoopUse.le_column (i : ℕ) :
    (if i ∈ Icc 1 (l + 1) then (if i = 1 ∨ i = l + 1 then w else 4) else 0) ≤
      ∑ j ∈ range L, v i j := by
  split_ifs with h1 h2
  · have h3 : ∀ j ∈ Icc 1 w, 1 ≤ v i j := fun j hj ↦ by
      rw [mem_Icc] at hj
      rcases h2 with rfl | rfl
      · exact hu.left j hj.1 hj.2
      · exact hu.right j hj.1 hj.2
    calc w = ∑ j ∈ Icc 1 w, 1 := by simp
      _ ≤ ∑ j ∈ Icc 1 w, v i j := sum_le_sum h3
      _ ≤ _ := sum_le_sum_of_subset fun j hj ↦ by
        rw [mem_Icc] at hj
        rw [mem_range]
        lia
  · rw [mem_Icc] at h1
    have h3 := hu.inner (i := i) (by lia) (by lia)
    rw [sum_four_add hw hwL]
    lia
  · exact Nat.zero_le _

omit hu hw hwL in
theorem sum_lower (hl : 1 ≤ l) (hlL : l + 1 < L) :
    ∑ i ∈ range L, (if i ∈ Icc 1 (l + 1) then (if i = 1 ∨ i = l + 1 then w else 4) else 0) =
      2 * w + (l - 1) * 4 := by
  rw [sum_ite_mem, inter_eq_right.mpr fun i hi ↦ by
    rw [mem_Icc] at hi; rw [mem_range]; lia, sum_two_ends hl]

/-- **The number of uses of the vertical links.** -/
theorem IsLoopUse.le_sum (hl : 1 ≤ l) (hlL : l + 1 < L) :
    2 * w + (l - 1) * 4 ≤ ∑ i ∈ range L, ∑ j ∈ range L, v i j := by
  rw [← sum_lower hl hlL]
  exact sum_le_sum fun i _ ↦ hu.le_column hw hwL i

/-- **The least number of uses fixes the columns**: one use of each link of the sides, two uses at
each end of an inner column, no other use. -/
theorem IsLoopUse.eq_of_sum_eq (hl : 1 ≤ l) (hlL : l + 1 < L)
    (hs : ∑ i ∈ range L, ∑ j ∈ range L, v i j = 2 * w + (l - 1) * 4) {i j : ℕ} (hi : i < L)
    (hj : j < L) :
    (v i j ≠ 0 → (i = 1 ∨ i = l + 1) ∧ 1 ≤ j ∧ j ≤ w ∨
      1 < i ∧ i ≤ l ∧ (j = 0 ∨ j = 1 ∨ j = w ∨ j = w + 1)) := by
  intro h0
  rw [← sum_lower hl hlL] at hs
  have h1 := (sum_eq_sum_iff_of_le fun i _ ↦ hu.le_column hw hwL i).mp hs.symm i (mem_range.mpr hi)
  have h2 : v i j ≤ ∑ j ∈ range L, v i j :=
    single_le_sum (f := v i) (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hj)
  split_ifs at h1 with h3 h4
  · refine Or.inl ⟨h4, ?_⟩
    by_contra h5
    have h6 : ∀ j ∈ Icc 1 w, 1 ≤ v i j := fun j hj ↦ by
      rw [mem_Icc] at hj
      rcases h4 with rfl | rfl
      · exact hu.left j hj.1 hj.2
      · exact hu.right j hj.1 hj.2
    have h7 : w ≤ ∑ j ∈ Icc 1 w, v i j := by
      calc w = ∑ j ∈ Icc 1 w, 1 := by simp
        _ ≤ _ := sum_le_sum h6
    have h8 : ∑ j ∈ insert j (Icc 1 w), v i j ≤ ∑ j ∈ range L, v i j :=
      sum_le_sum_of_subset fun k hk ↦ by
        rw [mem_insert, mem_Icc] at hk
        rw [mem_range]
        lia
    rw [sum_insert (by rwa [mem_Icc])] at h8
    lia
  · rw [mem_Icc] at h3
    refine Or.inr ⟨by lia, by lia, ?_⟩
    by_contra h5
    have h6 := hu.inner (i := i) (by lia) (by lia)
    rw [sum_four_add hw hwL] at h1
    have h7 : v i j ≤ ∑ j ∈ range L \ {0, 1, w, w + 1}, v i j :=
      single_le_sum (f := v i) (fun _ _ ↦ Nat.zero_le _) (by
        rw [mem_sdiff, mem_range]
        exact ⟨hj, by simpa using h5⟩)
    lia
  · lia

end Count
/-! ### The sign of the loop -/

section Sign

variable {L : ℕ} (e : (ZMod L × ZMod L) × Bool) (g : (ZMod L × ZMod L) × Bool → SU2)

theorem doublet_sidePath_flip (a : Bool) (x : ZMod L × ZMod L) {n : ℕ} (hL : 2 ≤ L) (hn : n ≤ L) :
    doublet ((sidePath a x false n).holonomy (flipLink e g)) =
      (if ∃ i < n, e = sideLink a x false i then (-1 : ℂ) else 1) •
        doublet ((sidePath a x false n).holonomy g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [holonomy_sidePath_succ, holonomy_sidePath_succ, map_mul, map_mul, ih (by lia),
      doublet_flip, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    by_cases h : e = sideLink a x false n
    · subst h
      have h1 : ¬∃ i < n, sideLink a x false n = sideLink a x false i := by
        rintro ⟨i, hi, h⟩
        rw [sideLink_inj hL a x (by lia) (by lia)] at h
        lia
      rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left ⟨n, by lia, rfl⟩, one_mul]
    · have h1 : (∃ i < n + 1, e = sideLink a x false i) ↔ ∃ i < n, e = sideLink a x false i := by
        constructor
        · rintro ⟨i, hi, h'⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact ⟨i, hi, h'⟩
          · exact absurd h' h
        · rintro ⟨i, hi, h'⟩
          exact ⟨i, by lia, h'⟩
      rw [ite_eq_right (Ne.symm h), mul_one]
      simp only [h1]

theorem doublet_inv_flip (γ γ' : SU2) (c : ℂ) (h : doublet γ' = c • doublet γ) :
    doublet γ'⁻¹ = c • doublet γ⁻¹ := by
  rw [← adjugate_doublet, h, adjugate_smul, ← adjugate_doublet]
  simp

variable (y : ZMod L × ZMod L) {l w : ℕ}

/-- The sign of the loop under the change of the sign of a link. -/
theorem trace_boxPath_flip (hl : 1 ≤ l) (hw : 1 ≤ w) (hlL : l + 1 < L) (hwL : w + 1 < L)
    [Decidable (IsSide y l w e)] :
    (doublet ((boxPath y l w).holonomy (flipLink e g))).trace =
      (if IsSide y l w e then -1 else 1) * (doublet ((boxPath y l w).holonomy g)).trace := by
  have hinv := fun a x n hn ↦ doublet_inv_flip _ _ _
    (doublet_sidePath_flip e g a x (n := n) (by lia) hn)
  rw [holonomy_boxPath, holonomy_boxPath]
  simp only [map_mul]
  rw [doublet_sidePath_flip e g _ _ (by lia) (by lia), doublet_sidePath_flip e g _ _ (by lia)
    (by lia), hinv _ _ _ (by lia), hinv _ _ _ (by lia)]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul]
  congr 1
  simp only [sideLink_false_pos, sideLink_true_pos]
  obtain ⟨u, a⟩ := e
  have : NeZero L := ⟨by lia⟩
  obtain ⟨i, hi, j, hj, rfl⟩ := exists_pos y u
  have key : ∀ (p q : ℕ), p < L → q < L → (pos y i j = pos y p q ↔ i = p ∧ j = q) :=
    fun p q hp hq ↦ pos_inj y hi hj hp hq
  cases a
  · have h1 : (∃ k < l, ((pos y i j, false) : _ × Bool) = (pos y (1 + k) 1, false)) ↔
        1 ≤ i ∧ i ≤ l ∧ j = 1 := by
      constructor
      · rintro ⟨k, hk, h⟩
        have := (key _ _ (by lia) (by lia)).mp (Prod.ext_iff.mp h).1
        lia
      · rintro ⟨h5, h6, rfl⟩
        exact ⟨i - 1, by lia, by rw [Nat.add_sub_cancel' h5]⟩
    have h2 : (∃ k < l, ((pos y i j, false) : _ × Bool) = (pos y (1 + k) (1 + w), false)) ↔
        1 ≤ i ∧ i ≤ l ∧ j = 1 + w := by
      constructor
      · rintro ⟨k, hk, h⟩
        have := (key _ _ (by lia) (by lia)).mp (Prod.ext_iff.mp h).1
        lia
      · rintro ⟨h5, h6, rfl⟩
        exact ⟨i - 1, by lia, by rw [Nat.add_sub_cancel' h5]⟩
    have h3 : IsSide y l w (pos y i j, false) ↔ 1 ≤ i ∧ i ≤ l ∧ (j = 1 ∨ j = w + 1) := by
      constructor
      · rintro (⟨k, h1, h2, h | h⟩ | ⟨k, h1, h2, h | h⟩)
        · have := (key _ _ (by lia) (by lia)).mp (Prod.ext_iff.mp h).1
          lia
        · have := (key _ _ (by lia) (by lia)).mp (Prod.ext_iff.mp h).1
          lia
        · simp at h
        · simp at h
      · rintro ⟨h5, h6, rfl | rfl⟩
        exacts [Or.inl ⟨i, h5, h6, Or.inl rfl⟩, Or.inl ⟨i, h5, h6, Or.inr rfl⟩]
    have h4 : ∀ p : ℕ → ZMod L × ZMod L, ¬∃ k < w, ((pos y i j, false) : _ × Bool) = (p k, true) :=
      fun p ⟨k, _, h⟩ ↦ Bool.false_ne_true (Prod.ext_iff.mp h).2
    simp only [h1, h2, h3, h4]
    split_ifs <;> first | (exfalso; lia) | norm_num
  · have h1 : ∀ p < L, (∃ k < w, ((pos y i j, true) : _ × Bool) = (pos y p (1 + k), true)) ↔
        1 ≤ j ∧ j ≤ w ∧ i = p := by
      intro p hp
      constructor
      · rintro ⟨k, hk, h⟩
        have := (key _ _ (by lia) (by lia)).mp (Prod.ext_iff.mp h).1
        lia
      · rintro ⟨h5, h6, rfl⟩
        exact ⟨j - 1, by lia, by rw [Nat.add_sub_cancel' h5]⟩
    have h3 : IsSide y l w (pos y i j, true) ↔ 1 ≤ j ∧ j ≤ w ∧ (i = 1 ∨ i = l + 1) := by
      constructor
      · rintro (⟨k, h1, h2, h | h⟩ | ⟨k, h1, h2, h | h⟩)
        · simp at h
        · simp at h
        · have := (key _ _ (by lia) (by lia)).mp (Prod.ext_iff.mp h).1
          lia
        · have := (key _ _ (by lia) (by lia)).mp (Prod.ext_iff.mp h).1
          lia
      · rintro ⟨h5, h6, rfl | rfl⟩
        exacts [Or.inr ⟨j, h5, h6, Or.inl rfl⟩, Or.inr ⟨j, h5, h6, Or.inr rfl⟩]
    have h4 : ∀ p : ℕ → ZMod L × ZMod L, ¬∃ k < l, ((pos y i j, true) : _ × Bool) = (p k, false) :=
      fun p ⟨k, _, h⟩ ↦ Bool.false_ne_true (Prod.ext_iff.mp h).2.symm
    simp only [h1 _ (show 1 + l < L by lia), h1 _ (show 1 < L by lia), h3, h4]
    split_ifs <;> first | (exfalso; lia) | norm_num

end Sign

/-! ### The directed links of a nonzero average -/

section Uses

variable {L : ℕ} [NeZero L] (y : ZMod L × ZMod L) {l w : ℕ}

/-- The average of the loop with a minor. -/
def boxAverage (l w : ℕ) (T : Finset (HopMode L)) : ℂ :=
  ∫ g, (doublet ((boxPath y l w).holonomy g)).trace * hopMinor g T ∂Measure.pi (fun _ ↦ haarSU2)

variable {y} {T : Finset (HopMode L)} (hT : boxAverage y l w T ≠ 0)
include hT

theorem odd_of_isSide (hl : 1 ≤ l) (hw : 1 ≤ w) (hlL : l + 1 < L) (hwL : w + 1 < L)
    {e : (ZMod L × ZMod L) × Bool} (he : IsSide y l w e) : Odd (linkUse T e) := by
  classical
  exact odd_linkUse (fun g ↦ by
    rw [trace_boxPath_flip e g y hl hw hlL hwL, ite_eq_left he, neg_one_mul]) hT

theorem even_of_not_isSide (hl : 1 ≤ l) (hw : 1 ≤ w) (hlL : l + 1 < L) (hwL : w + 1 < L)
    {e : (ZMod L × ZMod L) × Bool} (he : ¬IsSide y l w e) : Even (linkUse T e) := by
  classical
  exact even_linkUse (fun g ↦ by
    rw [trace_boxPath_flip e g y hl hw hlL hwL, ite_eq_right he, one_mul]) hT

/-- Parity and balance of the uses. -/
theorem isLoopUse (hl : 1 ≤ l) (hw : 1 ≤ w) (hlL : l + 1 < L) (hwL : w + 1 < L) :
    IsLoopUse l w (fun i j ↦ linkUse T (pos y i j, false)) fun i j ↦ linkUse T (pos y i j, true)
    where
  bottom i h1 h2 := (odd_of_isSide hT hl hw hlL hwL (Or.inl ⟨i, h1, h2, Or.inl rfl⟩)).pos
  top i h1 h2 := (odd_of_isSide hT hl hw hlL hwL (Or.inl ⟨i, h1, h2, Or.inr rfl⟩)).pos
  left j h1 h2 := (odd_of_isSide hT hl hw hlL hwL (Or.inr ⟨j, h1, h2, Or.inl rfl⟩)).pos
  right j h1 h2 := (odd_of_isSide hT hl hw hlL hwL (Or.inr ⟨j, h1, h2, Or.inr rfl⟩)).pos
  balance i j := by
    have h := legUse_eq_of_integral hT (pos y (i + 1) (j + 1)) false
    have h1 : pos y (i + 1) (j + 1) - unitVec false = pos y i (j + 1) := by
      rw [sub_eq_iff_eq_add, pos_add_unitVec]
      rfl
    have h2 : pos y (i + 1) (j + 1) - unitVec true = pos y (i + 1) j := by
      rw [sub_eq_iff_eq_add, pos_add_unitVec]
      rfl
    rw [legUse, legUse, h1, Bool.not_false, h2] at h
    exact h

omit hT in
/-- The number of directed links, link by link. -/
theorem card_eq_sum (y : ZMod L × ZMod L) (T : Finset (HopMode L)) :
    T.card = (∑ i ∈ range L, ∑ j ∈ range L, linkUse T (pos y i j, false)) +
      ∑ i ∈ range L, ∑ j ∈ range L, linkUse T (pos y i j, true) := by
  have h1 : T.card = ∑ e, linkUse T e := card_eq_sum_card_fiberwise fun _ _ ↦ mem_univ _
  have h2 : ∀ f : ZMod L × ZMod L → ℕ,
      ∑ v, f v = ∑ i ∈ range L, ∑ j ∈ range L, f (pos y i j) := by
    intro f
    rw [← sum_product']
    refine (sum_bij (fun p _ ↦ pos y p.1 p.2) (fun _ _ ↦ mem_univ _) ?_ ?_ fun _ _ ↦ rfl).symm
    · intro p hp q hq h
      rw [mem_product, mem_range, mem_range] at hp hq
      exact Prod.ext_iff.mpr ((pos_inj y hp.1 hp.2 hq.1 hq.2).mp h)
    · intro v _
      obtain ⟨i, hi, j, hj, h⟩ := exists_pos y v
      exact ⟨(i, j), mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr hj⟩, h⟩
  rw [h1, Fintype.sum_prod_type_right, Fintype.sum_bool, h2, h2, add_comm]

/-- **At least `6 (l + w) - 8` directed links** are needed. -/
theorem le_card (hl : 2 ≤ l) (hw : 2 ≤ w) (hlL : l + 1 < L) (hwL : w + 1 < L) :
    6 * (l + w) - 8 ≤ T.card := by
  have hu := isLoopUse hT (by lia) (by lia) hlL hwL
  have h1 := hu.le_sum hw hwL (by lia) hlL
  have h2 := hu.swap.le_sum hl hlL (by lia) hwL
  rw [sum_comm] at h2
  rw [card_eq_sum y T]
  lia

end Uses

section Order

variable {L : ℕ} [NeZero L] {even : ZMod L × ZMod L → Prop} [DecidablePred even]

/-- The averages with the minors of fewer directed links vanish. -/
theorem integral_boxPath_mul_hopMinorSum_eq_zero (y : ZMod L × ZMod L) {l w : ℕ} (hl : 2 ≤ l)
    (hw : 2 ≤ w) (hlL : l + 1 < L) (hwL : w + 1 < L) {k : ℕ} (hk : k < 6 * (l + w) - 8) :
    ∫ g, (doublet ((boxPath y l w).holonomy g)).trace * hopMinorSum g k
      ∂Measure.pi (fun _ ↦ haarSU2) = 0 := by
  rw [integral_mul_hopMinorSum (continuous_trace_holonomy _)]
  refine sum_eq_zero fun T hT ↦ ?_
  by_contra h
  have := le_card h hl hw hlL hwL
  rw [(mem_powersetCard.mp hT).2] at this
  lia

/-- **The order of the Wilson loops around large rectangles** is at least three times the perimeter
less eight, for `t = x = 0` and real `z`: `⟨W(l × w)⟩ = O(z^{6 (l + w) - 8})` for `2 ≤ l, w` and
`l + 1, w + 1 < L`. -/
theorem expect_wilsonLoop_boxPath_isBigO
    (hbip : ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e)) (η : ℂ)
    (y : ZMod L × ZMod L) {l w : ℕ} (hl : 2 ≤ l) (hw : 2 ≤ w) (hlL : l + 1 < L)
    (hwL : w + 1 < L) :
    (fun z : ℝ ↦ expect ((compactSystem (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) (squareTorus L)
          (fun v ↦ stagger (even v) doublet) haarSU2 continuous_doublet).wilsonLoop
            (boxPath y l w))
        (((torusState hbip η 0 0 z).memLp_projectedState haarSU2
          (fun _ ↦ continuous_stagger_doublet _) 2).toLp (torusState hbip η 0 0 z).projectedState))
      =O[𝓝 0] fun z ↦ |z| ^ (6 * (l + w) - 8) := by
  have h2 : 6 * (l + w) - 8 = 2 * (3 * (l + w) - 4) := by lia
  have h1 := expect_wilsonLoop_isBigO hbip η (boxPath y l w) (k := 3 * (l + w) - 4) fun j hj ↦
    integral_boxPath_mul_hopMinorSum_eq_zero y hl hw hlL hwL (by lia)
  have h3 : (fun z : ℝ ↦ |z| ^ (2 * (3 * (l + w) - 4) + 2)) =O[𝓝 0]
      fun z : ℝ ↦ |z| ^ (2 * (3 * (l + w) - 4)) := by
    have h5 : (fun z : ℝ ↦ |z| ^ 2) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
      (Continuous.tendsto (by fun_prop) 0).isBigO_one ℝ
    simpa only [pow_add, mul_one] using (isBigO_refl _ _).mul h5
  have h4 : (fun z : ℝ ↦ (∫ g, (doublet ((boxPath y l w).holonomy g)).trace *
      hopMinorSum g (2 * (3 * (l + w) - 4)) ∂Measure.pi (fun _ ↦ haarSU2)) *
        (z : ℂ) ^ (2 * (3 * (l + w) - 4))) =O[𝓝 0] fun z ↦ |z| ^ (2 * (3 * (l + w) - 4)) :=
    (IsBigO.of_norm_le fun z ↦ by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]).const_mul_left _
  rw [h2]
  simpa using (h1.trans h3).add h4

end Order

end LoopOrder

end LGT
