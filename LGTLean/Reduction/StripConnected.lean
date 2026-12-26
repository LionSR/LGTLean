/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.StripTop

/-!
# The hops inside an interval connect the chains of Young diagrams with the same ends

A box can always move from the strip `v + 1` to the strip `v`, unless the strip `v + 1` is contained
in the strip `v` (`LGT.StripPaths.coef_ne_zero_of_min`). If no box can move to the left between the
strips `l, …, r`, these strips decrease, and are determined by the diagrams before and after them.
So every chain is connected by hops with this one, and the hops between the strips `l, …, r` connect
all chains with the same strips outside (`LGT.StripPaths.eq_of_closed`).

If at most one strip lies outside at each end, the numbers of the boxes of the strips outside
determine these strips (`LGT.StripPaths.eq_of_card`).

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset

namespace LGT

namespace StripPaths

variable {N n k : ℕ} {x y : ℕ → Finset (Fin N)} {v l r : ℕ}

/-- The first moment of the positions of the boxes. -/
def moment (n : ℕ) (x : ℕ → Finset (Fin N)) : ℕ := ∑ v ∈ range n, v * #(x v)

theorem moment_up {i : Fin N} (h : CanMove x v i) (hv : v + 1 < n) :
    moment n (up x v i) + 1 = moment n x := by
  have key : ∀ g : ℕ → ℕ, ∑ u ∈ range n, g u =
      g v + (g (v + 1) + ∑ u ∈ ((range n).erase v).erase (v + 1), g u) := fun g ↦ by
    rw [add_sum_erase _ g (mem_erase.2 ⟨by omega, mem_range.2 hv⟩),
      add_sum_erase _ g (mem_range.2 (by omega))]
  have h1 : #((x (v + 1)).erase i) + 1 = #(x (v + 1)) := card_erase_add_one h.1
  rw [moment, moment, key, key fun u ↦ u * #(x u), up_self, up_succ, card_insert_of_notMem h.2,
    sum_congr rfl fun u hu ↦ by
      simp only [mem_erase] at hu
      rw [up_of_ne hu.2.1 hu.1], ← h1]
  ring

/-- **A chain from which no box can move to the left** between the strips `l, …, r` has decreasing
strips there. -/
theorem exists_canMove (hx : IsChain n k x) (hv : v + 1 < n) (h : ¬x (v + 1) ⊆ x v) :
    ∃ i, CanMove x v i ∧ coef x v i ≠ 0 ∧ IsChain n k (up x v i) := by
  obtain ⟨i₀, hi₀⟩ := not_subset.1 h
  obtain ⟨i, hi, hmin⟩ := exists_min_image (univ.filter fun i ↦ i ∈ x (v + 1) ∧ i ∉ x v) id
    ⟨i₀, by simpa using hi₀⟩
  have hi : CanMove x v i := (mem_filter.1 hi).2
  have hc := coef_ne_zero_of_min (hx.anti v) (hx.anti (v + 1)) hi fun s hs ↦
    hmin s (mem_filter.2 ⟨mem_univ s, hs⟩)
  exact ⟨i, hi, hc, hx.up hi hv hc⟩

/-- Chains with decreasing strips between `l` and `r` and the same strips outside are equal. -/
theorem eq_of_nested (hx : IsChain n k x) (hy : IsChain n k y) (hr : r < n)
    (hout : ∀ v, v < l ∨ r < v → x v = y v) (hxn : ∀ v, l ≤ v → v < r → x (v + 1) ⊆ x v)
    (hyn : ∀ v, l ≤ v → v < r → y (v + 1) ⊆ y v) : x = y := by
  funext v
  by_cases hv : l ≤ v ∧ v ≤ r
  swap
  · exact hout v (by omega)
  -- the boxes of the strips inside
  have hc : ∀ (z : ℕ → Finset (Fin N)) (w : ℕ) (i : Fin N),
      count (fun u ↦ z (l + u)) w i = count z (l + w) i - count z l i := fun z w i ↦ by
    induction w with
    | zero => simp [count]
    | succ w ih =>
      rw [count_succ, ih, ← add_assoc, count_succ z]
      ring
  have hl : count x l = count y l := funext fun i ↦
    sum_congr rfl fun u hu ↦ by rw [hout u (.inl (mem_range.1 hu))]
  have htail : ∀ j, j + (r + 1) ≤ n → ∀ i, count x (r + 1 + j) i - count x (r + 1) i =
      count y (r + 1 + j) i - count y (r + 1) i := fun j ↦ by
    induction j with
    | zero => intro _ i; simp
    | succ j ih =>
      intro hj i
      have h1 := ih (by omega) i
      rw [← add_assoc, count_succ, count_succ y, hout (r + 1 + j) (.inr (by omega))]
      linarith
  have hr' : count x (r + 1) = count y (r + 1) := funext fun i ↦ by
    have h1 := htail (n - (r + 1)) (by omega) i
    rw [show r + 1 + (n - (r + 1)) = n by omega, hx.last, hy.last] at h1
    linarith
  have h1 : Nested (r + 1 - l) fun u ↦ x (l + u) := fun w hw ↦ hxn (l + w) (by omega) (by omega)
  have h2 : Nested (r + 1 - l) fun u ↦ y (l + u) := fun w hw ↦ hyn (l + w) (by omega) (by omega)
  have h3 := h1.eq_of_count h2 (funext fun i ↦ by
    rw [hc, hc, show l + (r + 1 - l) = r + 1 by omega, hl, hr']) (by omega : v - l < r + 1 - l)
  rwa [show l + (v - l) = v by omega] at h3

/-- **The hops between the strips `l, …, r` connect all chains with the same strips outside.** -/
theorem eq_of_closed (hr : r < n) {u : Chain N n k} {Z : Set (Chain N n k)}
    (hZu : ∀ x ∈ Z, ∀ v, v < l ∨ r < v → x.val v = u.val v) (hZ : Z.Nonempty)
    (hcl : ∀ v, l ≤ v → v < r → ∀ x y : Chain N n k, hopMatrix N n k v y x ≠ 0 →
      (∀ w, w < l ∨ r < w → x.val w = u.val w) → (x ∈ Z ↔ y ∈ Z)) :
    Z = {x | ∀ v, v < l ∨ r < v → x.val v = u.val v} := by
  -- every closed nonempty set contains a chain with decreasing strips inside
  have key : ∀ Y : Set (Chain N n k), Y.Nonempty →
      (∀ x ∈ Y, ∀ v, v < l ∨ r < v → x.val v = u.val v) →
      (∀ v, l ≤ v → v < r → ∀ x y : Chain N n k, hopMatrix N n k v y x ≠ 0 → x ∈ Y → y ∈ Y) →
      ∃ x ∈ Y, ∀ v, l ≤ v → v < r → x.val (v + 1) ⊆ x.val v := fun Y hY hYu hYcl ↦ by
    obtain ⟨x, hx, hmin⟩ := Set.exists_min_image Y (fun x ↦ moment n x.val) (Set.toFinite Y) hY
    refine ⟨x, hx, fun v hv hv' ↦ by_contra fun h ↦ ?_⟩
    obtain ⟨i, hi, hc, hup⟩ := exists_canMove x.property (by omega : v + 1 < n) h
    have h1 : hopMatrix N n k v ⟨_, hup⟩ x ≠ 0 := by
      rw [hopMatrix, Matrix.of_apply]
      refine (lt_of_lt_of_le ?_ (single_le_sum (f := fun i ↦ rowHop n k v i ⟨_, hup⟩ x)
        (fun s _ ↦ rowHop_nonneg v s _ x) (mem_univ i))).ne'
      rw [rowHop_of_up hi rfl]
      exact Real.sqrt_pos.2 (lt_of_le_of_ne (coef_nonneg (x.property.anti v) i) (Ne.symm hc))
    have h2 := hmin _ (hYcl v hv hv' x _ h1 hx)
    have h3 := moment_up hi (by omega : v + 1 < n)
    simp only at h2
    omega
  refine Set.Subset.antisymm (fun x hx ↦ hZu x hx) fun x hx ↦ by_contra fun hxZ ↦ ?_
  have hu : ∀ v, l ≤ v → v < r → ∀ x y : Chain N n k, hopMatrix N n k v y x ≠ 0 →
      (∀ w, w < l ∨ r < w → x.val w = u.val w) → ∀ w, w < l ∨ r < w → y.val w = u.val w :=
    fun v hv hv' x y hxy hx w hw ↦ by
      rw [hopMatrix, Matrix.of_apply] at hxy
      obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hxy
      rw [(rowHop_ne_zero hi).2, up_of_ne (by omega) (by omega), hx w hw]
  obtain ⟨a, ha, ha'⟩ := key Z hZ hZu fun v hv hv' x y hxy hx ↦
    (hcl v hv hv' x y hxy (hZu x hx)).1 hx
  obtain ⟨c, hc, hc'⟩ := key ({x | ∀ v, v < l ∨ r < v → x.val v = u.val v} \ Z) ⟨x, hx, hxZ⟩
    (fun x hx ↦ hx.1) fun v hv hv' x y hxy hx ↦
      ⟨hu v hv hv' x y hxy hx.1, fun hy ↦ hx.2 ((hcl v hv hv' x y hxy hx.1).2 hy)⟩
  have h1 : a = c := Subtype.ext (eq_of_nested a.property c.property hr
    (fun v hv ↦ (hZu a ha v hv).trans (hc.1 v hv).symm) ha' hc')
  exact hc.2 (h1 ▸ ha)

/-! ### The strips at the ends -/

/-- Two sets of rows that contain with a row all rows above it, with the same number of rows, are
equal. -/
theorem eq_of_isLower {s t : Finset (Fin N)} (hs : ∀ i j, j ∈ s → i ≤ j → i ∈ s)
    (ht : ∀ i j, j ∈ t → i ≤ j → i ∈ t) (h : #s = #t) : s = t := by
  by_cases h1 : s ⊆ t
  · exact eq_of_subset_of_card_le h1 h.ge
  · refine (eq_of_subset_of_card_le (fun j hj ↦ ?_) h.le).symm
    obtain ⟨i, hi, hi'⟩ := not_subset.1 h1
    exact hs j i hi (le_of_not_ge fun h2 ↦ hi' (ht i j hj h2))

/-- **The numbers of the boxes determine the first and the last strip.** -/
theorem eq_of_card (hx : IsChain n k x) (hy : IsChain n k y) (hl : l ≤ 1) (hr : n ≤ r + 2)
    (h : ∀ v, v < l ∨ r < v → #(x v) = #(y v)) : ∀ v, v < l ∨ r < v → x v = y v := by
  intro v hv
  rcases Nat.lt_or_ge v n with hvn | hvn
  swap
  · rw [hx.empty v hvn, hy.empty v hvn]
  have hcard := h v hv
  rcases hv with hv | hv
  · obtain rfl : v = 0 := by omega
    have key : ∀ {x : ℕ → Finset (Fin N)}, IsChain n k x → ∀ i j, j ∈ x 0 → i ≤ j → i ∈ x 0 :=
      fun {x} hx i j hj hij ↦ by
        have h1 := count_antitone (hx.anti 1) hij
        rw [count_succ, count_succ x, ite_eq_left hj] at h1
        by_contra h2
        rw [ite_eq_right h2] at h1
        simp [count] at h1
    exact eq_of_isLower (key hx) (key hy) hcard
  · obtain rfl : n = v + 1 := by omega
    have key : ∀ {x : ℕ → Finset (Fin N)}, IsChain (v + 1) k x →
        ∀ i j, j ∈ (x v)ᶜ → i ≤ j → i ∈ (x v)ᶜ := fun {x} hx i j hj hij ↦ by
      have h1 := count_antitone (hx.anti v) hij
      have h2 := hx.last i
      have h3 := hx.last j
      rw [count_succ] at h2 h3
      rw [mem_compl] at hj ⊢
      intro h4
      rw [ite_eq_left h4] at h2
      rw [ite_eq_right hj] at h3
      omega
    refine compl_injective (eq_of_isLower (key hx) (key hy) ?_)
    rw [card_compl, card_compl, hcard]

/-- The chain with one box in the first strip, all rows but the first in the last strip, and full
columns first between them. -/
def stringChain (N m k : ℕ) [NeZero N] (v : ℕ) : Finset (Fin N) :=
  if v = 0 then {0} else if v = m + 1 then {0}ᶜ else if v ≤ k then univ else ∅

theorem stringChain_of_le [NeZero N] {m k v : ℕ} (h0 : v ≠ 0) (hv : v ≤ m) :
    stringChain N m k v = if v ≤ k then univ else ∅ := by
  rw [stringChain, ite_eq_right h0, ite_eq_right (by omega : v ≠ m + 1)]

theorem stringChain_last [NeZero N] (m k : ℕ) : stringChain N m k (m + 1) = {0}ᶜ := by
  rw [stringChain, ite_eq_right (by omega : m + 1 ≠ 0), ite_eq_left rfl]

theorem isChain_stringChain [NeZero N] {m k : ℕ} (hk : k ≤ m) :
    IsChain (m + 2) (k + 1) (stringChain N m k) := by
  have h1 : ∀ v ≤ m, ∀ i, count (stringChain N m k) (v + 1) i =
      min v k + if i = 0 then 1 else 0 := fun v ↦ by
    induction v with
    | zero =>
      intro _ i
      rw [count_succ]
      simp [count, stringChain]
    | succ v ih =>
      intro hv i
      rw [count_succ, ih (by omega), stringChain_of_le (by omega) hv]
      by_cases h2 : v + 1 ≤ k
      · rw [ite_eq_left h2, ite_eq_left (mem_univ i), min_eq_left (by omega),
          min_eq_left (by omega)]
        push_cast
        ring
      · rw [ite_eq_right h2, ite_eq_right (notMem_empty i), min_eq_right (by omega),
          min_eq_right (by omega), add_zero]
  have h2 : ∀ i, count (stringChain N m k) (m + 2) i = k + 1 := fun i ↦ by
    rw [count_succ, h1 m le_rfl, min_eq_right (by omega), stringChain_last]
    by_cases hi : i = 0 <;> simp [hi]
  have h3 : ∀ v, m + 2 ≤ v → stringChain N m k v = ∅ := fun v hv ↦ by
    rw [stringChain, ite_eq_right (by omega : v ≠ 0), ite_eq_right (by omega : v ≠ m + 1),
      ite_eq_right (by omega : ¬v ≤ k)]
  have h4 : ∀ j i, count (stringChain N m k) (m + 2 + j) i = k + 1 := fun j i ↦ by
    induction j with
    | zero => exact h2 i
    | succ j ih =>
      rw [← add_assoc, count_succ, ih, h3 _ (by omega), ite_eq_right (notMem_empty i), add_zero]
  refine ⟨h3, fun v i j hij ↦ ?_, fun i ↦ by rw [h2]; push_cast; rfl⟩
  have hij' : (i : ℕ) < j := hij
  rw [level, level]
  rcases v with _ | v
  · simp [count]
    omega
  · rcases Nat.lt_or_ge m v with hv | hv
    · obtain ⟨u, rfl⟩ : ∃ u, v = m + 1 + u := ⟨v - (m + 1), by omega⟩
      rw [show m + 1 + u + 1 = m + 2 + u by omega, h4, h4]
      omega
    · have hj : j ≠ 0 := fun h ↦ by rw [h] at hij'; simp at hij'
      rw [h1 v hv, h1 v hv, ite_eq_right hj]
      split_ifs <;> omega

/-- The numbers of the static charges: one box at the first vertex and `N - 1` at the last one. -/
theorem stringChain_mem [NeZero N] (m k : ℕ) :
    ∀ v < m + 2, v < 1 ∨ m < v →
      #(stringChain N m k v) = if v = 0 then 1 else N - 1 := by
  intro v hv hv'
  rcases hv' with h1 | h1
  · obtain rfl : v = 0 := by omega
    simp [stringChain]
  · obtain rfl : v = m + 1 := by omega
    rw [stringChain_last, ite_eq_right (by omega), card_compl, card_singleton, Fintype.card_fin]

end StripPaths

end LGT
