/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BilayerDimer.Subcharges
import Mathlib.Data.Finset.NoncommProd

/-!
# The ordered word of the interlayer dimers on a cylinder

The dimers between the layers of the bilayer dimer model of arXiv:2011.10055v1, read in the order of
the position `x` along the cylinder, give a word: a dimer with the charge `±1` at a site with the
chirality `φ` is the letter `a_φ^{±1}`. The chiral subcharges `Q_φ` of the source are the sums of
the exponents. **The value of the word itself is conserved by the flips**, in every group in which
`a_φ` and `a_ψ` commute for `|φ - ψ| < m`, where `2 m` is the circumference
(`Flip.word_eq`, `Connected.word_eq`).

The condition is what is needed for the order inside one column not to matter: two dimers between
the layers in one column of `2 m` sites have chiralities that differ by less than `m`
(`IsState.abs_chirality_sub_lt`).

**Earlier work.** For open strips with two floors the ordered product is the map `Φ` of
de Marreiros, arXiv:2209.03109v3, `irregdisks.tex`, line 649, where `lem:homthinrect` shows that it
is invariant under flips; there the letter `a_0` is left out. The version here is for the cylinder.

That the word distinguishes more than the flux and the subcharges, also without flux, is in
`LGTLean/Models/BilayerDimer/FluxFreeFamily.lean`.
-/

open Finset

namespace LGT.BilayerDimer

variable {G : Type*} [Group G]

/-- The letter of a site: `a_φ^{±1}` if there is a dimer between the layers, and `1` otherwise. -/
def letter {Y : ℕ} (a : ℤ → G) (s : Occupation Y) (x : ℕ) (y : ZMod Y) : G :=
  a (chirality s x y) ^ (sgn x y * s.h x y)

/-- The product of the letters of one column. -/
def columnWord {Y : ℕ} (a : ℤ → G) (s : Occupation Y) (x : ℕ) : G :=
  ((List.range Y).map fun y : ℕ ↦ letter a s x y).prod

/-- **The ordered word** of the dimers between the layers in the first `X` columns. -/
def word {Y : ℕ} (a : ℤ → G) (X : ℕ) (s : Occupation Y) : G :=
  ((List.range X).map (columnWord a s)).prod

theorem word_succ {Y : ℕ} (a : ℤ → G) (X : ℕ) (s : Occupation Y) :
    word a (X + 1) s = word a X s * columnWord a s X := by
  simp [word, List.range_succ]

theorem letter_eq_one {Y : ℕ} (a : ℤ → G) {s : Occupation Y} {x : ℕ} {y : ZMod Y}
    (h : s.h x y = 0) : letter a s x y = 1 := by
  simp [letter, h]

variable {m : ℕ} [NeZero m]

/-! ### Two dimers in one column -/

theorem IsState.abs_step_le {X : ℕ} {s : Occupation (2 * m)} (hs : IsState X s) {x : ℕ}
    (hx : x < X) (y : ZMod (2 * m)) : |chirality s x (y + 1) - chirality s x y| ≤ 1 := by
  have h0 := hs.sum_eq_one false x (y + 1) hx
  have h1 := hs.sum_eq_one true x (y + 1) hx
  have h := chirality_sub hs hx.le y
  have hs1 : |sgn x y| = 1 := by
    have := congrArg abs (sgn_mul_self x y)
    rw [abs_mul, abs_one] at this
    nlinarith [abs_nonneg (sgn x y)]
  rw [abs_sub_comm, h, abs_mul, hs1, one_mul, abs_le]
  omega

/-- From a site to a dimer between the layers `d + 1` sites further the chirality changes by at most
`d`, since the last step does not change it. -/
theorem IsState.abs_chirality_add_sub_le {X : ℕ} {s : Occupation (2 * m)} (hs : IsState X s)
    {x : ℕ} (hx : x < X) (y : ZMod (2 * m)) (d : ℕ) (h : 1 ≤ s.h x (y + (d + 1 : ℕ))) :
    |chirality s x (y + (d + 1 : ℕ)) - chirality s x y| ≤ d := by
  have h1 (k : ℕ) : |chirality s x (y + k) - chirality s x y| ≤ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 := hs.abs_step_le hx (y + k)
      rw [Nat.cast_succ, ← add_assoc]
      push_cast
      rw [abs_le] at ih h2 ⊢
      constructor <;> linarith [ih.1, ih.2, h2.1, h2.2]
  rw [Nat.cast_succ, ← add_assoc] at h ⊢
  have h2 := chirality_sub hs hx.le (y + d)
  rw [(hs.of_h h false).2.1, (hs.of_h h true).2.1, sub_self, mul_zero, sub_eq_zero] at h2
  rw [← h2]
  exact h1 d

/-- **Two dimers between the layers in one column** have chiralities that differ by less than half
the circumference. -/
theorem IsState.abs_chirality_sub_lt {X : ℕ} {s : Occupation (2 * m)} (hs : IsState X s)
    {x : ℕ} (hx : x < X) {y y' : ZMod (2 * m)} (h : 1 ≤ s.h x y) (h' : 1 ≤ s.h x y') :
    |chirality s x y - chirality s x y'| < m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  by_cases hy : y = y'
  · subst hy
    simpa using hm
  -- one of the two ways around the cylinder has at most `m` steps
  have key (y y' : ZMod (2 * m)) (h' : 1 ≤ s.h x y') (hy : y ≠ y') (hd : (y' - y).val ≤ m) :
      |chirality s x y' - chirality s x y| < m := by
    obtain ⟨d, hd'⟩ : ∃ d, (y' - y).val = d + 1 :=
      Nat.exists_eq_succ_of_ne_zero (by simpa [ZMod.val_eq_zero, sub_eq_zero] using Ne.symm hy)
    have e : y' = y + (d + 1 : ℕ) := by
      rw [← hd', ZMod.natCast_zmod_val]
      ring
    rw [e] at h' ⊢
    have := hs.abs_chirality_add_sub_le hx y d h'
    omega
  by_cases hd : (y' - y).val ≤ m
  · rw [abs_sub_comm]
    exact key y y' h' hy hd
  · refine key y' y h (Ne.symm hy) ?_
    have h1 : (y - y').val = 2 * m - (y' - y).val := by
      rw [← neg_sub y' y, ZMod.neg_val, ite_eq_right (sub_ne_zero.2 (Ne.symm hy))]
    omega

/-- The letters in one column commute. -/
theorem IsState.commute_letter {a : ℤ → G}
    (ha : ∀ φ ψ : ℤ, |φ - ψ| < m → Commute (a φ) (a ψ)) {X : ℕ} {s : Occupation (2 * m)}
    (hs : IsState X s) {x : ℕ} (hx : x < X) (y y' : ZMod (2 * m)) :
    Commute (letter a s x y) (letter a s x y') := by
  rcases Nat.eq_zero_or_pos (s.h x y) with h | h
  · rw [letter_eq_one a h]
    exact Commute.one_left _
  rcases Nat.eq_zero_or_pos (s.h x y') with h' | h'
  · rw [letter_eq_one a h']
    exact Commute.one_right _
  exact ((ha _ _ (hs.abs_chirality_sub_lt hx h h')).zpow_left _).zpow_right _

/-! ### The product of one column -/

omit [NeZero m] in
theorem pairwise_letter {a : ℤ → G} {s : Occupation (2 * m)} {x : ℕ}
    (h : ∀ y y', Commute (letter a s x y) (letter a s x y')) (t : Set (ZMod (2 * m))) :
    t.Pairwise (Function.onFun Commute (letter a s x)) := fun y _ y' _ _ ↦ h y y'

/-- The product of a column, for commuting letters, does not depend on the order. -/
theorem columnWord_eq_noncommProd (a : ℤ → G) (s : Occupation (2 * m)) (x : ℕ)
    (h : ∀ y y', Commute (letter a s x y) (letter a s x y')) :
    columnWord a s x = univ.noncommProd (letter a s x) (pairwise_letter h _) := by
  have hinj : ∀ i ∈ List.range (2 * m), ∀ j ∈ List.range (2 * m),
      ((i : ℕ) : ZMod (2 * m)) = j → i = j := fun i hi j hj e ↦ by
    have := congrArg ZMod.val e
    rwa [ZMod.val_natCast_of_lt (List.mem_range.1 hi),
      ZMod.val_natCast_of_lt (List.mem_range.1 hj)] at this
  let l : List (ZMod (2 * m)) := (List.range (2 * m)).map fun i : ℕ ↦ (i : ZMod (2 * m))
  have hl : l.Nodup := List.Nodup.map_on hinj List.nodup_range
  have hu : (univ : Finset (ZMod (2 * m))) = l.toFinset := by
    ext y
    simp only [mem_univ, List.mem_toFinset, true_iff, l, List.mem_map, List.mem_range]
    exact ⟨y.val, y.val_lt, ZMod.natCast_zmod_val y⟩
  have e : columnWord a s x = (l.map (letter a s x)).prod := by
    simp [columnWord, l, List.map_map, Function.comp_def]
  rw [e]
  have := Finset.noncommProd_toFinset l (letter a s x) (fun y _ y' _ _ ↦ h y y') hl
  rw [← this]
  congr 1
  exact hu.symm

/-- If two columns have the same letters except at `y`, where the second one has no dimer between
the layers, the letter at `y` can be taken out. -/
theorem columnWord_eq_mul {a : ℤ → G} {s s' : Occupation (2 * m)} {x : ℕ} (y : ZMod (2 * m))
    (h : ∀ y y', Commute (letter a s x y) (letter a s x y'))
    (h1 : letter a s' x y = 1) (h2 : ∀ y' ≠ y, letter a s' x y' = letter a s x y') :
    columnWord a s x = letter a s x y * columnWord a s' x := by
  have h' (z z' : ZMod (2 * m)) : Commute (letter a s' x z) (letter a s' x z') := by
    by_cases hz : z = y
    · rw [hz, h1]
      exact Commute.one_left _
    by_cases hz' : z' = y
    · rw [hz', h1]
      exact Commute.one_right _
    rw [h2 z hz, h2 z' hz']
    exact h z z'
  rw [columnWord_eq_noncommProd a s x h, columnWord_eq_noncommProd a s' x h',
    ← mul_noncommProd_erase univ (mem_univ y) (letter a s x),
    ← mul_noncommProd_erase univ (mem_univ y) (letter a s' x), h1, one_mul]
  congr 1
  exact noncommProd_congr rfl (fun z hz ↦ (h2 z (ne_of_mem_erase hz)).symm) _

omit [NeZero m] in
theorem columnWord_congr {a : ℤ → G} {s s' : Occupation (2 * m)} {x : ℕ}
    (h : ∀ y, letter a s x y = letter a s' x y) : columnWord a s x = columnWord a s' x := by
  simp only [columnWord, h]

/-! ### Conservation -/

/-- **The flips conserve the ordered word.** -/
theorem Flip.word_eq {a : ℤ → G} (ha : ∀ φ ψ : ℤ, |φ - ψ| < m → Commute (a φ) (a ψ)) {X : ℕ}
    {s s' : Occupation (2 * m)} (h : Flip s s') (hs : IsState X s) (hs' : IsState X s') :
    word a X s = word a X s' := by
  have H {k : ℕ} (hk : k < X) := hs.commute_letter ha hk
  induction h with
  | layer c z x y =>
    set s := add c (add (dimerA z x y) (dimerA z x (y + 1))) with hsd
    set s' := add c (add (dimerB z x y) (dimerB z (x + 1) y)) with hsd'
    have hb : 1 ≤ s'.b z (x + 1) y := by simp [hsd', add, dimerB]
    have hx : x + 1 < X := by
      by_contra hx
      have := hs'.b_eq_zero z (x + 1) y (not_lt.1 hx)
      omega
    have hh : s'.h (x + 1) y = 0 := by
      have := hs'.sum_eq_one z (x + 1) y hx
      omega
    have hh' (k : ℕ) (l : ZMod (2 * m)) : s.h k l = s'.h k l := rfl
    rw [word, word]
    congr 2
    funext k
    refine columnWord_congr fun l ↦ ?_
    by_cases hk : k = x + 1 ∧ l = y
    · rw [hk.1, hk.2, letter_eq_one a hh, letter_eq_one a ((hh' _ _).trans hh)]
    · rw [letter, letter, hh', ← chirality_layer c z x y k l hk]
  | along c x y =>
    set s := add c (add (dimerH x y) (dimerH (x + 1) y)) with hsd
    set s' := add c (add (dimerA false x y) (dimerA true x y)) with hsd'
    have hc (k : ℕ) (l : ZMod (2 * m)) : chirality s k l = chirality s' k l := rfl
    have h1 : 1 ≤ s.h x y := by simp [hsd, add, dimerH]
    have h2 : 1 ≤ s.h (x + 1) y := by simp [hsd, add, dimerH]
    have hx : x + 1 < X := by
      by_contra hx
      have := hs.h_eq_zero (x + 1) y (not_lt.1 hx)
      omega
    have h3 : chirality s (x + 1) y = chirality s x y := by
      rw [chirality, sum_range_succ, ← chirality, crossing, (hs.of_h h1 false).2.2.1,
        (hs.of_h h1 true).2.2.1]
      simp
    have g1 : s.h x y = 1 := by have := hs.sum_eq_one false x y (by omega); omega
    have g2 : s.h (x + 1) y = 1 := by have := hs.sum_eq_one false (x + 1) y hx; omega
    have c0 : s.h x y = c.h x y + 1 := by simp [hsd, add, dimerH]
    have c1 : s.h (x + 1) y = c.h (x + 1) y + 1 := by simp [hsd, add, dimerH]
    have e0 : s'.h x y = 0 := by
      have : s'.h x y = c.h x y := by simp [hsd', add, dimerA]
      omega
    have e1 : s'.h (x + 1) y = 0 := by
      have : s'.h (x + 1) y = c.h (x + 1) y := by simp [hsd', add, dimerA]
      omega
    have eo (k : ℕ) (l : ZMod (2 * m)) (hl : ¬((k = x ∨ k = x + 1) ∧ l = y)) :
        letter a s' k l = letter a s k l := by
      have hl1 : ¬(k = x ∧ l = y) := fun e ↦ hl ⟨.inl e.1, e.2⟩
      have hl2 : ¬(k = x + 1 ∧ l = y) := fun e ↦ hl ⟨.inr e.1, e.2⟩
      have : s'.h k l = s.h k l := by simp [hsd, hsd', add, dimerA, dimerH, hl1, hl2]
      rw [letter, letter, this, hc]
    have f0 := columnWord_eq_mul (a := a) (s' := s') y (H (show x < X by omega))
      (letter_eq_one a e0) fun l hl ↦ eo x l fun e ↦ hl e.2
    have f1 := columnWord_eq_mul (a := a) (s' := s') y (H hx) (letter_eq_one a e1)
      fun l hl ↦ eo (x + 1) l fun e ↦ hl e.2
    -- the letter at `y` commutes with its column
    have hcomm : columnWord a s x = columnWord a s' x * letter a s x y := by
      rw [f0]
      have : Commute (letter a s x y) (columnWord a s x) := by
        refine Commute.list_prod_right _ _ fun g hg ↦ ?_
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 hg
        exact H (show x < X by omega) _ _
      rw [f0] at this
      have t := this.eq
      rw [mul_assoc] at t
      exact mul_left_cancel t
    have hinv : letter a s x y * letter a s (x + 1) y = 1 := by
      rw [letter, letter, h3, g1, g2, ← zpow_add, sgn_succ]
      simp
    have hpair : columnWord a s x * columnWord a s (x + 1) =
        columnWord a s' x * columnWord a s' (x + 1) := by
      rw [hcomm, f1, mul_assoc, ← mul_assoc (letter a s x y), hinv, one_mul]
    have hlow : word a x s = word a x s' := by
      rw [word, word]
      congr 1
      refine List.map_congr_left fun k hk ↦ columnWord_congr fun l ↦ (eo k l ?_).symm
      have := List.mem_range.1 hk
      omega
    have hall (n : ℕ) : word a (x + 1 + 1 + n) s = word a (x + 1 + 1 + n) s' := by
      induction n with
      | zero =>
        rw [add_zero, word_succ, word_succ, word_succ, word_succ, mul_assoc, mul_assoc, hpair, hlow]
      | succ n ih =>
        rw [← add_assoc, word_succ, word_succ, ih]
        congr 1
        exact columnWord_congr fun l ↦ (eo _ l (by omega)).symm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show x + 1 + 1 ≤ X by omega)
    exact hall n
  | around c x y =>
    set s := add c (add (dimerH x y) (dimerH x (y + 1))) with hsd
    set s' := add c (add (dimerB false x y) (dimerB true x y)) with hsd'
    have hc' (k : ℕ) (l : ZMod (2 * m)) : crossing s k l = crossing s' k l := by
      simp only [crossing, hsd, hsd', add, dimerH, dimerB, true_and]
      push_cast
      ring
    have hc (k : ℕ) (l : ZMod (2 * m)) : chirality s k l = chirality s' k l :=
      sum_congr rfl fun _ _ ↦ hc' _ _
    have hy : y + 1 ≠ y := by
      intro e
      have h1 := congrArg (sgn x) e
      rw [sgn_add_one] at h1
      have := sgn_mul_self x y
      have h0 : sgn x y = 0 := by omega
      rw [h0] at this
      simp at this
    have h1 : 1 ≤ s.h x y := by
      simp only [hsd, add, dimerH, true_and, ite_true]
      omega
    have h2 : 1 ≤ s.h x (y + 1) := by
      simp only [hsd, add, dimerH, true_and, ite_true]
      omega
    have hx : x < X := by
      by_contra hx
      have := hs.h_eq_zero x (y + 1) (not_lt.1 hx)
      omega
    have h3 : chirality s x (y + 1) = chirality s x y := by
      have := chirality_sub hs hx.le y
      rw [(hs.of_h h2 false).2.1, (hs.of_h h2 true).2.1, sub_self, mul_zero] at this
      exact (sub_eq_zero.1 this).symm
    have g1 : s.h x y = 1 := by have := hs.sum_eq_one false x y hx; omega
    have g2 : s.h x (y + 1) = 1 := by have := hs.sum_eq_one false x (y + 1) hx; omega
    have e0 : s'.h x y = 0 := by
      have c0 : s.h x y = c.h x y + 1 := by simp [hsd, add, dimerH, hy.symm]
      have : s'.h x y = c.h x y := by simp [hsd', add, dimerB]
      omega
    have e1 : s'.h x (y + 1) = 0 := by
      have c1 : s.h x (y + 1) = c.h x (y + 1) + 1 := by simp [hsd, add, dimerH, hy]
      have : s'.h x (y + 1) = c.h x (y + 1) := by simp [hsd', add, dimerB]
      omega
    have eo (k : ℕ) (l : ZMod (2 * m)) (hl : ¬(k = x ∧ (l = y ∨ l = y + 1))) :
        letter a s' k l = letter a s k l := by
      have hl1 : ¬(k = x ∧ l = y) := fun e ↦ hl ⟨e.1, .inl e.2⟩
      have hl2 : ¬(k = x ∧ l = y + 1) := fun e ↦ hl ⟨e.1, .inr e.2⟩
      have : s'.h k l = s.h k l := by simp [hsd, hsd', add, dimerB, dimerH, hl1, hl2]
      rw [letter, letter, this, hc]
    have hinv : letter a s x y * letter a s x (y + 1) = 1 := by
      rw [letter, letter, h3, g1, g2, ← zpow_add, sgn_add_one]
      simp
    have hcol : columnWord a s x = columnWord a s' x := by
      -- remove the two letters one after the other
      let t : Occupation (2 * m) :=
        { a := s.a, b := s.b, h := fun k l ↦ if k = x ∧ l = y then 0 else s.h k l }
      have t0 : letter a t x y = 1 := letter_eq_one a (by simp [t])
      have t1 (l : ZMod (2 * m)) (hl : l ≠ y) : letter a t x l = letter a s x l := by
        have : t.h x l = s.h x l := by simp [t, hl]
        rw [letter, letter, this]
        rfl
      have ht (l l' : ZMod (2 * m)) : Commute (letter a t x l) (letter a t x l') := by
        by_cases hl : l = y
        · rw [hl, t0]; exact Commute.one_left _
        by_cases hl' : l' = y
        · rw [hl', t0]; exact Commute.one_right _
        rw [t1 l hl, t1 l' hl']
        exact H hx _ _
      rw [columnWord_eq_mul (s' := t) y (H hx) t0 t1,
        columnWord_eq_mul (s' := s') (y + 1) ht (letter_eq_one a e1), t1 _ hy, ← mul_assoc, hinv,
        one_mul]
      intro l hl
      by_cases hl' : l = y
      · rw [hl', t0, letter_eq_one a e0]
      · rw [t1 l hl', eo x l (by tauto)]
    rw [word, word]
    congr 2
    funext k
    by_cases hk : k = x
    · rw [hk, hcol]
    · exact columnWord_congr fun l ↦ (eo k l fun e ↦ hk e.1).symm

/-- **The ordered word is the same in a fragment.** -/
theorem Connected.word_eq {a : ℤ → G} (ha : ∀ φ ψ : ℤ, |φ - ψ| < m → Commute (a φ) (a ψ)) {X : ℕ}
    {s s' : State X (2 * m)} (h : Connected X s s') : word a X s.val = word a X s'.val := by
  induction h with
  | rel s s' h => exact h.word_eq ha s.property s'.property
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

end LGT.BilayerDimer
