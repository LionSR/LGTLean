/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BilayerDimer.Columns
import LGTLean.Models.BilayerDimer.WordCount
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Closed windows in the columns of the bilayer dimer model

The finite facts on the cylinder of circumference 4 that are used in
`LGTLean/Models/BilayerDimer/LargestFragment.lean`:

* The set of sites with a dimer to the next column has as many sites of one sublattice as of the
  other (`Balanced`), and from every such set two columns lead to the empty set and back
  (`exists_closing`, `exists_opening`).
* There are eight closed sequences of 18 columns (`windowCols`) whose elements in the group
  `ShiftGroup` are the eight words of `windowWord`. They play ping-pong (`pingPong_shiftWord`).
-/

open Finset

namespace LGT.BilayerDimer

/-! ### Two columns lead to the empty set -/

/-- As many sites of one sublattice as of the other. -/
def Balanced (m : Mask) : Prop :=
  (m false 0).toNat + (m false 2).toNat + (m true 1).toNat + (m true 3).toNat =
    (m false 1).toNat + (m false 3).toNat + (m true 0).toNat + (m true 2).toNat

instance (m : Mask) : Decidable (Balanced m) := by unfold Balanced; infer_instance

theorem Balanced.of_fits {m : Mask} {c : Col} (hm : Balanced m) (h : Fits m c) :
    Balanced c.1 := by
  have e0 : (0 - 1 : ZMod 4) = 3 := by decide
  have e1 : (1 - 1 : ZMod 4) = 0 := by decide
  have e2 : (2 - 1 : ZMod 4) = 1 := by decide
  have e3 : (3 - 1 : ZMod 4) = 2 := by decide
  have f0 := h false 0
  have f1 := h false 1
  have f2 := h false 2
  have f3 := h false 3
  have t0 := h true 0
  have t1 := h true 1
  have t2 := h true 2
  have t3 := h true 3
  rw [e0] at f0 t0
  rw [e1] at f1 t1
  rw [e2] at f2 t2
  rw [e3] at f3 t3
  unfold Balanced at hm ⊢
  omega

theorem Balanced.of_isPath {m : Mask} {q : List Col} (hm : Balanced m) (h : IsPath m q) :
    Balanced (endMask m q) := by
  induction q generalizing m with
  | nil => exact hm
  | cons c q ih => exact ih (hm.of_fits h.1) h.2

theorem balanced_noMask : Balanced noMask := by decide

/-- The mask with the given sites. -/
def maskMk (b : Fin 8 → Bool) : Mask := fun z y ↦
  b ⟨y.val + if z then 4 else 0, by have := y.val_lt; split_ifs <;> omega⟩

/-- A column from the bits of a number. -/
def colOfNat (n : ℕ) : Col :=
  (fun z y ↦ n.testBit (y.val + if z then 4 else 0),
    fun z y ↦ n.testBit (8 + y.val + if z then 4 else 0), fun y ↦ n.testBit (16 + y.val))

/-- For the balanced masks, two columns that lead to the empty set. -/
def closingTable : List (ℕ × ℕ) :=
  [(255, 0), (0, 0), (0, 0), (252, 256), (0, 0), (0, 0), (249, 512), (0, 0), (0, 0), (246, 2048),
    (0, 0), (0, 0), (243, 1024), (0, 0), (0, 0), (240, 1280), (0, 0), (238, 65536), (0, 0),
    (0, 0), (16427, 294912), (0, 0), (0, 0), (232, 66048), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (226, 66560), (0, 0), (0, 0), (0, 0), (0, 0), (221, 131072), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (16407, 532480), (0, 0), (0, 0), (212, 133120), (0, 0), (0, 0),
    (209, 132096), (0, 0), (207, 4096), (0, 0), (0, 0), (204, 4352), (0, 0), (0, 0), (201, 4608),
    (0, 0), (0, 0), (198, 6144), (0, 0), (0, 0), (195, 5120), (0, 0), (0, 0), (192, 5376),
    (0, 0), (4238, 73728), (0, 0), (0, 0), (187, 262144), (0, 0), (0, 0), (184, 262400), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (178, 264192), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (170, 327680), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (159, 8192), (0, 0), (0, 0), (156, 8448), (0, 0), (0, 0),
    (153, 8704), (0, 0), (0, 0), (150, 10240), (0, 0), (0, 0), (147, 9216), (0, 0), (0, 0),
    (144, 9472), (0, 0), (142, 73728), (0, 0), (0, 0), (139, 266240), (0, 0), (0, 0),
    (136, 266496), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (130, 268288), (0, 0), (0, 0), (0, 0),
    (0, 0), (8221, 147456), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (119, 524288), (0, 0),
    (0, 0), (116, 524544), (0, 0), (0, 0), (113, 524800), (0, 0), (111, 32768), (0, 0), (0, 0),
    (108, 33024), (0, 0), (0, 0), (105, 33280), (0, 0), (0, 0), (102, 34816), (0, 0), (0, 0),
    (99, 33792), (0, 0), (0, 0), (96, 34048), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (85, 655360), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (77, 163840), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (71, 528384), (0, 0), (0, 0),
    (68, 528640), (0, 0), (0, 0), (65, 528896), (0, 0), (63, 16384), (0, 0), (0, 0), (60, 16640),
    (0, 0), (0, 0), (57, 16896), (0, 0), (0, 0), (54, 18432), (0, 0), (0, 0), (51, 17408),
    (0, 0), (0, 0), (48, 17664), (0, 0), (46, 81920), (0, 0), (0, 0), (43, 294912), (0, 0),
    (0, 0), (40, 295168), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (34, 296960), (0, 0), (0, 0),
    (0, 0), (0, 0), (29, 147456), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (23, 532480), (0, 0),
    (0, 0), (20, 532736), (0, 0), (0, 0), (17, 532992), (0, 0), (15, 20480), (0, 0), (0, 0),
    (12, 20736), (0, 0), (0, 0), (9, 20992), (0, 0), (0, 0), (6, 22528), (0, 0), (0, 0),
    (3, 21504), (0, 0), (0, 0), (0, 21760)]

/-- The position of a mask in the table. -/
def maskCode (m : Mask) : ℕ :=
  (m false 0).toNat + 2 * (m false 1).toNat + 4 * (m false 2).toNat + 8 * (m false 3).toNat +
    16 * (m true 0).toNat + 32 * (m true 1).toNat + 64 * (m true 2).toNat + 128 * (m true 3).toNat

/-- Two columns that lead to the empty set. -/
def closing (m : Mask) : List Col :=
  let e := closingTable.getD (maskCode m) (0, 0)
  [colOfNat e.1, colOfNat e.2]

/-- The mask with the given sites. -/
def maskOfBits (a b c d a' b' c' d' : Bool) : Mask := fun z y ↦
  if z then (if y = 0 then a' else if y = 1 then b' else if y = 2 then c' else d')
  else (if y = 0 then a else if y = 1 then b else if y = 2 then c else d)

theorem maskOfBits_eq (m : Mask) : m = maskOfBits (m false 0) (m false 1) (m false 2) (m false 3)
    (m true 0) (m true 1) (m true 2) (m true 3) := by
  funext z y
  have hy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by revert y; decide
  cases z <;> rcases hy with rfl | rfl | rfl | rfl <;> rfl

set_option maxRecDepth 100000 in
theorem closing_spec : ∀ a b c d a' b' c' d' : Bool, Balanced (maskOfBits a b c d a' b' c' d') →
    IsPath (maskOfBits a b c d a' b' c' d') (closing (maskOfBits a b c d a' b' c' d')) ∧
      endMask (maskOfBits a b c d a' b' c' d') (closing (maskOfBits a b c d a' b' c' d')) =
        noMask := by decide

/-- From every balanced mask two columns lead to the empty mask. -/
theorem exists_closing {m : Mask} (hm : Balanced m) : ∃ q ∈ paths 2 m, endMask m q = noMask := by
  have h := closing_spec (m false 0) (m false 1) (m false 2) (m false 3)
    (m true 0) (m true 1) (m true 2) (m true 3)
  rw [← maskOfBits_eq] at h
  exact ⟨closing m, mem_paths_of rfl (h hm).1, (h hm).2⟩

/-- The condition on a column does not change by a reflection. -/
theorem Fits.symm {m : Mask} {c : Col} (h : Fits m c) : Fits c.1 (m, c.2) := by
  intro z y
  have := h z y
  dsimp only
  omega

/-- From the empty mask two columns lead to every balanced mask. -/
theorem exists_opening {m : Mask} (hm : Balanced m) :
    ∃ q ∈ paths 2 noMask, endMask noMask q = m := by
  obtain ⟨q, hq, he⟩ := exists_closing hm
  obtain ⟨hl, hq⟩ := mem_paths.1 hq
  obtain ⟨c, d, rfl⟩ := List.length_eq_two.1 hl
  have hd : d.1 = noMask := he
  have h1 : Fits noMask (c.1, d.2) := by
    have := hq.2.1.symm
    rwa [hd] at this
  have h2 : IsPath noMask [(c.1, d.2), (m, c.2)] := And.intro h1 (And.intro hq.1.symm trivial)
  exact ⟨[(c.1, d.2), (m, c.2)], mem_paths_of rfl h2, rfl⟩

/-! ### The group with the shift -/

/-- The shift of the copies of the free group. -/
def shiftAut : Multiplicative ℤ →* MulAut (ℤ → FreeGroup Bool) where
  toFun n :=
    { toFun := fun g φ ↦ g (φ - n.toAdd)
      invFun := fun g φ ↦ g (φ + n.toAdd)
      left_inv := fun g ↦ by funext φ; simp
      right_inv := fun g ↦ by funext φ; simp
      map_mul' := fun _ _ ↦ rfl }
  map_one' := by ext g φ; simp
  map_mul' n n' := by
    ext g φ
    change g (φ - (n.toAdd + n'.toAdd)) = g (φ - n.toAdd - n'.toAdd)
    rw [sub_sub]

/-- The letters `a_φ` together with an element `t` such that `t a_φ = a_{φ+1} t`. -/
abbrev ShiftGroup : Type := (ℤ → FreeGroup Bool) ⋊[shiftAut] Multiplicative ℤ

/-- The letter `a_φ`. -/
def shiftLetter (φ : ℤ) : ShiftGroup := SemidirectProduct.inl (allLetters φ)

/-- The shift `t`. -/
def shift : ShiftGroup := SemidirectProduct.inr (Multiplicative.ofAdd 1)

theorem shift_mul_letter (φ : ℤ) : shift * shiftLetter φ = shiftLetter (φ + 1) * shift := by
  have h : shiftAut (Multiplicative.ofAdd 1) (allLetters φ) = allLetters (φ + 1) := by
    funext χ
    change freeLetter (φ - (χ - 1)) = freeLetter (φ + 1 - χ)
    congr 1
    ring
  rw [shift, shiftLetter, shiftLetter, ← h, SemidirectProduct.inl_aut, map_inv,
    inv_mul_cancel_right]

theorem commute_shiftLetter (φ ψ : ℤ) (h : |φ - ψ| < (2 : ℕ)) :
    Commute (shiftLetter φ) (shiftLetter ψ) :=
  (commute_allLetters φ ψ h).map SemidirectProduct.inl

/-- The word of a window. -/
def shiftWord : Bool × Bool × Bool → ShiftGroup :=
  signedWord (shiftLetter 1 * (shiftLetter 0)⁻¹) (shiftLetter (-1) * (shiftLetter 0)⁻¹)

theorem shiftWord_eq (b : Bool × Bool × Bool) :
    shiftWord b = SemidirectProduct.inl (windowWord 0 b) := by
  obtain ⟨a, b, c⟩ := b
  simp only [shiftWord, windowWord, signedWord, shiftLetter, zero_add, zero_sub]
  cases a <;> cases b <;> cases c <;> simp [signed]

theorem pingPong_shiftWord : PingPong shiftWord := by
  obtain ⟨A, B, hA, hB, h⟩ := pingPong_windowWord 0
  refine ⟨fun i ↦ {g | g.left ∈ A i}, fun i ↦ {g | g.left ∈ B i}, fun i j g ↦ hA i j _,
    fun i j g ↦ hB i j _, fun i g hg ↦ ?_⟩
  have := h i g.left hg
  simpa [shiftWord_eq] using this

/-! ### The windows -/

/-- The three columns of a closed piece, see `pair`. -/
def pieceCols (v : Bool) : List Col :=
  (List.range 3).map fun j ↦
    (fun z y ↦ decide (baseA (xor z v) j (y + if v then 1 else 0) ≠ 0),
      fun z y ↦ decide (baseB (xor z v) j (y + if v then 1 else 0) ≠ 0),
      fun y ↦ decide (baseH j (y + if v then 1 else 0) ≠ 0))

/-- The 18 columns of a window. -/
def windowCols (b : Bool × Bool × Bool) : List Col :=
  pieceCols (!b.1) ++ (pieceCols b.2.1 ++ (pieceCols (!b.2.2) ++
    (pieceCols b.1 ++ (pieceCols (!b.2.1) ++ pieceCols b.2.2))))

theorem piece_spec : ∀ v, IsPath noMask (pieceCols v) ∧ endMask noMask (pieceCols v) = noMask ∧
    (pieceCols v).length = 3 := by decide

theorem windowCols_mem (b : Bool × Bool × Bool) :
    windowCols b ∈ paths 18 noMask ∧ endMask noMask (windowCols b) = noMask := by
  have h1 (v : Bool) := (piece_spec v).1
  have h2 (v : Bool) := (piece_spec v).2.1
  have h3 (v : Bool) := (piece_spec v).2.2
  refine ⟨mem_paths_of (by simp [windowCols, h3]) ?_, ?_⟩
  · simp only [windowCols, isPath_append, h1, h2, and_self]
  · simp only [windowCols, endMask_append, h2]

section Piece

variable {H : Type*} [Group H] (a : ℤ → H) (t : H)

theorem columnElt_eq {e : Bool} {m : Mask} {c : Col} (L : List (ℤ × ℤ))
    (h : ((List.range 4).map fun y : ℕ ↦
      (relChirality e m y, colSgn e y * ((c.2.2 y).toNat : ℤ))).filter (fun p ↦ p.2 ≠ 0) = L)
    (h0 : columnShift e c = 0) : columnElt a t e m c = (L.map fun p ↦ a p.1 ^ p.2).prod := by
  have gen (l : List (ℤ × ℤ)) : (l.map fun p ↦ a p.1 ^ p.2).prod =
      ((l.filter fun p ↦ p.2 ≠ 0).map fun p ↦ a p.1 ^ p.2).prod := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      by_cases hp : p.2 = 0
      · rw [List.filter_cons_of_neg (by simp [hp]), List.map_cons, List.prod_cons, ih, hp]
        simp
      · rw [List.filter_cons_of_pos (by simp [hp]), List.map_cons, List.map_cons,
          List.prod_cons, List.prod_cons, ih]
  rw [columnElt, h0, zpow_zero, mul_one, columnLetters, ← h, ← gen, List.map_map]
  rfl

theorem pathElt_piece (h1 : Commute (a 1) (a 0)) (h2 : Commute (a (-1)) (a 0)) (v : Bool) :
    pathElt a t false noMask (pieceCols v) = signed (a 1 * (a 0)⁻¹) (!v) ∧
      pathElt a t true noMask (pieceCols v) = signed (a (-1) * (a 0)⁻¹) v := by
  have h1' := h1.inv_left
  have h2' := h2.inv_left
  constructor <;> cases v <;>
    simp only [pieceCols, List.range, List.range.loop, List.map, pathElt]
  · rw [columnElt_eq a t [] (by decide) (by decide),
      columnElt_eq a t [(1, 1)] (by decide) (by decide),
      columnElt_eq a t [(0, -1)] (by decide) (by decide)]
    simp [signed]
  · rw [columnElt_eq a t [] (by decide) (by decide),
      columnElt_eq a t [(1, -1)] (by decide) (by decide),
      columnElt_eq a t [(0, 1)] (by decide) (by decide)]
    simp [signed, h1'.eq]
  · rw [columnElt_eq a t [] (by decide) (by decide),
      columnElt_eq a t [(-1, -1)] (by decide) (by decide),
      columnElt_eq a t [(0, 1)] (by decide) (by decide)]
    simp [signed, h2'.eq]
  · rw [columnElt_eq a t [] (by decide) (by decide),
      columnElt_eq a t [(-1, 1)] (by decide) (by decide),
      columnElt_eq a t [(0, -1)] (by decide) (by decide)]
    simp [signed]

end Piece

/-- **The elements of the windows** are the eight words. -/
theorem pathElt_windowCols (b : Bool × Bool × Bool) :
    pathElt shiftLetter shift false noMask (windowCols b) = shiftWord b := by
  have h (v : Bool) := pathElt_piece shiftLetter shift
    (commute_shiftLetter 1 0 (by norm_num)) (commute_shiftLetter (-1) 0 (by norm_num)) v
  have h2 (v : Bool) := (piece_spec v).2.1
  have h3 (v : Bool) := (piece_spec v).2.2
  simp [windowCols, pathElt_append, h2, h3, h, shiftWord, signedWord]

end LGT.BilayerDimer
