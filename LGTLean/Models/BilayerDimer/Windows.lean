/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BilayerDimer.Columns
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Closed windows in the columns of the bilayer dimer model

The local facts on a cylinder of even circumference `2 r ≥ 4` that are used in
`LGTLean/Models/BilayerDimer/LargestFragment.lean`:

* From every set of sites with a dimer to the next column that occurs in a state (`Reachable`), a
  fixed even number `closingLength r` of columns leads to the empty set, and back
  (`exists_closing`, `exists_opening`). The way back is the reflected way, so no list of the sets
  is needed.
* There is a closed sequence of three columns without flux with the word `a_1 a_0⁻¹`
  (`pathElt_piece`). With `r` winding loops before and after it the word is `a_{r+1} a_r⁻¹`.
* The letters `a_1` and `a_{r+1}` need not commute. So eight closed sequences of columns of the same
  length (`windowCols`) have the elements `w w`, for the words `w` of three letters in two free
  generators (`closedPath_windowCols`). They play ping-pong (`pingPong_shiftWord`).
-/

open Finset

namespace LGT.BilayerDimer

open CubicDimer (parity)

variable {r : ℕ}

/-! ### The empty set can be reached -/

/-- The condition on a column does not change by a reflection. -/
theorem Fits.symm {m : Mask r} {c : Col r} (h : Fits m c) : Fits c.1 (m, c.2) := by
  intro z y
  have := h z y
  dsimp only
  omega

/-- The reflected sequence of columns. -/
theorem IsPath.reverse {m : Mask r} {q : List (Col r)} (hq : IsPath m q) :
    ∃ q' : List (Col r), q'.length = q.length ∧ IsPath (endMask m q) q' ∧
      endMask (endMask m q) q' = m := by
  induction q generalizing m with
  | nil => exact ⟨[], rfl, trivial, rfl⟩
  | cons c q ih =>
    obtain ⟨q', h1, h2, h3⟩ := ih hq.2
    refine ⟨q' ++ [(m, c.2)], by simp [h1], ?_, ?_⟩
    · rw [isPath_append]
      refine And.intro h2 (And.intro ?_ trivial)
      change Fits (endMask (endMask c.1 q) q') _
      rw [h3]
      exact hq.1.symm
    · rw [endMask_append]
      rfl

/-- The set of sites occurs in a state. -/
def Reachable (m : Mask r) : Prop := ∃ q, IsPath noMask q ∧ endMask noMask q = m

theorem reachable_noMask : Reachable (noMask : Mask r) := ⟨[], trivial, rfl⟩

theorem Reachable.of_isPath {m : Mask r} {q : List (Col r)} (hm : Reachable m)
    (h : IsPath m q) : Reachable (endMask m q) := by
  obtain ⟨p, hp, rfl⟩ := hm
  exact ⟨p ++ q, (isPath_append _ _ _).2 (And.intro hp h), endMask_append _ _ _⟩

/-- The column with dimers between the layers only. -/
def fullCol : Col r := (noMask, noMask, fun _ ↦ true)

theorem fits_fullCol : Fits (noMask : Mask r) fullCol := by
  intro z y
  simp [fullCol, noMask]

theorem isPath_replicate (k : ℕ) : IsPath (noMask : Mask r) (List.replicate k fullCol) ∧
    endMask (noMask : Mask r) (List.replicate k fullCol) = noMask := by
  induction k with
  | zero => exact ⟨trivial, rfl⟩
  | succ k ih => exact ⟨And.intro fits_fullCol ih.1, ih.2⟩

variable [NeZero r]

theorem exists_uniform_closing (r : ℕ) [NeZero r] : ∃ R : ℕ, ∀ m : Mask r, Reachable m →
    ∃ q, q.length = 2 * R ∧ IsPath m q ∧ endMask m q = noMask := by
  classical
  have h (m : Mask r) : ∃ k : ℕ, Reachable m →
      ∃ q, q.length = k ∧ IsPath m q ∧ endMask m q = noMask := by
    by_cases hm : Reachable m
    · obtain ⟨p, hp, rfl⟩ := hm
      obtain ⟨q, -, h2, h3⟩ := hp.reverse
      exact ⟨q.length, fun _ ↦ ⟨q, rfl, h2, h3⟩⟩
    · exact ⟨0, fun h ↦ absurd h hm⟩
  choose k hk using h
  refine ⟨univ.sup k, fun m hm ↦ ?_⟩
  obtain ⟨q, h1, h2, h3⟩ := hk m hm
  have hle : k m ≤ univ.sup k := le_sup (mem_univ m)
  obtain ⟨h4, h5⟩ := isPath_replicate (r := r) (2 * univ.sup k - k m)
  refine ⟨q ++ List.replicate (2 * univ.sup k - k m) fullCol, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_replicate, h1]
    omega
  · rw [isPath_append, h3]
    exact And.intro h2 h4
  · rw [endMask_append, h3, h5]

/-- A number of columns that suffices to come back to the empty set. -/
noncomputable def closingLength (r : ℕ) [NeZero r] : ℕ :=
  2 * Classical.choose (exists_uniform_closing r)

theorem even_closingLength : Even (closingLength r) := even_two_mul _

theorem exists_closing {m : Mask r} (hm : Reachable m) :
    ∃ q ∈ paths (closingLength r) m, endMask m q = noMask := by
  obtain ⟨q, h1, h2, h3⟩ := Classical.choose_spec (exists_uniform_closing r) m hm
  exact ⟨q, mem_paths_of h1 h2, h3⟩

theorem exists_opening {m : Mask r} (hm : Reachable m) :
    ∃ q ∈ paths (closingLength r) noMask, endMask noMask q = m := by
  obtain ⟨q, hq, h3⟩ := exists_closing hm
  obtain ⟨h1, h2⟩ := mem_paths.1 hq
  obtain ⟨q', h4, h5, h6⟩ := h2.reverse
  rw [h3] at h5 h6
  exact ⟨q', mem_paths_of (h4.trans h1) h5, h6⟩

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

/-- Two letters that do not commute, `a_1` and `a_{r+1}`; the other letters are left out. -/
def generatorLetter (r : ℕ) (φ : ℤ) : FreeGroup Bool :=
  if φ = 1 then FreeGroup.of true else if φ = r + 1 then FreeGroup.of false else 1

omit [NeZero r] in
theorem commute_generatorLetter {φ ψ : ℤ} (h : |φ - ψ| < r) :
    Commute (generatorLetter r φ) (generatorLetter r ψ) := by
  rw [abs_lt] at h
  unfold generatorLetter
  split_ifs
  all_goals first
    | exact Commute.refl _
    | exact Commute.one_left _
    | exact Commute.one_right _
    | (exfalso; omega)

/-- The letter `a_ψ`, with one copy of the free group for every shift. -/
def copiesLetter (r : ℕ) (ψ : ℤ) : ℤ → FreeGroup Bool := fun φ ↦ generatorLetter r (ψ - φ)

/-- The letter `a_φ` in the group with the shift. -/
def shiftLetter (r : ℕ) (φ : ℤ) : ShiftGroup := SemidirectProduct.inl (copiesLetter r φ)

/-- The shift `t`. -/
def shift : ShiftGroup := SemidirectProduct.inr (Multiplicative.ofAdd 1)

omit [NeZero r] in
theorem shift_mul_letter (φ : ℤ) : shift * shiftLetter r φ = shiftLetter r (φ + 1) * shift := by
  have h : shiftAut (Multiplicative.ofAdd 1) (copiesLetter r φ) = copiesLetter r (φ + 1) := by
    funext χ
    change generatorLetter r (φ - (χ - 1)) = generatorLetter r (φ + 1 - χ)
    congr 1
    ring
  rw [shift, shiftLetter, shiftLetter, ← h, SemidirectProduct.inl_aut, map_inv,
    inv_mul_cancel_right]

omit [NeZero r] in
/-- The letters fulfil the condition of `Connected.word_eq`. -/
theorem commute_shiftLetter (φ ψ : ℤ) (h : |φ - ψ| < r) :
    Commute (shiftLetter r φ) (shiftLetter r ψ) := by
  have h1 : Commute (copiesLetter r φ) (copiesLetter r ψ) :=
    funext fun χ ↦ commute_generatorLetter (r := r) (φ := φ - χ) (ψ := ψ - χ)
      (by rwa [sub_sub_sub_cancel_right])
  exact h1.map SemidirectProduct.inl

/-- The element of a piece: `a_1 a_0⁻¹`, or the same shifted by `r`. -/
def pieceElt (r : ℕ) (b : Bool) : ShiftGroup :=
  if b then shiftLetter r 1 * (shiftLetter r 0)⁻¹
  else shift ^ (r : ℤ) * (shiftLetter r 1 * (shiftLetter r 0)⁻¹) * shift ^ (-(r : ℤ))

/-- The element of a window. -/
def shiftWord (r : ℕ) (b : Bool × Bool × Bool) : ShiftGroup :=
  pieceElt r b.1 * (pieceElt r b.2.1 * (pieceElt r b.2.2 *
    (pieceElt r b.1 * (pieceElt r b.2.1 * pieceElt r b.2.2))))

omit [NeZero r] in
theorem exists_pieceElt (hr : 2 ≤ r) (b : Bool) :
    ∃ g : ℤ → FreeGroup Bool, pieceElt r b = SemidirectProduct.inl g ∧ g 0 = FreeGroup.of b := by
  have h0 : generatorLetter r 0 = 1 := by
    rw [generatorLetter, ite_eq_right (by norm_num), ite_eq_right (by omega)]
  have h1 : generatorLetter r 1 = FreeGroup.of true := by rw [generatorLetter, ite_eq_left rfl]
  have h2 : generatorLetter r r = 1 := by
    rw [generatorLetter, ite_eq_right (by omega), ite_eq_right (by omega)]
  have h3 : generatorLetter r (1 + r) = FreeGroup.of false := by
    rw [generatorLetter, ite_eq_right (by omega), ite_eq_left (by ring)]
  cases b
  · refine ⟨copiesLetter r (1 + r) * (copiesLetter r (0 + r))⁻¹, ?_, ?_⟩
    · have k (φ : ℤ) := zpow_mul_letter (a := shiftLetter r) shift_mul_letter (r : ℤ) φ
      have k0 : shift ^ (r : ℤ) * (shiftLetter r 0)⁻¹ =
          (shiftLetter r (0 + r))⁻¹ * shift ^ (r : ℤ) := by
        rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← k 0, mul_inv_cancel_right]
      simp only [pieceElt, Bool.false_eq_true, ite_false]
      rw [← mul_assoc, k 1, mul_assoc (shiftLetter r (1 + r)), k0, mul_assoc, mul_assoc,
        ← zpow_add, add_neg_cancel, zpow_zero, mul_one, map_mul, map_inv]
      rfl
    · simp [copiesLetter, h2, h3]
  · refine ⟨copiesLetter r 1 * (copiesLetter r 0)⁻¹, ?_, ?_⟩
    · simp [pieceElt, shiftLetter]
    · simp [copiesLetter, h0, h1]

omit [NeZero r] in
/-- The eight elements act on one copy of the free group as the eight words `w w`. -/
theorem exists_shiftWord (hr : 2 ≤ r) (b : Bool × Bool × Bool) :
    ∃ g : ℤ → FreeGroup Bool, shiftWord r b = SemidirectProduct.inl g ∧
      g 0 = positiveWord b := by
  obtain ⟨g1, h1, k1⟩ := exists_pieceElt hr b.1
  obtain ⟨g2, h2, k2⟩ := exists_pieceElt hr b.2.1
  obtain ⟨g3, h3, k3⟩ := exists_pieceElt hr b.2.2
  refine ⟨g1 * (g2 * (g3 * (g1 * (g2 * g3)))), ?_, ?_⟩
  · simp only [shiftWord, h1, h2, h3, map_mul]
  · simp only [Pi.mul_apply, k1, k2, k3, positiveWord]

omit [NeZero r] in
theorem pingPong_shiftWord (hr : 2 ≤ r) : PingPong (shiftWord r) := by
  obtain ⟨A, B, hA, hB, h⟩ := pingPong_positiveWord
  refine ⟨fun i ↦ {g | g.left 0 ∈ A i}, fun i ↦ {g | g.left 0 ∈ B i}, fun i j g ↦ hA i j _,
    fun i j g ↦ hB i j _, fun i g hg ↦ ?_⟩
  obtain ⟨w, h1, h2⟩ := exists_shiftWord hr i
  have := h i (g.left 0) hg
  rw [← h2] at this
  simpa [h1] using this

omit [NeZero r] in
theorem shiftWord_injective (hr : 2 ≤ r) : Function.Injective (shiftWord r) := by
  intro b b' h
  obtain ⟨g, h1, h2⟩ := exists_shiftWord hr b
  obtain ⟨g', h1', h2'⟩ := exists_shiftWord hr b'
  rw [h1, h1', SemidirectProduct.inl_inj] at h
  exact positiveWord_injective (by rw [← h2, ← h2', h])

/-! ### Closed sequences of columns -/

section Closed

variable {H : Type*} [Group H] {a : ℤ → H} {t : H}

/-- A closed sequence of an even number of columns with the element `g`. -/
structure ClosedPath (a : ℤ → H) (t : H) (q : List (Col r)) (g : H) : Prop where
  isPath : IsPath noMask q
  endMask_eq : endMask noMask q = noMask
  even : Even q.length
  elt : pathElt a t false noMask q = g

omit [NeZero r] in
theorem ClosedPath.append {p q : List (Col r)} {g h : H} (hp : ClosedPath a t p g)
    (hq : ClosedPath a t q h) : ClosedPath a t (p ++ q) (g * h) where
  isPath := by
    rw [isPath_append, hp.endMask_eq]
    exact And.intro hp.isPath hq.isPath
  endMask_eq := by rw [endMask_append, hp.endMask_eq, hq.endMask_eq]
  even := by
    rw [List.length_append]
    exact hp.even.add hq.even
  elt := by
    have h0 : ¬ p.length % 2 = 1 := by
      have := Nat.even_iff.1 hp.even
      omega
    rw [pathElt_append, hp.elt, hp.endMask_eq]
    simp [h0, hq.elt]

omit [NeZero r] in
theorem ClosedPath.nil : ClosedPath (r := r) a t [] 1 := ⟨trivial, rfl, Even.zero, rfl⟩

/-- A closed sequence, repeated. -/
def repeatCols (k : ℕ) (q : List (Col r)) : List (Col r) := (List.replicate k q).flatten

omit [NeZero r] in
theorem ClosedPath.repeat {q : List (Col r)} {g : H} (hq : ClosedPath a t q g) (k : ℕ) :
    ClosedPath a t (repeatCols k q) (g ^ k) := by
  induction k with
  | zero => simpa [repeatCols] using ClosedPath.nil (r := r) (a := a) (t := t)
  | succ k ih =>
    have := hq.append ih
    rw [← pow_succ'] at this
    simpa [repeatCols, List.replicate_succ] using this

/-! ### Elements of columns -/

omit [NeZero r] in
theorem prod_range_single {n : ℕ} (f : ℕ → H) (j : ℕ) (h : ∀ i < n, i ≠ j → f i = 1) :
    ((List.range n).map f).prod = if j < n then f j else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih fun i hi ↦ h i (by omega)]
    rcases lt_trichotomy j n with hj | rfl | hj
    · simp [hj, show j < n + 1 by omega, h n (by omega) (by omega)]
    · simp
    · simp [show ¬ j < n by omega, show ¬ j < n + 1 by omega, h n (by omega) (by omega)]

omit [NeZero r] in
theorem colSgn_natCast (e : Bool) {i : ℕ} (hi : i < 2 * r) :
    colSgn e (i : ZMod (2 * r)) = (if e then -1 else 1) * (-1) ^ i := by
  rw [colSgn, parity, ZMod.val_natCast_of_lt hi]

omit [NeZero r] in
theorem columnLetters_eq_one {e : Bool} {m : Mask r} {c : Col r} (h : ∀ y, c.2.2 y = false) :
    columnLetters a e m c = 1 := by
  rw [columnLetters]
  refine List.prod_eq_one fun g hg ↦ ?_
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hg
  simp [h]

omit [NeZero r] in
/-- A column with one dimer between the layers. -/
theorem columnLetters_single {e : Bool} {m : Mask r} {c : Col r} {j : ℕ} (hj : j < 2 * r)
    (h : ∀ y, c.2.2 y = decide (y.val = j)) : columnLetters a e m c =
      a (relChirality e m (j : ZMod (2 * r))) ^ ((if e then -1 else 1) * (-1) ^ j : ℤ) := by
  rw [columnLetters, prod_range_single _ j, ite_eq_left hj, h, ZMod.val_natCast_of_lt hj,
    colSgn_natCast e hj]
  · simp
  · intro i hi hij
    rw [h, ZMod.val_natCast_of_lt hi]
    simp [hij]

omit [NeZero r] in
theorem columnElt_fullCol (e : Bool) : columnElt a t e (noMask : Mask r) fullCol = 1 := by
  have h1 (y : ZMod (2 * r)) : relChirality e (noMask : Mask r) y = 0 := by
    simp [relChirality, noMask]
  have h2 (n : ℕ) (s : ℤ) : ((List.range (2 * n)).map fun i ↦ a 0 ^ (s * (-1) ^ i)).prod = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range_succ, List.range_succ]
      simp only [List.map_append, List.prod_append, ih, List.map_singleton, List.prod_singleton,
        one_mul]
      rw [← zpow_add, pow_succ, pow_mul]
      simp
  have h3 : columnShift e (fullCol : Col r) = 0 := by simp [columnShift, fullCol, noMask]
  rw [columnElt, h3, zpow_zero, mul_one, columnLetters, ← h2 r (if e then -1 else 1)]
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  rw [h1, colSgn_natCast e (List.mem_range.1 hi)]
  simp [fullCol]

omit [NeZero r] in
theorem closedPath_full : ClosedPath a t [fullCol, (fullCol : Col r)] 1 where
  isPath := And.intro fits_fullCol (And.intro fits_fullCol trivial)
  endMask_eq := rfl
  even := ⟨1, rfl⟩
  elt := by
    change columnElt a t false noMask fullCol * (columnElt a t true noMask fullCol * 1) = 1
    rw [columnElt_fullCol, columnElt_fullCol, one_mul, one_mul]

/-! ### Winding loops -/

theorem val_sub_one (y : ZMod (2 * r)) :
    (y - 1).val = if y.val = 0 then 2 * r - 1 else y.val - 1 := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hy := y.val_lt
  split_ifs with h
  · have e : y - 1 = ((2 * r - 1 : ℕ) : ZMod (2 * r)) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, (ZMod.val_eq_zero y).1 h]
      simp
    rw [e, ZMod.val_natCast_of_lt (by omega)]
  · have e : y - 1 = ((y.val - 1 : ℕ) : ZMod (2 * r)) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]
      simp
    rw [e, ZMod.val_natCast_of_lt (by omega)]

theorem toNat_decide' (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
  split_ifs with h <;> simp [h]

/-- A column with one winding loop, in one direction or the other. -/
def loopCol (v : Bool) : Col r :=
  (noMask, fun z y ↦ decide ((y.val + if xor z v then 1 else 0) % 2 = 0), fun _ ↦ false)

theorem fits_loopCol (v : Bool) : Fits (noMask : Mask r) (loopCol v) := by
  intro z y
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hy := y.val_lt
  simp only [loopCol, noMask, toNat_decide', val_sub_one, Bool.toNat_false]
  generalize y.val = k at hy
  cases xor z v <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> split_ifs <;> omega

theorem closedPath_loop (v : Bool) :
    ClosedPath a t [loopCol v, (fullCol : Col r)] (t ^ (if v then -1 else 1 : ℤ)) where
  isPath := And.intro (fits_loopCol v) (And.intro fits_fullCol trivial)
  endMask_eq := rfl
  even := ⟨1, rfl⟩
  elt := by
    change columnElt a t false noMask (loopCol v) * (columnElt a t true noMask fullCol * 1) = _
    have h : columnShift false (loopCol v : Col r) = if v then -1 else 1 := by
      have h0 : colSgn false (0 : ZMod (2 * r)) = 1 := by simp [colSgn, parity]
      rw [columnShift, h0]
      cases v <;> simp [loopCol]
    rw [columnElt_fullCol, one_mul, mul_one, columnElt, columnLetters_eq_one fun _ ↦ rfl, h,
      one_mul]

/-! ### The piece with two dimers between the layers -/

/-- The first column of the piece. -/
def pieceCol₀ : Col r :=
  (fun z y ↦ if z then decide (1 ≤ y.val ∧ y.val ≤ 2 * r - 2) else decide (y.val < 2 * r - 2),
    fun z y ↦ decide (y.val = if z then 2 * r - 1 else 2 * r - 2), fun _ ↦ false)

/-- The second column of the piece. -/
def pieceCol₁ : Col r :=
  (fun z y ↦ decide (y.val = if z then 0 else 2 * r - 2), noMask,
    fun y ↦ decide (y.val = 2 * r - 1))

/-- The third column of the piece. -/
def pieceCol₂ : Col r :=
  (noMask, fun z y ↦ if z then decide ((y.val % 2 = 1 ∧ y.val < 2 * r - 3) ∨ y.val = 2 * r - 2)
    else decide (y.val % 2 = 1 ∧ y.val ≠ 2 * r - 3), fun y ↦ decide (y.val = 2 * r - 3))

/-- **The piece**, with a column added to make the length even. -/
def pieceCols : List (Col r) := [pieceCol₀, pieceCol₁, pieceCol₂, fullCol]

theorem isPath_piece (hr : 2 ≤ r) : IsPath (noMask : Mask r) pieceCols := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro fits_fullCol trivial)))
  · intro z y
    have hy := y.val_lt
    cases z <;> simp only [pieceCol₀, noMask, toNat_decide', val_sub_one, Bool.toNat_false,
      Bool.false_eq_true, ite_true, ite_false] <;> split_ifs <;> omega
  · intro z y
    have hy := y.val_lt
    cases z <;> simp only [pieceCol₀, pieceCol₁, noMask, toNat_decide', Bool.toNat_false,
      Bool.false_eq_true, ite_true, ite_false] <;> split_ifs <;> omega
  · intro z y
    have hy := y.val_lt
    cases z <;> simp only [pieceCol₁, pieceCol₂, noMask, toNat_decide', val_sub_one,
      Bool.toNat_false, Bool.false_eq_true, ite_true, ite_false] <;> split_ifs <;> omega

omit [NeZero r] in
theorem val_natCast_add_one {i : ℕ} (hi : i + 1 < 2 * r) :
    ((i : ZMod (2 * r)) + 1).val = i + 1 := by
  rw [← Nat.cast_succ, ZMod.val_natCast_of_lt hi]

omit [NeZero r] in
/-- The first dimer between the layers is inside one loop. -/
theorem relChirality_piece₁ (hr : 2 ≤ r) :
    relChirality true (pieceCol₀ : Col r).1 ((2 * r - 1 : ℕ) : ZMod (2 * r)) = 1 := by
  rw [relChirality, ZMod.val_natCast_of_lt (by omega),
    sum_eq_single_of_mem (2 * r - 3) (mem_range.2 (by omega))]
  · rw [colSgn_natCast true (by omega)]
    have h1 : (-1 : ℤ) ^ (2 * r - 3) = -1 := Odd.neg_one_pow ⟨r - 2, by omega⟩
    have h2 := val_natCast_add_one (r := r) (i := 2 * r - 3) (by omega)
    simp only [pieceCol₀, toNat_decide', h2, h1, Bool.false_eq_true, ite_true, ite_false]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    norm_num
  · intro i hi hne
    have hi := mem_range.1 hi
    have h2 := val_natCast_add_one (r := r) (i := i) (by omega)
    simp only [pieceCol₀, toNat_decide', h2, Bool.false_eq_true, ite_true, ite_false]
    split_ifs <;> first | (exfalso; omega) | simp

omit [NeZero r] in
/-- The second dimer between the layers is outside of the loop. -/
theorem relChirality_piece₂ (hr : 2 ≤ r) :
    relChirality false (pieceCol₁ : Col r).1 ((2 * r - 3 : ℕ) : ZMod (2 * r)) = 0 := by
  rw [relChirality, ZMod.val_natCast_of_lt (by omega)]
  refine sum_eq_zero fun i hi ↦ ?_
  have hi := mem_range.1 hi
  have h2 := val_natCast_add_one (r := r) (i := i) (by omega)
  simp only [pieceCol₁, toNat_decide', h2, Bool.false_eq_true, ite_true, ite_false]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

/-- **The word of the piece** is `a_1 a_0⁻¹`. -/
theorem pathElt_piece (hr : 2 ≤ r) : ClosedPath a t (pieceCols : List (Col r)) (a 1 * (a 0)⁻¹) where
  isPath := isPath_piece hr
  endMask_eq := rfl
  even := ⟨2, rfl⟩
  elt := by
    change columnElt a t false noMask pieceCol₀ * (columnElt a t true (pieceCol₀ : Col r).1
      pieceCol₁ * (columnElt a t false (pieceCol₁ : Col r).1 pieceCol₂ *
        (columnElt a t true noMask (fullCol : Col r) * 1))) = _
    have hv : (0 : ZMod (2 * r)).val = 0 := ZMod.val_zero
    have s0 : columnShift false (pieceCol₀ : Col r) = 0 := by
      simp only [columnShift, pieceCol₀, toNat_decide', hv, Bool.false_eq_true, ite_true, ite_false]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
    have s1 : columnShift true (pieceCol₁ : Col r) = 0 := by
      simp [columnShift, pieceCol₁, noMask]
    have s2 : columnShift false (pieceCol₂ : Col r) = 0 := by
      simp only [columnShift, pieceCol₂, toNat_decide', hv, Bool.false_eq_true, ite_true, ite_false]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
    have o1 : (-1 : ℤ) ^ (2 * r - 1) = -1 := Odd.neg_one_pow ⟨r - 1, by omega⟩
    have o3 : (-1 : ℤ) ^ (2 * r - 3) = -1 := Odd.neg_one_pow ⟨r - 2, by omega⟩
    rw [columnElt_fullCol, columnElt, columnElt, columnElt, s0, s1, s2,
      columnLetters_eq_one fun _ ↦ rfl,
      columnLetters_single (j := 2 * r - 1) (by omega) fun _ ↦ rfl,
      columnLetters_single (j := 2 * r - 3) (by omega) fun _ ↦ rfl, relChirality_piece₁ hr,
      relChirality_piece₂ hr, o1, o3]
    simp

/-! ### The windows -/

/-- The piece, or the piece between `r` winding loops in both directions, with the same length. -/
def letterCols (b : Bool) : List (Col r) :=
  if b then pieceCols ++ repeatCols (2 * r) [fullCol, fullCol]
  else repeatCols r [loopCol false, fullCol] ++ pieceCols ++ repeatCols r [loopCol true, fullCol]

omit [NeZero r] in
theorem length_letterCols (b : Bool) : (letterCols b : List (Col r)).length = 4 * r + 4 := by
  cases b
  · simp [letterCols, repeatCols, pieceCols]
    ring
  · simp [letterCols, repeatCols, pieceCols]
    ring

theorem closedPath_letterCols (hr : 2 ≤ r) (b : Bool) :
    ClosedPath (shiftLetter r) shift (letterCols b : List (Col r)) (pieceElt r b) := by
  have hp := pathElt_piece (a := shiftLetter r) (t := shift) hr
  cases b
  · have h1 := ((closedPath_loop (r := r) (a := shiftLetter r) (t := shift) false).repeat r).append
      hp |>.append ((closedPath_loop (r := r) (a := shiftLetter r) (t := shift) true).repeat r)
    have e : pieceElt r false = (shift ^ (if false then -1 else 1 : ℤ)) ^ r *
        (shiftLetter r 1 * (shiftLetter r 0)⁻¹) * (shift ^ (if true then -1 else 1 : ℤ)) ^ r := by
      simp only [pieceElt, Bool.false_eq_true, ite_true, ite_false, zpow_one, zpow_neg, inv_pow,
        zpow_natCast]
    rw [e]
    exact h1
  · have h1 := hp.append ((closedPath_full (r := r) (a := shiftLetter r) (t := shift)).repeat
      (2 * r))
    rw [one_pow, mul_one] at h1
    exact h1

/-- The columns of a window. -/
def windowCols (b : Bool × Bool × Bool) : List (Col r) :=
  letterCols b.1 ++ (letterCols b.2.1 ++ (letterCols b.2.2 ++
    (letterCols b.1 ++ (letterCols b.2.1 ++ letterCols b.2.2))))

/-- The number of columns of a window. -/
def windowLength (r : ℕ) : ℕ := 6 * (4 * r + 4)

/-- **The windows** are closed and have the eight elements `shiftWord`. -/
theorem closedPath_windowCols (hr : 2 ≤ r) (b : Bool × Bool × Bool) :
    ClosedPath (shiftLetter r) shift (windowCols b : List (Col r)) (shiftWord r b) := by
  have h := closedPath_letterCols hr
  exact (h _).append ((h _).append ((h _).append ((h _).append ((h _).append (h _)))))

omit [NeZero r] in
/-- The flux of a sequence of columns is the power of `t` in its element. -/
theorem pathElt_right (e : Bool) (m : Mask r) (q : List (Col r)) :
    (pathElt (shiftLetter r) shift e m q).right = Multiplicative.ofAdd (pathShift e q) := by
  have h := map_pathElt (shiftLetter r) shift SemidirectProduct.rightHom e m q
  have h1 : (fun φ ↦ SemidirectProduct.rightHom (shiftLetter r φ)) =
      fun _ ↦ (1 : Multiplicative ℤ) := funext fun φ ↦ SemidirectProduct.rightHom_inl _
  have h2 : SemidirectProduct.rightHom shift = Multiplicative.ofAdd (1 : ℤ) :=
    SemidirectProduct.rightHom_inr _
  rw [h1, h2, pathElt_eq_ofAdd] at h
  exact h

/-- The windows have no flux. -/
theorem pathShift_windowCols (hr : 2 ≤ r) (b : Bool × Bool × Bool) :
    pathShift false (windowCols b : List (Col r)) = 0 := by
  have h := pathElt_right false noMask (windowCols b : List (Col r))
  obtain ⟨g, hg, -⟩ := exists_shiftWord hr b
  rw [(closedPath_windowCols hr b).elt, hg, SemidirectProduct.right_inl] at h
  exact Multiplicative.ofAdd.injective h.symm

omit [NeZero r] in
theorem length_windowCols (b : Bool × Bool × Bool) :
    (windowCols b : List (Col r)).length = windowLength r := by
  simp only [windowCols, List.length_append, length_letterCols, windowLength]
  ring

end Closed

end LGT.BilayerDimer
