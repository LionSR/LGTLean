/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BilayerDimer.OrderedWord
import LGTLean.Net.PingPongCount
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# The states of the bilayer dimer model as sequences of columns

For a cylinder of even circumference `2 r` a state of the bilayer dimer model of arXiv:2011.10055v1
is a sequence of columns, each of which fits to the dimers that arrive from the left (`Fits`,
`IsPath`). In a group `H` with elements `a φ` and `t` such that `t a_φ = a_{φ+1} t`, every column
has an element (`columnElt`) that depends only on the column, the dimers that arrive from the left
and the parity of its position. The product over all columns is the ordered word of the state times
the power `t ^ W` with the flux `W` (`pathElt_colsOf`).

This is the form in which the number of states with a given word is estimated in
`LGTLean/Models/BilayerDimer/LargestFragment.lean`.
-/

open Finset
open scoped NNReal

namespace LGT.BilayerDimer

open CubicDimer (parity)

variable {r : ℕ}

/-- A set of sites in one column of the two layers: those with a dimer to the next column. -/
abbrev Mask (r : ℕ) : Type := Bool → ZMod (2 * r) → Bool

/-- The dimers of one column: to the right, around the cylinder, and between the layers. -/
abbrev Col (r : ℕ) : Type := Mask r × Mask r × (ZMod (2 * r) → Bool)

variable [NeZero r]

instance : DecidableEq (ZMod (2 * r) → Bool) := fun f g ↦
  decidable_of_iff (∀ y, f y = g y) funext_iff.symm

instance : DecidableEq (Mask r) := fun f g ↦
  decidable_of_iff (∀ z y, f z y = g z y) (by simp only [funext_iff])

/-- No site. -/
def noMask : Mask r := fun _ _ ↦ false

/-- Every site of the column has one dimer, if dimers arrive from the left at the sites `m`. -/
def Fits (m : Mask r) (c : Col r) : Prop :=
  ∀ z y, (c.1 z y).toNat + (m z y).toNat + (c.2.1 z y).toNat + (c.2.1 z (y - 1)).toNat +
    (c.2.2 y).toNat = 1

instance (m : Mask r) (c : Col r) : Decidable (Fits m c) := by unfold Fits; infer_instance

/-- Every column fits to the one before. -/
def IsPath : Mask r → List (Col r) → Prop
  | _, [] => True
  | m, c :: q => Fits m c ∧ IsPath c.1 q

instance : ∀ (m : Mask r) (q : List (Col r)), Decidable (IsPath m q)
  | _, [] => .isTrue trivial
  | m, c :: q => by
    have := instDecidableIsPath c.1 q
    unfold IsPath
    infer_instance

/-- The sites with a dimer to the right in the last column. -/
def endMask : Mask r → List (Col r) → Mask r
  | m, [] => m
  | _, c :: q => endMask c.1 q

omit [NeZero r] in
theorem isPath_append (m : Mask r) (p q : List (Col r)) :
    IsPath m (p ++ q) ↔ IsPath m p ∧ IsPath (endMask m p) q := by
  induction p generalizing m with
  | nil => simp [IsPath, endMask]
  | cons c p ih => simp [IsPath, endMask, ih, and_assoc]

omit [NeZero r] in
theorem endMask_append (m : Mask r) (p q : List (Col r)) :
    endMask m (p ++ q) = endMask (endMask m p) q := by
  induction p generalizing m with
  | nil => rfl
  | cons c p ih => exact ih c.1

/-- The sequences of `k` columns after the mask `m`. -/
def paths : ℕ → Mask r → Finset (List (Col r))
  | 0, _ => {[]}
  | k + 1, m => (univ.filter (Fits m)).biUnion fun c ↦ (paths k c.1).image (c :: ·)

theorem mem_paths {k : ℕ} {m : Mask r} {q : List (Col r)} :
    q ∈ paths k m ↔ q.length = k ∧ IsPath m q := by
  induction k generalizing m q with
  | zero =>
    simp only [paths, mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, h ▸ trivial⟩, fun h ↦ h.1⟩
  | succ k ih =>
    simp only [paths, mem_biUnion, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨c, hc, q, hq, rfl⟩
      have := ih.1 hq
      exact ⟨by simp [this.1], hc, this.2⟩
    · rintro ⟨hl, hq⟩
      rcases q with _ | ⟨c, q⟩
      · simp at hl
      · exact ⟨c, hq.1, q, ih.2 ⟨by simpa using hl, hq.2⟩, rfl⟩

theorem mem_paths_of {k : ℕ} {m : Mask r} {q : List (Col r)} (h1 : q.length = k) (h2 : IsPath m q) :
    q ∈ paths k m := by
  rw [mem_paths]
  exact And.intro h1 h2

theorem sum_paths_succ {M : Type*} [AddCommMonoid M] (k : ℕ) (m : Mask r) (F : List (Col r) → M) :
    ∑ q ∈ paths (k + 1) m, F q = ∑ c with Fits m c, ∑ q ∈ paths k c.1, F (c :: q) := by
  rw [paths, sum_biUnion]
  · exact sum_congr rfl fun c _ ↦ sum_image fun _ _ _ _ h ↦ List.tail_eq_of_cons_eq h
  · intro c _ c' _ hc
    refine Finset.disjoint_left.2 fun q hq hq' ↦ hc ?_
    obtain ⟨r, -, rfl⟩ := mem_image.1 hq
    obtain ⟨r', -, h⟩ := mem_image.1 hq'
    exact (List.head_eq_of_cons_eq h).symm

theorem sum_paths_add {M : Type*} [AddCommMonoid M] (j k : ℕ) (m : Mask r) (F : List (Col r) → M) :
    ∑ q ∈ paths (j + k) m, F q =
      ∑ p ∈ paths j m, ∑ q ∈ paths k (endMask m p), F (p ++ q) := by
  induction j generalizing m F with
  | zero => simp [paths, endMask]
  | succ j ih =>
    rw [show j + 1 + k = j + k + 1 by ring, sum_paths_succ, sum_paths_succ]
    exact sum_congr rfl fun c _ ↦ ih c.1 _

theorem paths_zero (m : Mask r) : paths 0 m = {[]} := rfl

-- otherwise membership in `paths k m` with a numeral `k` is unfolded during unification
attribute [irreducible] paths

/-- **The number of states** of `k` columns to the right end, after the mask `m`. -/
def pathCount (k : ℕ) (m : Mask r) : ℕ := ∑ q ∈ paths k m, if endMask m q = noMask then 1 else 0

theorem pathCount_add (j k : ℕ) (m : Mask r) :
    pathCount (j + k) m = ∑ p ∈ paths j m, pathCount k (endMask m p) := by
  rw [pathCount, sum_paths_add]
  exact sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ by rw [endMask_append]

/-! ### The element of a column -/

section Elt

variable {H : Type*} [Group H] (a : ℤ → H) (t : H)

/-- The sign of a site in a column with an odd position (`e = true`) or an even one. -/
def colSgn (e : Bool) (y : ZMod (2 * r)) : ℤ := (if e then -1 else 1) * parity y

/-- The chirality at the height `y` relative to the one at the height `0`. -/
def relChirality (e : Bool) (m : Mask r) (y : ZMod (2 * r)) : ℤ :=
  ∑ i ∈ range y.val, -(colSgn e (i : ZMod (2 * r)) *
    (((m false (i + 1)).toNat : ℤ) - (m true (i + 1)).toNat))

/-- The dimers between the layers in a column, with the relative chiralities. -/
def columnLetters (e : Bool) (m : Mask r) (c : Col r) : H :=
  ((List.range (2 * r)).map fun y : ℕ ↦
    a (relChirality e m y) ^ (colSgn e (y : ZMod (2 * r)) * (c.2.2 y).toNat)).prod

/-- The change of the chirality at the height `0`. -/
def columnShift (e : Bool) (c : Col r) : ℤ :=
  colSgn e (0 : ZMod (2 * r)) * (((c.2.1 false 0).toNat : ℤ) - (c.2.1 true 0).toNat)

/-- The element of a column. -/
def columnElt (e : Bool) (m : Mask r) (c : Col r) : H := columnLetters a e m c * t ^ columnShift e c

/-- The product of the elements of a sequence of columns. -/
def pathElt : Bool → Mask r → List (Col r) → H
  | _, _, [] => 1
  | e, m, c :: q => columnElt a t e m c * pathElt (!e) c.1 q

omit [NeZero r] in
theorem pathElt_append (e : Bool) (m : Mask r) (p q : List (Col r)) :
    pathElt a t e m (p ++ q) =
      pathElt a t e m p * pathElt a t (xor e (p.length % 2 = 1)) (endMask m p) q := by
  induction p generalizing e m with
  | nil => simp [pathElt, endMask]
  | cons c p ih =>
    have h : xor (!e) (decide (p.length % 2 = 1)) =
        xor e (decide ((c :: p).length % 2 = 1)) := by
      rw [List.length_cons]
      rcases Nat.mod_two_eq_zero_or_one p.length with h | h
      · have : (p.length + 1) % 2 = 1 := by omega
        simp [h, this]
      · have : (p.length + 1) % 2 = 0 := by omega
        simp [h, this]
    rw [List.cons_append, pathElt, ih, pathElt, endMask, mul_assoc, h]

omit [NeZero r] in
/-- A homomorphism maps the elements of the columns to those for the images of the letters. -/
theorem map_pathElt {H' : Type*} [Group H'] (f : H →* H') (e : Bool) (m : Mask r)
    (q : List (Col r)) : f (pathElt a t e m q) = pathElt (fun φ ↦ f (a φ)) (f t) e m q := by
  induction q generalizing e m with
  | nil => simp [pathElt]
  | cons c q ih =>
    rw [pathElt, pathElt, map_mul, ih, columnElt, columnElt, map_mul, map_zpow, columnLetters,
      columnLetters, map_list_prod, List.map_map]
    simp only [Function.comp_def, map_zpow]

end Elt

/-! ### The flux of a sequence of columns -/

/-- The change of the chirality at the height `0` over a sequence of columns. -/
def pathShift : Bool → List (Col r) → ℤ
  | _, [] => 0
  | e, c :: q => columnShift e c + pathShift (!e) q

omit [NeZero r] in
theorem pathElt_eq_ofAdd (e : Bool) (m : Mask r) (q : List (Col r)) :
    pathElt (fun _ ↦ 1) (Multiplicative.ofAdd (1 : ℤ)) e m q =
      Multiplicative.ofAdd (pathShift e q) := by
  induction q generalizing e m with
  | nil => rfl
  | cons c q ih =>
    have h : columnLetters (fun _ ↦ (1 : Multiplicative ℤ)) e m c = 1 := by
      rw [columnLetters]
      refine List.prod_eq_one fun g hg ↦ ?_
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hg
      simp
    rw [pathElt, ih, columnElt, h, one_mul, pathShift, ofAdd_add, ← ofAdd_zsmul]
    simp

omit [NeZero r] in
theorem pathShift_append (e : Bool) (p q : List (Col r)) :
    pathShift e (p ++ q) = pathShift e p + pathShift (xor e (p.length % 2 = 1)) q := by
  have h := pathElt_append (fun _ ↦ 1) (Multiplicative.ofAdd (1 : ℤ)) e noMask p q
  rw [pathElt_eq_ofAdd, pathElt_eq_ofAdd, pathElt_eq_ofAdd, ← ofAdd_add] at h
  exact Multiplicative.ofAdd.injective h

omit [NeZero r] in
theorem abs_columnShift_le (e : Bool) (c : Col r) : |columnShift e c| ≤ 1 := by
  have h0 : colSgn e (0 : ZMod (2 * r)) = 1 ∨ colSgn e (0 : ZMod (2 * r)) = -1 := by
    cases e <;> simp [colSgn, parity]
  rw [columnShift]
  rcases h0 with h | h <;> rw [h] <;> cases c.2.1 false 0 <;> cases c.2.1 true 0 <;> simp

omit [NeZero r] in
theorem abs_pathShift_le (e : Bool) (q : List (Col r)) : |pathShift e q| ≤ q.length := by
  induction q generalizing e with
  | nil => simp [pathShift]
  | cons c q ih =>
    have h1 := abs_columnShift_le e c
    have h2 := ih (!e)
    have h3 := abs_add_le (columnShift e c) (pathShift (!e) q)
    rw [pathShift, List.length_cons]
    push_cast
    linarith

/-! ### Sums over states with weights -/

/-- **The sum of the weights `u ^ W`** over the states of `k` columns to the right end, after the
mask `m`. For `u = 1` this is `pathCount`. -/
noncomputable def stateSum (u : ℝ≥0) (k : ℕ) (e : Bool) (m : Mask r) : ℝ≥0 :=
  ∑ q ∈ paths k m, if endMask m q = noMask then u ^ pathShift e q else 0

theorem stateSum_add {u : ℝ≥0} (hu : u ≠ 0) (j k : ℕ) (e : Bool) (m : Mask r) :
    stateSum u (j + k) e m = ∑ p ∈ paths j m,
      u ^ pathShift e p * stateSum u k (xor e (j % 2 = 1)) (endMask m p) := by
  rw [stateSum, sum_paths_add]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [stateSum, mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [endMask_append, pathShift_append, (mem_paths.1 hp).1, zpow_add₀ hu, mul_ite, mul_zero]

theorem stateSum_one (k : ℕ) (e : Bool) (m : Mask r) : stateSum 1 k e m = pathCount k m := by
  rw [stateSum, pathCount]
  push_cast
  simp only [one_zpow]

/-- The sum of the weights over the states of `k` columns to the right end with the product `g`. -/
noncomputable def eltSum {H : Type*} [Group H] (a : ℤ → H) (t : H) (u : ℝ≥0) (k : ℕ) (e : Bool)
    (m : Mask r) (g : H) : ℝ≥0 := by
  classical
  exact ∑ q ∈ paths k m,
    if endMask m q = noMask ∧ pathElt a t e m q = g then u ^ pathShift e q else 0

theorem eltSum_add {H : Type*} [Group H] (a : ℤ → H) (t : H) {u : ℝ≥0} (hu : u ≠ 0) (j k : ℕ)
    (e : Bool) (m : Mask r) (g : H) : eltSum a t u (j + k) e m g = ∑ p ∈ paths j m,
      u ^ pathShift e p *
        eltSum a t u k (xor e (j % 2 = 1)) (endMask m p) ((pathElt a t e m p)⁻¹ * g) := by
  classical
  rw [eltSum, sum_paths_add]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [eltSum, mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [endMask_append, pathElt_append, pathShift_append, (mem_paths.1 hp).1, zpow_add₀ hu]
  simp only [eq_inv_mul_iff_mul_eq, mul_ite, mul_zero]

/-! ### The columns of a state -/

/-- The dimers of a state in the column `x`. -/
def colOf (s : Occupation (2 * r)) (x : ℕ) : Col r :=
  (fun z y ↦ decide (s.a z x y ≠ 0), fun z y ↦ decide (s.b z x y ≠ 0),
    fun y ↦ decide (s.h x y ≠ 0))

/-- The sites of the column `x` with a dimer from the left. -/
def maskOf (s : Occupation (2 * r)) (x : ℕ) : Mask r := fun z y ↦ decide (left (s.a z) x y ≠ 0)

theorem toNat_decide {n : ℕ} (h : n ≤ 1) : (decide (n ≠ 0)).toNat = n := by
  interval_cases n <;> rfl

variable {X : ℕ} {s : Occupation (2 * r)}

omit [NeZero r] in
theorem fits_colOf (hs : IsState X s) {x : ℕ} (hx : x < X) : Fits (maskOf s x) (colOf s x) := by
  intro z y
  have h := hs.sum_eq_one z x y hx
  simp only [maskOf, colOf]
  rw [toNat_decide (by omega), toNat_decide (by omega), toNat_decide (by omega),
    toNat_decide (by omega), toNat_decide (by omega)]
  exact h

omit [NeZero r] in
theorem maskOf_succ (x : ℕ) : maskOf s (x + 1) = (colOf s x).1 := rfl

/-- The columns from `x` on. -/
def colsFrom (s : Occupation (2 * r)) (x : ℕ) : ℕ → List (Col r)
  | 0 => []
  | k + 1 => colOf s x :: colsFrom s (x + 1) k

theorem isPath_colsFrom (hs : IsState X s) (k x : ℕ) (hx : x + k ≤ X) :
    colsFrom s x k ∈ paths k (maskOf s x) ∧
      endMask (maskOf s x) (colsFrom s x k) = maskOf s (x + k) := by
  induction k generalizing x with
  | zero => simp [colsFrom, paths, endMask]
  | succ k ih =>
    have h := ih (x + 1) (by omega)
    have h1 := mem_paths.1 h.1
    have h2 : IsPath (maskOf s x) (colOf s x :: colsFrom s (x + 1) k) :=
      ⟨fits_colOf hs (by omega), by rw [← maskOf_succ]; exact h1.2⟩
    have h3 : (colOf s x :: colsFrom s (x + 1) k).length = k + 1 := by
      rw [List.length_cons, h1.1]
    rw [mem_paths, colsFrom]
    refine ⟨And.intro h3 h2, ?_⟩
    have h4 : x + (k + 1) = x + 1 + k := by ring
    rw [h4, ← h.2, endMask]
    exact congrArg (fun m ↦ endMask m (colsFrom s (x + 1) k)) (maskOf_succ x).symm

omit [NeZero r] in
theorem maskOf_zero : maskOf s 0 = noMask := by
  funext z y
  simp [maskOf, left, noMask]

omit [NeZero r] in
theorem maskOf_length (hs : IsState X s) : maskOf s X = noMask := by
  funext z y
  rcases X with _ | X
  · simp [maskOf, left, noMask]
  · simp [maskOf, left, noMask, hs.a_eq_zero z X y le_rfl]

omit [NeZero r] in
/-- A state is determined by its columns. -/
theorem colsFrom_injective {s s' : State X (2 * r)} (h : colsFrom s.val 0 X = colsFrom s'.val 0 X) :
    s = s' := by
  have key (k x : ℕ) (h : colsFrom s.val x k = colsFrom s'.val x k) :
      ∀ i < k, colOf s.val (x + i) = colOf s'.val (x + i) := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      intro i hi
      simp only [colsFrom, List.cons.injEq] at h
      rcases i with _ | i
      · exact h.1
      · have := ih (x + 1) h.2 i (by omega)
        rwa [show x + 1 + i = x + (i + 1) by ring] at this
  have hc (x : ℕ) (hx : x < X) : colOf s.val x = colOf s'.val x := by
    simpa using key X 0 h x hx
  have hn {n n' : ℕ} (h1 : n ≤ 1) (h2 : n' ≤ 1) (h : decide (n ≠ 0) = decide (n' ≠ 0)) :
      n = n' := by
    rw [← toNat_decide h1, ← toNat_decide h2, h]
  have hs := s.property
  have hs' := s'.property
  apply Subtype.ext
  apply Occupation.ext
  · funext z x y
    by_cases hx : x < X
    · have h1 := hs.sum_eq_one z x y hx
      have h2 := hs'.sum_eq_one z x y hx
      exact hn (by omega) (by omega) (congrFun (congrFun (congrArg Prod.fst (hc x hx)) z) y)
    · rw [hs.a_eq_zero z x y (by omega), hs'.a_eq_zero z x y (by omega)]
  · funext z x y
    by_cases hx : x < X
    · have h1 := hs.sum_eq_one z x y hx
      have h2 := hs'.sum_eq_one z x y hx
      exact hn (by omega) (by omega)
        (congrFun (congrFun (congrArg (fun c : Col r ↦ c.2.1) (hc x hx)) z) y)
    · rw [hs.b_eq_zero z x y (by omega), hs'.b_eq_zero z x y (by omega)]
  · funext x y
    by_cases hx : x < X
    · have h1 := hs.sum_eq_one false x y hx
      have h2 := hs'.sum_eq_one false x y hx
      exact hn (by omega) (by omega) (congrFun (congrArg (fun c : Col r ↦ c.2.2) (hc x hx)) y)
    · rw [hs.h_eq_zero x y (by omega), hs'.h_eq_zero x y (by omega)]

/-- The state with given columns. -/
def ofCols (q : List (Col r)) : Occupation (2 * r) where
  a z x y := if h : x < q.length then (q[x].1 z y).toNat else 0
  b z x y := if h : x < q.length then (q[x].2.1 z y).toNat else 0
  h x y := if h : x < q.length then (q[x].2.2 y).toNat else 0

omit [NeZero r] in
theorem IsPath.fits {m : Mask r} {q : List (Col r)} (hq : IsPath m q) :
    ∀ x (h : x < q.length), Fits (if x = 0 then m else (q[x - 1]).1) q[x] := by
  induction q generalizing m with
  | nil => intro x h; simp at h
  | cons c q ih =>
    intro x h
    rcases x with _ | x
    · exact hq.1
    · have := ih hq.2 x (by simpa using h)
      rcases x with _ | x
      · simpa using this
      · simpa using this

omit [NeZero r] in
theorem endMask_eq {m : Mask r} {q : List (Col r)} (hq : q ≠ []) :
    endMask m q = (q[q.length - 1]'(by
      have := List.length_pos_iff.2 hq
      omega)).1 := by
  induction q generalizing m with
  | nil => exact absurd rfl hq
  | cons c q ih =>
    rcases q with _ | ⟨d, q⟩
    · rfl
    · rw [endMask, ih (by simp)]
      simp

omit [NeZero r] in
theorem isState_ofCols {q : List (Col r)} (hq : IsPath (noMask : Mask r) q)
    (he : endMask noMask q = noMask) :
    IsState q.length (ofCols q) where
  sum_eq_one z x y hx := by
    have h := hq.fits x hx z y
    have hl : left ((ofCols q).a z) x y =
        ((if x = 0 then noMask else (q[x - 1]).1) z y).toNat := by
      rcases x with _ | x
      · simp [left, noMask]
      · have : x < q.length := by omega
        simp [left, ofCols, this]
    rw [hl]
    simpa only [ofCols, hx, dite_true] using h
  a_eq_zero z x y hx := by
    by_cases h : x < q.length
    · have h1 : x = q.length - 1 := by omega
      have hne : q ≠ [] := by rintro rfl; simp at h
      have h2 := endMask_eq (m := (noMask : Mask r)) hne
      rw [he] at h2
      subst h1
      simp only [ofCols, h, dite_true]
      rw [← h2]
      rfl
    · simp [ofCols, h]
  b_eq_zero z x y hx := by simp [ofCols, not_lt.2 hx]
  h_eq_zero x y hx := by simp [ofCols, not_lt.2 hx]

omit [NeZero r] in
theorem colsFrom_ofCols (q : List (Col r)) (k x : ℕ) (hx : x + k = q.length) :
    colsFrom (ofCols q) x k = q.drop x := by
  induction k generalizing x with
  | zero => rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | succ k ih =>
    have h : x < q.length := by omega
    rw [colsFrom, ih (x + 1) (by omega), List.drop_eq_getElem_cons h]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext z y
      simp only [colOf, ofCols, h, dite_true]
      cases q[x].1 z y <;> rfl
    · funext z y
      simp only [colOf, ofCols, h, dite_true]
      cases q[x].2.1 z y <;> rfl
    · funext y
      simp only [colOf, ofCols, h, dite_true]
      cases q[x].2.2 y <;> rfl

/-- **The states are the closed sequences of columns.** -/
def stateEquiv (X : ℕ) :
    State X (2 * r) ≃ {q // q ∈ (paths X (noMask : Mask r)).filter fun q ↦
      endMask noMask q = noMask} where
  toFun s := ⟨colsFrom s.val 0 X, by
    have h := isPath_colsFrom s.property X 0 (by omega)
    rw [maskOf_zero, zero_add, maskOf_length s.property] at h
    exact mem_filter.2 h⟩
  invFun q := ⟨ofCols q.val, by
    have h := mem_filter.1 q.property
    have h1 := mem_paths.1 h.1
    have h2 := isState_ofCols h1.2 h.2
    rwa [h1.1] at h2⟩
  left_inv s := by
    apply colsFrom_injective
    have h := isPath_colsFrom s.property X 0 (by omega)
    exact colsFrom_ofCols _ X 0 (by simp [(mem_paths.1 h.1).1])
  right_inv q := by
    apply Subtype.ext
    have h1 := mem_paths.1 (mem_filter.1 q.property).1
    exact colsFrom_ofCols _ X 0 (by simp [h1.1])

noncomputable instance (X : ℕ) : Fintype (State X (2 * r)) := Fintype.ofEquiv _ (stateEquiv X).symm

/-- The number of states. -/
theorem card_state (X : ℕ) : Fintype.card (State X (2 * r)) = pathCount X (noMask : Mask r) := by
  rw [Fintype.card_congr (stateEquiv X), Fintype.card_coe, card_filter]
  rfl

/-! ### The product of the columns is the word with the flux -/

omit [NeZero r] in
theorem sgn_eq_colSgn (x : ℕ) (y : ZMod (2 * r)) : sgn x y = colSgn (decide (x % 2 = 1)) y := by
  rw [sgn, colSgn]
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [(Nat.even_iff.2 h).neg_one_pow]; simp [h]
  · rw [(Nat.odd_iff.2 h).neg_one_pow]; simp [h]

theorem chirality_eq_add_rel (hs : IsState X s) {x : ℕ} (hx : x < X) (y : ZMod (2 * r)) :
    chirality s x y = chirality s x 0 + relChirality (x % 2 = 1) (maskOf s x) y := by
  have key (i : ℕ) : chirality s x (i : ZMod (2 * r)) = chirality s x 0 +
      ∑ i ∈ range i, -(colSgn (x % 2 = 1) (i : ZMod (2 * r)) *
        (((maskOf s x false (i + 1)).toNat : ℤ) - (maskOf s x true (i + 1)).toNat)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := chirality_sub (m := r) hs hx.le (i : ZMod (2 * r))
      have h1 := hs.sum_eq_one false x (i + 1) hx
      have h2 := hs.sum_eq_one true x (i + 1) hx
      rw [sum_range_succ, ← add_assoc, ← ih, ← sgn_eq_colSgn]
      simp only [maskOf]
      rw [toNat_decide (by omega), toNat_decide (by omega)]
      push_cast
      linear_combination -h
  have := key y.val
  rwa [ZMod.natCast_zmod_val] at this

section Product

variable {H : Type*} [Group H] {a : ℤ → H} {t : H}

theorem zpow_mul_letter (ht : ∀ φ, t * a φ = a (φ + 1) * t) (n φ : ℤ) :
    t ^ n * a φ = a (φ + n) * t ^ n := by
  induction n generalizing φ with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, mul_assoc, ht, ← mul_assoc, ih, mul_assoc, ← zpow_add_one]
    congr 2
    ring
  | pred n ih =>
    have h1 : t⁻¹ * a φ = a (φ - 1) * t⁻¹ := by
      have := ht (φ - 1)
      rw [sub_add_cancel] at this
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, this, mul_assoc, mul_inv_cancel, mul_one]
    rw [zpow_sub_one, mul_assoc, h1, ← mul_assoc, ih, mul_assoc, ← zpow_sub_one]
    congr 2
    ring

theorem zpow_mul_zpow_letter (ht : ∀ φ, t * a φ = a (φ + 1) * t) (n φ k : ℤ) :
    t ^ n * a φ ^ k = a (φ + n) ^ k * t ^ n := by
  have h : a (φ + n) = t ^ n * a φ * (t ^ n)⁻¹ := by
    rw [zpow_mul_letter ht, mul_inv_cancel_right]
  rw [h, conj_zpow, inv_mul_cancel_right]

/-- The elements of the columns from `x` on, multiplied to the word of the columns before. -/
theorem word_mul_pathElt (ht : ∀ φ, t * a φ = a (φ + 1) * t) (hs : IsState X s) (k x : ℕ)
    (hx : x + k ≤ X) : word a x s * t ^ chirality s x 0 *
      pathElt a t (x % 2 = 1) (maskOf s x) (colsFrom s x k) =
        word a (x + k) s * t ^ chirality s (x + k) 0 := by
  induction k generalizing x with
  | zero => simp [colsFrom, pathElt]
  | succ k ih =>
    have hx' : x < X := by omega
    have h1 : t ^ chirality s x 0 * columnLetters a (x % 2 = 1) (maskOf s x) (colOf s x) =
        columnWord a s x * t ^ chirality s x 0 := by
      have gen (l : List ℕ) : t ^ chirality s x 0 *
          (l.map fun y : ℕ ↦ a (relChirality (x % 2 = 1) (maskOf s x) y) ^
            (colSgn (x % 2 = 1) (y : ZMod (2 * r)) * ((colOf s x).2.2 y).toNat)).prod =
          (l.map fun y : ℕ ↦ letter a s x (y : ZMod (2 * r))).prod * t ^ chirality s x 0 := by
        induction l with
        | nil => simp
        | cons y l ihl =>
          have h1 := hs.sum_eq_one false x y hx'
          rw [List.map_cons, List.prod_cons, ← mul_assoc, zpow_mul_zpow_letter ht, mul_assoc,
            ihl, List.map_cons, List.prod_cons, mul_assoc, letter, chirality_eq_add_rel hs hx' y,
            sgn_eq_colSgn, add_comm (relChirality _ _ _)]
          simp only [colOf]
          rw [toNat_decide (by omega)]
      exact gen (List.range (2 * r))
    have h2 : columnShift (x % 2 = 1) (colOf s x) = crossing s x 0 := by
      have h1 := hs.sum_eq_one false x (0 : ZMod (2 * r)) hx'
      have h2 := hs.sum_eq_one true x (0 : ZMod (2 * r)) hx'
      rw [columnShift, crossing, sgn_eq_colSgn]
      simp only [colOf]
      rw [toNat_decide (by omega), toNat_decide (by omega)]
    have h3 : (!decide (x % 2 = 1)) = decide ((x + 1) % 2 = 1) := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · have : (x + 1) % 2 = 1 := by omega
        simp [h, this]
      · have : (x + 1) % 2 = 0 := by omega
        simp [h, this]
    have h4 : (colOf s x).1 = maskOf s (x + 1) := rfl
    have h5 : chirality s (x + 1) 0 = chirality s x 0 + crossing s x 0 := by
      rw [chirality, sum_range_succ, ← chirality]
    rw [show x + (k + 1) = x + 1 + k by ring, ← ih (x + 1) (by omega), colsFrom, pathElt,
      columnElt, h2, h3, h4, h5, word_succ, zpow_add]
    simp only [mul_assoc]
    rw [← mul_assoc (t ^ chirality s x 0) (columnLetters _ _ _ _), h1]
    simp only [mul_assoc]

/-- **The product of the elements of the columns** is the ordered word times `t ^ W`. -/
theorem pathElt_colsOf (ht : ∀ φ, t * a φ = a (φ + 1) * t) (hs : IsState X s) :
    pathElt a t false noMask (colsFrom s 0 X) = word a X s * t ^ flux X s 0 := by
  have h := word_mul_pathElt ht hs X 0 (by omega)
  simpa [word, chirality, maskOf_zero, flux] using h

end Product

/-- The chirality at the height `0` is the shift of the columns before. -/
theorem pathShift_colsFrom {X : ℕ} {s : Occupation (2 * r)} (hs : IsState X s) {x : ℕ}
    (hx : x ≤ X) : pathShift false (colsFrom s 0 x) = chirality s x 0 := by
  have h := word_mul_pathElt (a := fun _ ↦ 1) (t := Multiplicative.ofAdd (1 : ℤ)) (by simp) hs x 0
    (by omega)
  have hw (n : ℕ) : word (fun _ ↦ (1 : Multiplicative ℤ)) n s = 1 := by
    refine List.prod_eq_one fun g hg ↦ ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hg
    refine List.prod_eq_one fun g hg ↦ ?_
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hg
    simp [letter]
  have h0 : chirality s 0 0 = 0 := by simp [chirality]
  rw [hw, hw, h0, zpow_zero, one_mul, one_mul, zero_add, ← ofAdd_zsmul] at h
  have h1 := pathElt_eq_ofAdd false (maskOf s 0) (colsFrom s 0 x)
  have h2 : decide (0 % 2 = 1) = false := rfl
  rw [h2, h1] at h
  simpa using Multiplicative.ofAdd.injective h

/-- The flux of a state is the one of its columns. -/
theorem pathShift_colsOf (hs : IsState X s) : pathShift false (colsFrom s 0 X) = flux X s 0 :=
  pathShift_colsFrom hs le_rfl

end LGT.BilayerDimer
