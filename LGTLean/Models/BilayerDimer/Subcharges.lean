/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.CubicDimer.Count
import Mathlib.Logic.Relation

/-!
# The bilayer dimer model on a cylinder and its chiral subcharges

The model of arXiv:2011.10055v1, `main.tex` (Feldmeier, Pollmann, Knap, *Emergent fracton dynamics
in a non-planar dimer model*), Section `sec:2`: two layers of a square lattice with one dimer at
every site, a `U(1)` quantum link model, with the flips of two parallel dimers in every plaquette
(`eq:2`). Here the lattice is a cylinder with open ends, as in Section `sec:q1D` of the source.

The dimers in the two layers form directed loops (the transition graph), and the dimers between the
layers have the charge `±1` of their sublattice. The source shows that the flips conserve the flux
`W` of the winding loops and, for every `φ`, the sum `Q_φ` of the charges at sites inside `φ` loops,
counted with sign (`eq:18`-`eq:20`). This is `Flip.conserved`, for a cylinder of even circumference.

**Earlier work.** For regions with two equal simply connected floors the same invariant is the
polynomial `P_t(q)` of Milet and Saldanha, arXiv:1404.6509v2, `tilings3D_twofloors_artigo.tex`, line
105, whose coefficients are the `Q_φ`. They show that it "almost" characterizes the components under
flips: two tilings have the same polynomial exactly if they are connected after both are placed in
a larger box with two floors (`tilings3D_facts.tex`, line 86). The source does not refer to it.

That the flux and the subcharges do not determine the fragments of the cylinder is in
`LGTLean/Models/BilayerDimer/FrozenFamily.lean`.
-/

open Finset

namespace LGT.BilayerDimer

open CubicDimer (parity parity_add_one)

/-- The occupation numbers of the links: `a z x y` in the layer `z` from `(x, y)` to `(x + 1, y)`,
`b z x y` in the layer `z` from `(x, y)` to `(x, y + 1)`, and `h x y` between the two layers. -/
@[ext]
structure Occupation (Y : ℕ) where
  /-- The links along the cylinder. -/
  a : Bool → ℕ → ZMod Y → ℕ
  /-- The links around the cylinder. -/
  b : Bool → ℕ → ZMod Y → ℕ
  /-- The links between the two layers. -/
  h : ℕ → ZMod Y → ℕ

variable {Y : ℕ}

/-- The link to the left of a site. There is none at the left end. -/
def left (f : ℕ → ZMod Y → ℕ) : ℕ → ZMod Y → ℕ
  | 0, _ => 0
  | x + 1, y => f x y

/-- **The states of the model** on a cylinder of length `X` with open ends: every site has exactly
one dimer, and there are no dimers outside. -/
structure IsState (X : ℕ) (s : Occupation Y) : Prop where
  sum_eq_one : ∀ z x y, x < X →
    s.a z x y + left (s.a z) x y + s.b z x y + s.b z x (y - 1) + s.h x y = 1
  a_eq_zero : ∀ z x y, X ≤ x + 1 → s.a z x y = 0
  b_eq_zero : ∀ z x y, X ≤ x → s.b z x y = 0
  h_eq_zero : ∀ x y, X ≤ x → s.h x y = 0

/-- Add two dimers. -/
def add (s : Occupation Y) (p : Occupation Y) : Occupation Y where
  a z x y := s.a z x y + p.a z x y
  b z x y := s.b z x y + p.b z x y
  h x y := s.h x y + p.h x y

/-- One dimer along the cylinder. -/
def dimerA (z : Bool) (x : ℕ) (y : ZMod Y) : Occupation Y where
  a z' x' y' := if z' = z ∧ x' = x ∧ y' = y then 1 else 0
  b _ _ _ := 0
  h _ _ := 0

/-- One dimer around the cylinder. -/
def dimerB (z : Bool) (x : ℕ) (y : ZMod Y) : Occupation Y where
  a _ _ _ := 0
  b z' x' y' := if z' = z ∧ x' = x ∧ y' = y then 1 else 0
  h _ _ := 0

/-- One dimer between the layers. -/
def dimerH (x : ℕ) (y : ZMod Y) : Occupation Y where
  a _ _ _ := 0
  b _ _ _ := 0
  h x' y' := if x' = x ∧ y' = y then 1 else 0

/-- **The flips** of two parallel dimers in a plaquette, `eq:2` of the source, in one direction: in
a layer, and in the two kinds of plaquettes between the layers. -/
inductive Flip : Occupation Y → Occupation Y → Prop
  | layer (c : Occupation Y) (z : Bool) (x : ℕ) (y : ZMod Y) :
    Flip (add c (add (dimerA z x y) (dimerA z x (y + 1))))
      (add c (add (dimerB z x y) (dimerB z (x + 1) y)))
  | along (c : Occupation Y) (x : ℕ) (y : ZMod Y) :
    Flip (add c (add (dimerH x y) (dimerH (x + 1) y)))
      (add c (add (dimerA false x y) (dimerA true x y)))
  | around (c : Occupation Y) (x : ℕ) (y : ZMod Y) :
    Flip (add c (add (dimerH x y) (dimerH x (y + 1))))
      (add c (add (dimerB false x y) (dimerB true x y)))

/-! ### The flux and the subcharges -/

/-- The sign `(-1)^{x + y}` of the sublattice. -/
def sgn (x : ℕ) (y : ZMod Y) : ℤ := (-1) ^ x * parity y

/-- The number of loop segments of the transition graph from `(x, y)` to `(x, y + 1)` minus those in
the opposite direction. A loop has the direction of the dimers at the sites of the even
sublattice. -/
def crossing (s : Occupation Y) (x : ℕ) (y : ZMod Y) : ℤ :=
  sgn x y * ((s.b false x y : ℤ) - s.b true x y)

/-- The chirality `φ` of a site, `eq:18` of the source: the number of loops around it, counted with
sign, as the number of crossings on the way to the left end. -/
def chirality (s : Occupation Y) (x : ℕ) (y : ZMod Y) : ℤ := ∑ x' ∈ range x, crossing s x' y

/-- The flux `W` of the winding loops, counted at the height `y`. -/
def flux (X : ℕ) (s : Occupation Y) (y : ZMod Y) : ℤ := chirality s X y

/-- **The chiral subcharge** `Q_φ`, `eq:20` of the source: the sum of the charges of the dimers
between the layers at the sites with chirality `φ`. -/
def subcharge [NeZero Y] (X : ℕ) (s : Occupation Y) (φ : ℤ) : ℤ :=
  ∑ x ∈ range X, ∑ y, sgn x y * s.h x y * if chirality s x y = φ then 1 else 0

theorem sgn_succ (x : ℕ) (y : ZMod Y) : sgn (x + 1) y = -sgn x y := by
  rw [sgn, sgn, pow_succ]; ring

variable {m : ℕ} [NeZero m]

theorem sgn_add_one (x : ℕ) (y : ZMod (2 * m)) : sgn x (y + 1) = -sgn x y := by
  rw [sgn, sgn, parity_add_one]; ring

theorem sgn_mul_self (x : ℕ) (y : ZMod Y) : sgn x y * sgn x y = 1 := by
  rw [sgn, mul_mul_mul_comm, ← pow_add, parity, ← pow_add, (Even.add_self x).neg_one_pow,
    (Even.add_self _).neg_one_pow, one_mul]

/-- **The chirality at two heights** differs by the dimers that reach the site from the left. -/
theorem chirality_sub {X : ℕ} {s : Occupation (2 * m)} (hs : IsState X s) {x : ℕ} (hx : x ≤ X)
    (y : ZMod (2 * m)) : chirality s x y - chirality s x (y + 1) =
      sgn x y * ((left (s.a false) x (y + 1) : ℤ) - left (s.a true) x (y + 1)) := by
  induction x with
  | zero => simp [chirality, left]
  | succ x ih =>
    have h0 := hs.sum_eq_one false x (y + 1) (by omega)
    have h1 := hs.sum_eq_one true x (y + 1) (by omega)
    rw [add_sub_cancel_right] at h0 h1
    have h0' : (s.a false x (y + 1) : ℤ) + left (s.a false) x (y + 1) + s.b false x (y + 1) +
      s.b false x y + s.h x (y + 1) = 1 := by exact_mod_cast h0
    have h1' : (s.a true x (y + 1) : ℤ) + left (s.a true) x (y + 1) + s.b true x (y + 1) +
      s.b true x y + s.h x (y + 1) = 1 := by exact_mod_cast h1
    have h2 := ih (by omega)
    rw [chirality, chirality, sum_range_succ, sum_range_succ, ← chirality, ← chirality, crossing,
      crossing, sgn_add_one, sgn_succ, left, left]
    linear_combination h2 + sgn x y * (h0' - h1')

/-- The flux does not depend on the height at which the crossings are counted. -/
theorem flux_add_one {X : ℕ} {s : Occupation (2 * m)} (hs : IsState X s) (y : ZMod (2 * m)) :
    flux X s (y + 1) = flux X s y := by
  have h := chirality_sub hs le_rfl y
  have h0 (z : Bool) : left (s.a z) X (y + 1) = 0 := by
    rcases X with _ | X
    · rfl
    · exact hs.a_eq_zero z X _ le_rfl
  rw [h0, h0] at h
  simp only [Nat.cast_zero, sub_self, mul_zero] at h
  exact (sub_eq_zero.1 h).symm

/-- At a dimer between the layers no other dimers end. -/
theorem IsState.of_h {X : ℕ} {s : Occupation Y} (hs : IsState X s) {x : ℕ} {y : ZMod Y}
    (h : 1 ≤ s.h x y) (z : Bool) : s.a z x y = 0 ∧ left (s.a z) x y = 0 ∧ s.b z x y = 0 ∧
      s.b z x (y - 1) = 0 := by
  have hx : x < X := by
    by_contra hx
    have := hs.h_eq_zero x y (not_lt.1 hx)
    omega
  have := hs.sum_eq_one z x y hx
  omega

/-! ### Conservation -/

theorem sum_point (X : ℕ) {x : ℕ} (hx : x < X) (y : ZMod (2 * m)) (p : ℕ → ZMod (2 * m) → ℤ) :
    ∑ x' ∈ range X, ∑ y', (p x' y' * if x' = x ∧ y' = y then 1 else 0) = p x y := by
  rw [sum_eq_single_of_mem x (mem_range.2 hx) fun x' _ h ↦ by simp [h]]
  rw [sum_eq_single y (fun y' _ h ↦ by simp [h]) (by simp)]
  simp

omit [NeZero m] in
/-- A flip in a layer changes the chirality at one site only, and there is no dimer between the
layers at this site. -/
theorem chirality_layer (c : Occupation (2 * m)) (z : Bool) (x : ℕ) (y : ZMod (2 * m)) (x' : ℕ)
    (y' : ZMod (2 * m)) (h : ¬(x' = x + 1 ∧ y' = y)) :
    chirality (add c (add (dimerB z x y) (dimerB z (x + 1) y))) x' y' =
      chirality (add c (add (dimerA z x y) (dimerA z x (y + 1)))) x' y' := by
  have e (k : ℕ) : crossing (add c (add (dimerB z x y) (dimerB z (x + 1) y))) k y' =
      crossing (add c (add (dimerA z x y) (dimerA z x (y + 1)))) k y' +
        (if z then -1 else 1) * sgn x y *
          (if y' = y then (if k = x then 1 else 0) - (if k = x + 1 then 1 else 0) else 0) := by
    by_cases hy : y' = y
    · subst hy
      by_cases h1 : k = x
      · subst h1
        cases z <;> simp [crossing, add, dimerA, dimerB] <;> ring
      · by_cases h2 : k = x + 1
        · subst h2
          cases z <;> simp [crossing, add, dimerA, dimerB, sgn_succ] <;> ring
        · cases z <;> simp [crossing, add, dimerA, dimerB, h1, h2]
    · cases z <;> simp [crossing, add, dimerA, dimerB, hy]
  rw [chirality, chirality, sum_congr rfl fun k _ ↦ e k, sum_add_distrib, ← mul_sum]
  by_cases hy : y' = y
  · have hx : x' ≠ x + 1 := fun hx ↦ h ⟨hx, hy⟩
    simp only [hy, ite_true, sum_sub_distrib, sum_ite_eq', mem_range]
    have : (x < x') ↔ (x + 1 < x') := by omega
    simp [this]
  · simp [hy]

/-- **The flips conserve the flux and all chiral subcharges.** For the subcharges this is the
statement of the source below `eq:20`. -/
theorem Flip.conserved {X : ℕ} {s s' : Occupation (2 * m)} (h : Flip s s') (hs : IsState X s)
    (hs' : IsState X s') : flux X s = flux X s' ∧ subcharge X s = subcharge X s' := by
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
    constructor
    · ext y'
      exact (chirality_layer c z x y X y' (by omega)).symm
    · ext φ
      refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
      by_cases hk : k = x + 1 ∧ l = y
      · rw [hh', hk.1, hk.2, hh]
        simp
      · rw [hh', ← chirality_layer c z x y k l hk]
  | along c x y =>
    set s := add c (add (dimerH x y) (dimerH (x + 1) y)) with hsd
    set s' := add c (add (dimerA false x y) (dimerA true x y)) with hsd'
    have hc (k : ℕ) (l : ZMod (2 * m)) : chirality s k l = chirality s' k l := rfl
    refine ⟨rfl, ?_⟩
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
    ext φ
    let p : ℕ → ZMod (2 * m) → ℤ := fun k l ↦ sgn k l * if chirality s k l = φ then 1 else 0
    have e : subcharge X s φ = subcharge X s' φ + (p x y + p (x + 1) y) := by
      rw [← sum_point X (by omega) y p, ← sum_point X hx y p, subcharge, subcharge,
        ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [← hc]
      simp only [hsd, hsd', add, dimerH, dimerA, p]
      push_cast
      ring
    rw [e]
    simp only [p, h3, sgn_succ]
    ring
  | around c x y =>
    set s := add c (add (dimerH x y) (dimerH x (y + 1))) with hsd
    set s' := add c (add (dimerB false x y) (dimerB true x y)) with hsd'
    have hc' (k : ℕ) (l : ZMod (2 * m)) : crossing s k l = crossing s' k l := by
      simp only [crossing, hsd, hsd', add, dimerH, dimerB, true_and]
      push_cast
      ring
    have hc (k : ℕ) (l : ZMod (2 * m)) : chirality s k l = chirality s' k l :=
      sum_congr rfl fun _ _ ↦ hc' _ _
    refine ⟨funext fun l ↦ hc X l, ?_⟩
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
    ext φ
    let p : ℕ → ZMod (2 * m) → ℤ := fun k l ↦ sgn k l * if chirality s k l = φ then 1 else 0
    have e : subcharge X s φ = subcharge X s' φ + (p x y + p x (y + 1)) := by
      rw [← sum_point X hx y p, ← sum_point X hx (y + 1) p, subcharge, subcharge,
        ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [← hc]
      simp only [hsd, hsd', add, dimerH, dimerB, p]
      push_cast
      ring
    rw [e]
    simp only [p, h3, sgn_add_one]
    ring

/-- The states of a cylinder of length `X` and circumference `Y`. -/
abbrev State (X Y : ℕ) : Type := {s : Occupation Y // IsState X s}

/-- Two states are in the same fragment if flips connect them. -/
def Connected (X : ℕ) {Y : ℕ} : State X Y → State X Y → Prop :=
  Relation.EqvGen fun s s' ↦ Flip s.val s'.val

/-- **The flux and the subcharges are the same in a fragment.** -/
theorem Connected.conserved {X : ℕ} {s s' : State X (2 * m)} (h : Connected X s s') :
    flux X s.val = flux X s'.val ∧ subcharge X s.val = subcharge X s'.val := by
  induction h with
  | rel s s' h => exact h.conserved s.property s'.property
  | refl _ => exact ⟨rfl, rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ h1 h2 => exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- A state is frozen if no flip is possible. -/
def IsFrozen {Y : ℕ} (s : Occupation Y) : Prop := ∀ s', ¬ Flip s s' ∧ ¬ Flip s' s

/-- The fragment of a frozen state has no other states. -/
theorem Connected.eq_of_isFrozen {X Y : ℕ} {s s' : State X Y} (h : Connected X s s') :
    (IsFrozen s.val → s = s') ∧ (IsFrozen s'.val → s = s') := by
  induction h with
  | rel s s' h => exact ⟨fun hs ↦ absurd h (hs _).1, fun hs ↦ absurd h (hs _).2⟩
  | refl _ => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | symm _ _ _ ih => exact ⟨fun h ↦ (ih.2 h).symm, fun h ↦ (ih.1 h).symm⟩
  | trans _ _ _ _ _ h1 h2 =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have e := h1.1 h
      exact e.trans (h2.1 (e ▸ h))
    · have e := h2.2 h
      exact (h1.2 (e ▸ h)).trans e

end LGT.BilayerDimer
