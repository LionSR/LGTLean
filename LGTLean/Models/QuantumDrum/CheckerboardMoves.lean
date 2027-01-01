/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumDrum.ClosePacked

/-!
# Ring exchanges in the checkerboard drum

The **checkerboard drum** of arXiv:2208.13800v3 is the set of configurations of hard-core particles
connected by ring exchanges to the reference configuration with particles at `x ≡ y (mod 4)`. The
particles lie on diagonals, the *wires* of the source, and every plaquette with two particles can be
turned, unless the next one on the same wire is turned already.

This file describes a family of configurations of this drum. The wires are taken in pairs. A letter
in `Fin 5` at a position along a pair says whether the plaquette of the first wire is turned
(`First`), whether that of the second wire is turned (`Second`), and, if both are, whether the
plaquette between them is turned as well (the letter `4`). The source counts the configurations of
one set of parallel wires at a time; a configuration with the letter `4` in one place and turned
plaquettes of the original wires in another is not among them.

* `Occupied`, `config`: the configuration with given letters.
* `exclusion_config`: no two particles are on neighbouring sites.
* `flip_config`: lowering a letter is one ring exchange.
-/

open Finset Relation

namespace LGT.QuantumDrum

/-! ### The drum -/

/-- The reference configuration of the checkerboard drum: particles at `x ≡ y (mod 4)`. -/
def checkerboardReference (L : ℕ) : Finset (ℕ × ℕ) := (box L).filter fun p ↦ p.1 % 4 = p.2 % 4

/-- **The checkerboard drum**: the configurations connected to the reference configuration by ring
exchanges. -/
def checkerboardDrum (L : ℕ) : Set (Finset (ℕ × ℕ)) := fragment L (checkerboardReference L)

/-! ### Letters on pairs of wires -/

/-- The letters `1`, `3`, `4`: the plaquette of the first wire is turned. -/
def First (l : Fin 5) : Prop := l = 1 ∨ l = 3 ∨ l = 4

/-- The letters `2`, `3`, `4`: the plaquette of the second wire is turned. -/
def Second (l : Fin 5) : Prop := l = 2 ∨ l = 3 ∨ l = 4

instance : DecidablePred First := fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))
instance : DecidablePred Second := fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- Two letters that may follow each other along the wires. -/
def Follows (l m : Fin 5) : Prop := ¬(First l ∧ First m) ∧ ¬(Second l ∧ Second m)

instance (l m : Fin 5) : Decidable (Follows l m) := inferInstanceAs (Decidable (_ ∧ _))

/-- The site `(a, b)` has a particle in the configuration with the letters `g`. The letter
`g (x, y)`, for `x ≡ y (mod 8)`, belongs to the plaquettes with the lower corners `(x, y)` on the
first wire, `(x - 2, y + 2)` on the second wire, and `(x - 1, y + 1)` between them; the last one is
turned for the letter `4`. -/
def Occupied (g : ℤ × ℤ → Fin 5) (a b : ℤ) : Prop :=
  ((a - b) % 8 = 0 ∧ ¬First (g (a, b)) ∧ ¬First (g (a - 1, b - 1))) ∨
  ((a - b) % 8 = 1 ∧ First (g (a - 1, b))) ∨
  ((a - b) % 8 = 3 ∧ Second (g (a + 2, b - 3))) ∨
  ((a - b) % 8 = 4 ∧ ¬Second (g (a + 2, b - 2)) ∧ ¬Second (g (a + 1, b - 3))) ∨
  ((a - b) % 8 = 5 ∧ Second (g (a + 1, b - 2)) ∧ g (a + 1, b - 2) ≠ 4) ∨
  ((a - b) % 8 = 6 ∧ (g (a + 1, b - 1) = 4 ∨ g (a, b - 2) = 4)) ∨
  ((a - b) % 8 = 7 ∧ First (g (a, b - 1)) ∧ g (a, b - 1) ≠ 4)

instance (g : ℤ × ℤ → Fin 5) (a b : ℤ) : Decidable (Occupied g a b) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The letters follow each other along the wires. -/
def Valid (g : ℤ × ℤ → Fin 5) : Prop := ∀ x y, Follows (g (x, y)) (g (x + 1, y + 1))

section

variable {g : ℤ × ℤ → Fin 5} {a b : ℤ}

theorem occupied_zero (h : (a - b) % 8 = 0) :
    Occupied g a b ↔ ¬First (g (a, b)) ∧ ¬First (g (a - 1, b - 1)) := by simp [Occupied, h]

theorem occupied_one (h : (a - b) % 8 = 1) : Occupied g a b ↔ First (g (a - 1, b)) := by
  simp [Occupied, h]

theorem occupied_two (h : (a - b) % 8 = 2) : ¬Occupied g a b := by simp [Occupied, h]

theorem occupied_three (h : (a - b) % 8 = 3) : Occupied g a b ↔ Second (g (a + 2, b - 3)) := by
  simp [Occupied, h]

theorem occupied_four (h : (a - b) % 8 = 4) :
    Occupied g a b ↔ ¬Second (g (a + 2, b - 2)) ∧ ¬Second (g (a + 1, b - 3)) := by
  simp [Occupied, h]

theorem occupied_five (h : (a - b) % 8 = 5) :
    Occupied g a b ↔ Second (g (a + 1, b - 2)) ∧ g (a + 1, b - 2) ≠ 4 := by simp [Occupied, h]

theorem occupied_six (h : (a - b) % 8 = 6) :
    Occupied g a b ↔ g (a + 1, b - 1) = 4 ∨ g (a, b - 2) = 4 := by simp [Occupied, h]

theorem occupied_seven (h : (a - b) % 8 = 7) :
    Occupied g a b ↔ First (g (a, b - 1)) ∧ g (a, b - 1) ≠ 4 := by simp [Occupied, h]

theorem first_four {l : Fin 5} (h : l = 4) : First l := Or.inr (Or.inr h)

theorem second_four {l : Fin 5} (h : l = 4) : Second l := Or.inr (Or.inr h)

theorem residue_cases (d : ℤ) : d % 8 = 0 ∨ d % 8 = 1 ∨ d % 8 = 2 ∨ d % 8 = 3 ∨ d % 8 = 4 ∨
    d % 8 = 5 ∨ d % 8 = 6 ∨ d % 8 = 7 := by omega

theorem Valid.next (hg : Valid g) {x y x' y' : ℤ} (hx : x' = x + 1) (hy : y' = y + 1) :
    Follows (g (x, y)) (g (x', y')) := by
  subst hx hy
  exact hg x y

theorem Occupied.not_right (hg : Valid g) (h : Occupied g a b) : ¬Occupied g (a + 1) b := by
  intro h'
  rcases residue_cases (a - b) with hd | hd | hd | hd | hd | hd | hd | hd
  · rw [occupied_one (by omega), add_sub_cancel_right] at h'
    exact ((occupied_zero hd).1 h).1 h'
  · exact occupied_two (by omega) h'
  · exact occupied_two hd h
  · rw [occupied_four (by omega), show a + 1 + 1 = a + 2 by ring] at h'
    exact h'.2 ((occupied_three hd).1 h)
  · rw [occupied_five (by omega), show a + 1 + 1 = a + 2 by ring] at h'
    exact ((occupied_four hd).1 h).1 h'.1
  · rw [occupied_six (by omega)] at h'
    have h1 := (occupied_five hd).1 h
    exact h'.elim (fun h' ↦ (hg.next (by ring) (by ring)).2 ⟨h1.1, second_four h'⟩) h1.2
  · rw [occupied_seven (by omega)] at h'
    exact ((occupied_six hd).1 h).elim h'.2
      fun h ↦ (hg.next rfl (by ring)).1 ⟨first_four h, h'.1⟩
  · rw [occupied_zero (by omega), add_sub_cancel_right] at h'
    exact h'.2 ((occupied_seven hd).1 h).1

theorem Occupied.not_above (hg : Valid g) (h : Occupied g a b) : ¬Occupied g a (b + 1) := by
  intro h'
  rcases residue_cases (a - b) with hd | hd | hd | hd | hd | hd | hd | hd
  · rw [occupied_seven (by omega), add_sub_cancel_right] at h'
    exact ((occupied_zero hd).1 h).1 h'.1
  · rw [occupied_zero (by omega), add_sub_cancel_right] at h'
    exact h'.2 ((occupied_one hd).1 h)
  · exact occupied_two hd h
  · exact occupied_two (by omega) h'
  · rw [occupied_three (by omega), show b + 1 - 3 = b - 2 by ring] at h'
    exact ((occupied_four hd).1 h).1 h'
  · rw [occupied_four (by omega), show b + 1 - 3 = b - 2 by ring] at h'
    exact h'.2 ((occupied_five hd).1 h).1
  · rw [occupied_five (by omega), show b + 1 - 2 = b - 1 by ring] at h'
    exact ((occupied_six hd).1 h).elim h'.2
      fun h ↦ (hg.next rfl (by ring)).2 ⟨second_four h, h'.1⟩
  · rw [occupied_six (by omega), add_sub_cancel_right, show b + 1 - 2 = b - 1 by ring] at h'
    have h1 := (occupied_seven hd).1 h
    exact h'.elim (fun h' ↦ (hg.next rfl (by ring)).1 ⟨h1.1, first_four h'⟩) h1.2

/-! ### One letter less -/

variable {g' : ℤ × ℤ → Fin 5} {x y : ℤ}

/-- A plaquette of the first wire is turned. -/
theorem occupied_first (hxy : (x - y) % 8 = 0)
    (h1 : ∀ u v, First (g (u, v)) ↔ First (g' (u, v)) ∨ (u = x ∧ v = y))
    (h2 : ∀ u v, Second (g (u, v)) ↔ Second (g' (u, v)))
    (h4 : ∀ u v, g (u, v) = 4 ↔ g' (u, v) = 4)
    (_ : ¬First (g' (x, y))) (_ : g' (x, y) ≠ 4) :
    Occupied g a b ↔ Occupied g' a b ∧ ¬((a = x ∧ b = y) ∨ (a = x + 1 ∧ b = y + 1)) ∨
      (a = x + 1 ∧ b = y) ∨ (a = x ∧ b = y + 1) := by
  rcases residue_cases (a - b) with hd | hd | hd | hd | hd | hd | hd | hd
  · rw [occupied_zero hd, occupied_zero hd]; grind
  · rw [occupied_one hd, occupied_one hd]; grind
  · simp only [occupied_two hd]; grind
  · rw [occupied_three hd, occupied_three hd]; grind
  · rw [occupied_four hd, occupied_four hd]; grind
  · rw [occupied_five hd, occupied_five hd]; grind
  · rw [occupied_six hd, occupied_six hd]; grind
  · rw [occupied_seven hd, occupied_seven hd]; grind

/-- A plaquette of the second wire is turned. -/
theorem occupied_second (hxy : (x - y) % 8 = 0)
    (h1 : ∀ u v, First (g (u, v)) ↔ First (g' (u, v)))
    (h2 : ∀ u v, Second (g (u, v)) ↔ Second (g' (u, v)) ∨ (u = x ∧ v = y))
    (h4 : ∀ u v, g (u, v) = 4 ↔ g' (u, v) = 4)
    (_ : ¬Second (g' (x, y))) (_ : g' (x, y) ≠ 4) :
    Occupied g a b ↔ Occupied g' a b ∧ ¬((a = x - 2 ∧ b = y + 2) ∨ (a = x - 1 ∧ b = y + 3)) ∨
      (a = x - 1 ∧ b = y + 2) ∨ (a = x - 2 ∧ b = y + 3) := by
  rcases residue_cases (a - b) with hd | hd | hd | hd | hd | hd | hd | hd
  · rw [occupied_zero hd, occupied_zero hd]; grind
  · rw [occupied_one hd, occupied_one hd]; grind
  · simp only [occupied_two hd]; grind
  · rw [occupied_three hd, occupied_three hd]; grind
  · rw [occupied_four hd, occupied_four hd]; grind
  · rw [occupied_five hd, occupied_five hd]; grind
  · rw [occupied_six hd, occupied_six hd]; grind
  · rw [occupied_seven hd, occupied_seven hd]; grind

/-- The plaquette between two turned ones is turned. -/
theorem occupied_between (hxy : (x - y) % 8 = 0)
    (h1 : ∀ u v, First (g (u, v)) ↔ First (g' (u, v)))
    (h2 : ∀ u v, Second (g (u, v)) ↔ Second (g' (u, v)))
    (h4 : ∀ u v, g (u, v) = 4 ↔ g' (u, v) = 4 ∨ (u = x ∧ v = y))
    (_ : First (g' (x, y))) (_ : Second (g' (x, y))) (_ : g' (x, y) ≠ 4) :
    Occupied g a b ↔ Occupied g' a b ∧ ¬((a = x ∧ b = y + 1) ∨ (a = x - 1 ∧ b = y + 2)) ∨
      (a = x - 1 ∧ b = y + 1) ∨ (a = x ∧ b = y + 2) := by
  rcases residue_cases (a - b) with hd | hd | hd | hd | hd | hd | hd | hd
  · rw [occupied_zero hd, occupied_zero hd]; grind
  · rw [occupied_one hd, occupied_one hd]; grind
  · simp only [occupied_two hd]; grind
  · rw [occupied_three hd, occupied_three hd]; grind
  · rw [occupied_four hd, occupied_four hd]; grind
  · rw [occupied_five hd, occupied_five hd]; grind
  · rw [occupied_six hd, occupied_six hd]; grind
  · rw [occupied_seven hd, occupied_seven hd]; grind

end

/-! ### Configurations with letters -/

/-- The configuration of the open lattice with the letters `g`. -/
def config (L : ℕ) (g : ℤ × ℤ → Fin 5) : Finset (ℕ × ℕ) :=
  (box L).filter fun p ↦ Occupied g p.1 p.2

theorem mem_config {L : ℕ} {g : ℤ × ℤ → Fin 5} {a b : ℕ} :
    (a, b) ∈ config L g ↔ (a < L ∧ b < L) ∧ Occupied g a b := by
  simp [config, box]

/-- All three plaquettes of a letter that is not `0` lie in the lattice. -/
def Supported (L : ℕ) (g : ℤ × ℤ → Fin 5) : Prop :=
  ∀ x y, g (x, y) ≠ 0 → (x - y) % 8 = 0 ∧ 2 ≤ x ∧ x + 1 < L ∧ 0 ≤ y ∧ y + 3 < L

theorem config_zero (L : ℕ) : config L (fun _ ↦ 0) = checkerboardReference L := by
  ext ⟨a, b⟩
  have h1 : ¬First 0 := by decide
  have h2 : ¬Second 0 := by decide
  rw [mem_config]
  simp only [checkerboardReference, box, mem_filter, mem_product, mem_range, Occupied, h1, h2]
  norm_num
  omega

theorem exclusion_config (L : ℕ) {g : ℤ × ℤ → Fin 5} (hg : Valid g) : Exclusion (config L g) := by
  rintro ⟨a, b⟩ hp
  have h := (mem_config.1 hp).2
  refine ⟨fun h' ↦ h.not_right hg ?_, fun h' ↦ h.not_above hg ?_⟩
  · exact_mod_cast (mem_config.1 h').2
  · exact_mod_cast (mem_config.1 h').2

theorem exchange_config {L : ℕ} {g g' : ℤ × ℤ → Fin 5} {p q r s : ℕ × ℕ}
    (hp : p ∈ config L g') (hq : q ∈ config L g') (hr : r ∈ box L) (hs : s ∈ box L)
    (hr' : ¬Occupied g' r.1 r.2) (hs' : ¬Occupied g' s.1 s.2)
    (h : ∀ a b : ℕ, Occupied g a b ↔ Occupied g' a b ∧ ¬((a, b) = p ∨ (a, b) = q) ∨
      (a, b) = r ∨ (a, b) = s) :
    Exchange {p, q} {r, s} (config L g') (config L g) := by
  refine ⟨by simp [insert_subset_iff, hp, hq], ?_, ?_⟩
  · simp only [disjoint_insert_left, disjoint_singleton_left]
    exact ⟨fun h ↦ hr' (mem_filter.1 h).2, fun h ↦ hs' (mem_filter.1 h).2⟩
  · ext ⟨a, b⟩
    have hb : (a, b) ∈ box L ↔ a < L ∧ b < L := by simp [box]
    simp only [mem_union, mem_sdiff, mem_insert, mem_singleton, mem_config, h]
    rw [← hb]
    constructor
    · tauto
    · rintro (h | h | h)
      · tauto
      · exact ⟨h ▸ hr, .inr (.inl h)⟩
      · exact ⟨h ▸ hs, .inr (.inr h)⟩

/-- The letter before the last move. -/
def lower : Fin 5 → Fin 5 := ![0, 0, 0, 1, 3]

theorem lower_lt : ∀ l, l ≠ 0 → lower l < l := by decide

theorem First.of_lower : ∀ l, First (lower l) → First l := by decide

theorem Second.of_lower : ∀ l, Second (lower l) → Second l := by decide

theorem Valid.update_lower {g : ℤ × ℤ → Fin 5} (hg : Valid g) (p : ℤ × ℤ) :
    Valid (Function.update g p (lower (g p))) := by
  have h (q : ℤ × ℤ) : (First (Function.update g p (lower (g p)) q) → First (g q)) ∧
      (Second (Function.update g p (lower (g p)) q) → Second (g q)) := by
    by_cases hq : q = p
    · subst hq
      simpa using And.intro (First.of_lower (g q)) (Second.of_lower (g q))
    · simp [Function.update_of_ne hq]
  exact fun x y ↦ ⟨fun h' ↦ (hg x y).1 ⟨(h _).1 h'.1, (h _).1 h'.2⟩,
    fun h' ↦ (hg x y).2 ⟨(h _).2 h'.1, (h _).2 h'.2⟩⟩

/-- **One letter less is one ring exchange less.** -/
theorem flip_config {L : ℕ} {g : ℤ × ℤ → Fin 5} (hg : Valid g) {x y : ℤ}
    (h0 : g (x, y) ≠ 0) (hxy : (x - y) % 8 = 0) (hx : 2 ≤ x) (hxL : x + 1 < L) (hy : 0 ≤ y)
    (hyL : y + 3 < L) :
    Flip L (config L (Function.update g (x, y) (lower (g (x, y))))) (config L g) := by
  refine ⟨exclusion_config L (hg.update_lower _), exclusion_config L hg, ?_⟩
  obtain ⟨x, rfl⟩ : ∃ n : ℕ, x = n + 2 := ⟨(x - 2).toNat, by omega⟩
  obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le hy
  set g' := Function.update g ((x : ℤ) + 2, (y : ℤ)) (lower (g ((x : ℤ) + 2, (y : ℤ)))) with hg'
  have hne (u v : ℤ) (h : ¬(u = x + 2 ∧ v = y)) : g' (u, v) = g (u, v) :=
    Function.update_of_ne (by simpa using h) _ _
  have he : g' ((x : ℤ) + 2, (y : ℤ)) = lower (g ((x : ℤ) + 2, (y : ℤ))) := by simp [hg']
  have hb (u v : ℕ) (hu : u ≤ x + 3) (hv : v ≤ y + 3) : (u, v) ∈ box L := by
    simp only [box, mem_product, mem_range]; omega
  have n1 := (hg.update_lower (x + 2, y)).next (x := x + 1) (y := y - 1) (x' := x + 2) (y' := y)
    (by ring) (by ring)
  have n2 := (hg.update_lower (x + 2, y)).next (x := x + 2) (y := y) (x' := x + 3) (y' := y + 1)
    (by ring) (by ring)
  have m1 := hg.next (x := x + 1) (y := y - 1) (x' := x + 2) (y' := y) (by ring) (by ring)
  have m2 := hg.next (x := x + 2) (y := y) (x' := x + 3) (y' := y + 1) (by ring) (by ring)
  have e1 := hne (x + 1) (y - 1) (by omega)
  have e2 := hne (x + 3) (y + 1) (by omega)
  have hpt (P : Fin 5 → Prop) (Q : Prop) (h1 : P (g (x + 2, y)) ↔ P (g' (x + 2, y)) ∨ Q) (u v : ℤ) :
      P (g (u, v)) ↔ P (g' (u, v)) ∨ (u = x + 2 ∧ v = y) ∧ Q := by
    by_cases h : u = x + 2 ∧ v = y
    · obtain ⟨rfl, rfl⟩ := h
      simpa using h1
    · rw [hne u v h]; simp [h]
  have a1 : (x : ℤ) + 2 - 1 = x + 1 := by ring
  have a2 : (x : ℤ) + 1 + 2 = x + 3 := by ring
  have a3 : (x : ℤ) + 1 + 1 = x + 2 := by ring
  have a4 : (x : ℤ) + 3 - 1 = x + 2 := by ring
  have b1 : (y : ℤ) + 1 - 1 = y := by ring
  have b2 : (y : ℤ) + 2 - 2 = y := by ring
  have b3 : (y : ℤ) + 2 - 3 = y - 1 := by ring
  have b4 : (y : ℤ) + 3 - 2 = y + 1 := by ring
  have b5 : (y : ℤ) + 3 - 3 = y := by ring
  have b6 : (y : ℤ) + 1 - 2 = y - 1 := by ring
  have b7 : (y : ℤ) + 2 - 1 = y + 1 := by ring
  generalize hl : g ((x : ℤ) + 2, (y : ℤ)) = l at *
  have hl5 : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
  -- the three kinds of moves
  have hfirst (hh : First l) (hh' : ¬First (lower l)) (hs : Second l ↔ Second (lower l))
      (h4 : l ≠ 4) (h4' : lower l ≠ 4) : Exchange (diagonal (x + 2) y) (antidiagonal (x + 2) y)
        (config L g') (config L g) := by
    refine exchange_config (mem_config.2 ⟨by omega, ?_⟩) (mem_config.2 ⟨by omega, ?_⟩)
      (hb _ _ (by omega) (by omega)) (hb _ _ (by omega) (by omega)) ?_ ?_ fun a b ↦ ?_
    · push_cast
      rw [occupied_zero (by omega), a1]
      grind [Follows]
    · push_cast
      rw [occupied_zero (by omega)]
      grind [Follows]
    · push_cast
      rw [occupied_one (by omega)]
      grind [Follows]
    · push_cast
      rw [occupied_seven (by omega), b1]
      grind [Follows]
    · rw [occupied_first hxy (g' := g') (by grind) (by grind) (by grind) (by grind) (by grind)]
      grind
  have hsecond (hh : Second l) (hh' : ¬Second (lower l)) (hs : First l ↔ First (lower l))
      (h4 : l ≠ 4) (h4' : lower l ≠ 4) : Exchange (diagonal x (y + 2)) (antidiagonal x (y + 2))
        (config L g') (config L g) := by
    refine exchange_config (mem_config.2 ⟨by omega, ?_⟩) (mem_config.2 ⟨by omega, ?_⟩)
      (hb _ _ (by omega) (by omega)) (hb _ _ (by omega) (by omega)) ?_ ?_ fun a b ↦ ?_
    · push_cast
      rw [occupied_four (by omega), b2, b3]
      grind [Follows]
    · push_cast
      rw [occupied_four (by omega)]
      grind [Follows]
    · push_cast
      rw [occupied_five (by omega)]
      grind [Follows]
    · push_cast
      rw [occupied_three (by omega)]
      grind [Follows]
    · rw [occupied_second hxy (g' := g') (by grind) (by grind) (by grind) (by grind) (by grind)]
      grind
  rcases hl5 with rfl | rfl | rfl | rfl
  · exact ⟨x + 2, y, by omega, by omega, .inl (hfirst (by decide) (by decide) (by decide)
      (by decide) (by decide))⟩
  · exact ⟨x, y + 2, by omega, by omega, .inl (hsecond (by decide) (by decide) (by decide)
      (by decide) (by decide))⟩
  · exact ⟨x, y + 2, by omega, by omega, .inl (hsecond (by decide) (by decide) (by decide)
      (by decide) (by decide))⟩
  · have k1 : First 4 := by decide
    have k2 : Second 4 := by decide
    have k3 : lower 4 = 3 := by decide
    have k4 : First 3 := by decide
    have k5 : Second 3 := by decide
    have k6 : (3 : Fin 5) ≠ 4 := by decide
    rw [k3] at he
    refine ⟨x + 1, y + 1, by omega, by omega, .inr ?_⟩
    refine exchange_config (mem_config.2 ⟨by omega, ?_⟩) (mem_config.2 ⟨by omega, ?_⟩)
      (hb _ _ (by omega) (by omega)) (hb _ _ (by omega) (by omega)) ?_ ?_ fun a b ↦ ?_
    · push_cast
      rw [occupied_seven (by omega)]
      grind [Follows]
    · push_cast
      rw [occupied_five (by omega)]
      grind [Follows]
    · push_cast
      rw [occupied_six (by omega)]
      grind [Follows, first_four]
    · push_cast
      rw [occupied_six (by omega)]
      grind [Follows, first_four]
    · rw [occupied_between hxy (g' := g') (by grind) (by grind) (by grind) (by grind) (by grind)
        (by grind)]
      grind

end LGT.QuantumDrum
