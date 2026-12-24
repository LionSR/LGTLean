/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareRectangle
import LGTLean.Reduction.Digital.Sequence

/-!
# The even–odd splittings of the square lattice

The scheme of arXiv:1607.08121 for the plane needs the parity of the plaquettes and of the
vertices, the two directions of the links, and a move of the controls from the even to the odd
plaquettes (`LGT.Digital.EvenOddSplitting`, `LGT.Digital.LinkSplitting`). Two square lattices have
them:

* **the open lattice** with `m × n` plaquettes, for all `m` and `n`. The source counts `(L-1)²`
  plaquettes and `2L(L-1)` links (line 1490), those of the open `L × L` lattice `m = n = L - 1`
  (`LGT.Digital.card_plaquettes_and_links_squareRectangle`). When there are more even than odd
  plaquettes, one control has no odd plaquette to go to, and it rests in the second step. The move
  chosen here goes along the rows: to the right from an even plaquette of an even row, to the left
  in an odd row, and up from the last column of an even row, where the control of the last row
  rests;
* **the `L × L` torus** for even `L`, where every control moves one plaquette to the right. For
  odd `L` the parity `x₁ + x₂` is not defined on the torus.

On both, distinct plaquettes of the same parity share no link
(`LGT.Digital.disjoint_links_rectanglePlaquette`, `LGT.Digital.disjoint_plaquetteLinks`), which is
the reason of the source for the split: "every link is shared by two plaquettes" (line 554). On
the torus every horizontal link `(w, 1)` is a link of the plaquettes at `w` and `w - 2̂`, every
vertical link `(w, 2)` of those at `w` and `w - 1̂`, and every link lies in exactly one even and
one odd plaquette (`LGT.Digital.existsUnique_plaquetteParity_mem_plaquetteLinks`); on the open
lattice a link of the boundary lies in one plaquette only.

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the vertices
in `ℤ²` (lines 149–152), the magnetic step in two parts (lines 554–611), the four link sets (lines
660–665), and the numbers of plaquettes and links (line 1490).

## Main definitions

* `LGT.Digital.rectanglePlaquettes`, `LGT.Digital.rectangleLinks` — the splittings of the open
  lattice.
* `LGT.Digital.torusPlaquettes`, `LGT.Digital.torusLinks` — those of the torus of even size.

## Main results

* `LGT.Digital.evenOdd_magnetic_evolution_rectangle`,
  `LGT.Digital.evenOdd_magnetic_evolution_torus` — `W_{Be} W_{Bo} = e^{-i H_B τ}` exactly on the
  open lattice and on the torus.
* `LGT.Digital.card_plaquettes_and_links_squareRectangle` — the count of line 1490.
-/

open Matrix NormedSpace

noncomputable section

namespace LGT

namespace Digital

/-! ### The torus -/

section Torus

variable {G : Type*} [Group G] {L : ℕ}

/-- The links of the plaquette at `v`: `(v, 1)`, `(v + 1̂, 2)`, `(v + 2̂, 1)` and `(v, 2)`. -/
def plaquetteLinks (v : ZMod L × ZMod L) : Finset ((ZMod L × ZMod L) × Bool) :=
  {(v, false), ((v.1 + 1, v.2), true), ((v.1, v.2 + 1), false), (v, true)}

/-- **A plaquette acts on its own links only**: its holonomy depends on the configuration of its
four links alone. -/
theorem holonomy_squarePlaquette_congr {v : ZMod L × ZMod L}
    {g g' : (ZMod L × ZMod L) × Bool → G} (h : ∀ e ∈ plaquetteLinks v, g e = g' e) :
    (squarePlaquette v).holonomy g = (squarePlaquette v).holonomy g' := by
  simp only [holonomy_squarePlaquette]
  rw [h _ (by simp [plaquetteLinks]), h ((v.1 + 1, v.2), true) (by simp [plaquetteLinks]),
    h ((v.1, v.2 + 1), false) (by simp [plaquetteLinks]), h (v, true) (by simp [plaquetteLinks])]

/-- **A horizontal link lies in two plaquettes**: `(w, 1)` is a link of the plaquettes at `w`
and at `w - 2̂`. Source: arXiv:1607.08121, line 554. -/
theorem mem_plaquetteLinks_false {v w : ZMod L × ZMod L} :
    (w, false) ∈ plaquetteLinks v ↔ v = w ∨ v = (w.1, w.2 - 1) := by
  simp only [plaquetteLinks, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    eq_sub_iff_add_eq]
  grind

/-- **A vertical link lies in two plaquettes**: `(w, 2)` is a link of the plaquettes at `w`
and at `w - 1̂`. Source: arXiv:1607.08121, line 554. -/
theorem mem_plaquetteLinks_true {v w : ZMod L × ZMod L} :
    (w, true) ∈ plaquetteLinks v ↔ v = w ∨ v = (w.1 - 1, w.2) := by
  simp only [plaquetteLinks, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    eq_sub_iff_add_eq]
  grind

/-- **The parity of a plaquette**, `x₁ + x₂ mod 2`, defined on the torus when `L` is even.
Source: arXiv:1607.08121, lines 437–442 and 554. -/
def plaquetteParity (hL : 2 ∣ L) (v : ZMod L × ZMod L) : ZMod 2 :=
  ZMod.castHom hL (ZMod 2) (v.1 + v.2)

/-- Every plaquette is even or odd. -/
theorem plaquetteParity_eq_zero_or_eq_one (hL : 2 ∣ L) (v : ZMod L × ZMod L) :
    plaquetteParity hL v = 0 ∨ plaquetteParity hL v = 1 := by
  generalize plaquetteParity hL v = p
  revert p
  decide

theorem plaquetteParity_add (hL : 2 ∣ L) (v w : ZMod L × ZMod L) :
    plaquetteParity hL (v + w) = plaquetteParity hL v + plaquetteParity hL w := by
  simp only [plaquetteParity, Prod.fst_add, Prod.snd_add, map_add]
  ring

theorem plaquetteParity_add_one_fst (hL : 2 ∣ L) (a b : ZMod L) :
    plaquetteParity hL (a + 1, b) = plaquetteParity hL (a, b) + 1 := by
  simp only [plaquetteParity, map_add, map_one]
  ring

theorem plaquetteParity_add_one_snd (hL : 2 ∣ L) (a b : ZMod L) :
    plaquetteParity hL (a, b + 1) = plaquetteParity hL (a, b) + 1 := by
  simp only [plaquetteParity, map_add, map_one]
  ring

theorem plaquetteParity_mk_sub_one (hL : 2 ∣ L) (a b : ZMod L) :
    plaquetteParity hL (a - 1, b) = plaquetteParity hL (a, b) + 1 := by
  simp only [plaquetteParity, map_add, map_sub, map_one]
  generalize ZMod.castHom hL (ZMod 2) a = x
  generalize ZMod.castHom hL (ZMod 2) b = y
  revert x y
  decide

theorem plaquetteParity_mk_mk_sub_one (hL : 2 ∣ L) (a b : ZMod L) :
    plaquetteParity hL (a, b - 1) = plaquetteParity hL (a, b) + 1 := by
  simp only [plaquetteParity, map_add, map_sub, map_one]
  generalize ZMod.castHom hL (ZMod 2) a = x
  generalize ZMod.castHom hL (ZMod 2) b = y
  revert x y
  decide

private theorem ne_add_one_zmod_two (x : ZMod 2) : x ≠ x + 1 := by
  revert x
  decide

/-- **Plaquettes of the same parity share no link**: the stators of all even plaquettes, or of
all odd ones, can be created at once, each link belonging to one stator. Source:
arXiv:1607.08121, line 554. -/
theorem disjoint_plaquetteLinks (hL : 2 ∣ L) {v w : ZMod L × ZMod L} (hvw : v ≠ w)
    (hp : plaquetteParity hL v = plaquetteParity hL w) :
    Disjoint (plaquetteLinks v) (plaquetteLinks w) := by
  rw [Finset.disjoint_left]
  rintro ⟨u, (_ | _)⟩ hv hw
  · rw [mem_plaquetteLinks_false] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · exact hvw rfl
    · exact ne_add_one_zmod_two _ (hp.trans (plaquetteParity_mk_mk_sub_one hL _ _))
    · exact ne_add_one_zmod_two _ (hp.symm.trans (plaquetteParity_mk_mk_sub_one hL _ _))
    · exact hvw rfl
  · rw [mem_plaquetteLinks_true] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · exact hvw rfl
    · exact ne_add_one_zmod_two _ (hp.trans (plaquetteParity_mk_sub_one hL _ _))
    · exact ne_add_one_zmod_two _ (hp.symm.trans (plaquetteParity_mk_sub_one hL _ _))
    · exact hvw rfl

/-- **Every link lies in exactly one plaquette of each parity**, so that every link takes part
in one stator of the even step and one of the odd step. Source: arXiv:1607.08121, line 554. -/
theorem existsUnique_plaquetteParity_mem_plaquetteLinks (hL : 2 ∣ L)
    (e : (ZMod L × ZMod L) × Bool) (a : ZMod 2) :
    ∃! v, plaquetteParity hL v = a ∧ e ∈ plaquetteLinks v := by
  obtain ⟨u, b⟩ := e
  have key : ∀ x y : ZMod 2, y = x + 1 → (x = a ∨ y = a) ∧ ¬(x = a ∧ y = a) := by
    revert a
    decide
  cases b
  · obtain ⟨hex, huniq⟩ := key _ _ (plaquetteParity_mk_mk_sub_one hL u.1 u.2)
    simp only [mem_plaquetteLinks_false]
    rcases hex with h | h
    · refine ⟨u, ⟨h, Or.inl rfl⟩, ?_⟩
      rintro v ⟨hv, rfl | rfl⟩
      · rfl
      · exact absurd ⟨h, hv⟩ huniq
    · refine ⟨(u.1, u.2 - 1), ⟨h, Or.inr rfl⟩, ?_⟩
      rintro v ⟨hv, rfl | rfl⟩
      · exact absurd ⟨hv, h⟩ huniq
      · rfl
  · obtain ⟨hex, huniq⟩ := key _ _ (plaquetteParity_mk_sub_one hL u.1 u.2)
    simp only [mem_plaquetteLinks_true]
    rcases hex with h | h
    · refine ⟨u, ⟨h, Or.inl rfl⟩, ?_⟩
      rintro v ⟨hv, rfl | rfl⟩
      · rfl
      · exact absurd ⟨h, hv⟩ huniq
    · refine ⟨(u.1 - 1, u.2), ⟨h, Or.inr rfl⟩, ?_⟩
      rintro v ⟨hv, rfl | rfl⟩
      · exact absurd ⟨hv, h⟩ huniq
      · rfl

/-- Moving the controls one plaquette to the right takes the even plaquettes of the torus to the
odd ones. Source: arXiv:1607.08121, lines 554–556 and 611. -/
def evenToOdd (hL : 2 ∣ L) :
    {v : ZMod L × ZMod L // plaquetteParity hL v = 0} ≃
      {v : ZMod L × ZMod L // ¬plaquetteParity hL v = 0} :=
  (Equiv.addRight ((1, 0) : ZMod L × ZMod L)).subtypeEquiv fun v ↦ by
    have h10 : plaquetteParity hL ((1, 0) : ZMod L × ZMod L) = 1 := by
      change ZMod.castHom hL (ZMod 2) (1 + 0) = 1
      rw [add_zero, map_one]
    rw [Equiv.coe_addRight, plaquetteParity_add, h10]
    generalize plaquetteParity hL v = x
    revert x
    decide

/-- **The even–odd splitting of the plaquettes of the torus**, `L` even: the controls move one
plaquette to the right. Source: arXiv:1607.08121, lines 437–442, 554–556 and 611. -/
def torusPlaquettes (hL : 2 ∣ L) : EvenOddSplitting (ZMod L × ZMod L) where
  parity := plaquetteParity hL
  move j := some (evenToOdd hL j)
  existsUnique_move i := by
    simp only [Option.some.injEq]
    exact (evenToOdd hL).bijective.existsUnique i

/-- **The four link sets of the torus**, `L` even. Source: arXiv:1607.08121, lines 660–665. -/
def torusLinks (hL : 2 ∣ L) : LinkSplitting (squareTorus L) where
  parity := plaquetteParity hL
  vertical := Prod.snd
  parity_dst e := by
    rcases e with ⟨⟨a, b⟩, _ | _⟩ <;>
    · simp only [plaquetteParity, map_add, map_one]
      ring
  eq_of_src_eq h hs := Prod.ext hs h

end Torus

/-! ### The open lattice -/

section Rectangle

variable {m n : ℕ}

/-- **The parity of a site or a plaquette of a rectangle**, `x₁ + x₂ mod 2`. Source:
arXiv:1607.08121, lines 437–442. -/
def rectangleParity (x : Fin m × Fin n) : ZMod 2 :=
  ((x.1 + x.2 : ℕ) : ZMod 2)

theorem rectangleParity_eq_zero_iff (x : Fin m × Fin n) :
    rectangleParity x = 0 ↔ 2 ∣ (x.1 + x.2 : ℕ) :=
  ZMod.natCast_eq_zero_iff _ _

variable (m n) in
/-- **The four link sets of the open lattice** of `(m + 1) × (n + 1)` sites. Source:
arXiv:1607.08121, lines 660–665. -/
def rectangleLinks : LinkSplitting (squareRectangle m n) where
  parity := rectangleParity
  vertical := Sum.isRight
  parity_dst e := by
    rcases e with ⟨a, b⟩ | ⟨a, b⟩ <;>
    · simp only [rectangleParity, Fin.val_succ, Fin.val_castSucc]
      push_cast
      ring
  eq_of_src_eq {e e'} h hs := by
    rcases e with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases e' with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
      simp_all [Fin.ext_iff]

/-- **The motion of the controls on the open lattice**, from the even plaquettes to the odd ones: a
control moves one plaquette to the right in the even rows and one to the left in the odd rows. A
control in the last column of an even row, which cannot move to the right, moves one plaquette
up; in the last row it rests. -/
def rectangleMove (j : {x : Fin m × Fin n // rectangleParity x = 0}) :
    Option {x : Fin m × Fin n // ¬rectangleParity x = 0} :=
  have hj := (rectangleParity_eq_zero_iff j.val).mp j.property
  if hb : 2 ∣ (j.val.2 : ℕ) then
    if ha : (j.val.1 : ℕ) + 1 < m then
      some ⟨(⟨j.val.1 + 1, ha⟩, j.val.2), by rw [rectangleParity_eq_zero_iff]; dsimp only; omega⟩
    else if hb' : (j.val.2 : ℕ) + 1 < n then
      some ⟨(j.val.1, ⟨j.val.2 + 1, hb'⟩), by rw [rectangleParity_eq_zero_iff]; dsimp only; omega⟩
    else none
  else
    some ⟨(⟨j.val.1 - 1, by omega⟩, j.val.2), by
      rw [rectangleParity_eq_zero_iff]; dsimp only; omega⟩

/-- The three motions of `LGT.Digital.rectangleMove`: right, up and left. -/
theorem rectangleMove_eq_some_iff (j : {x : Fin m × Fin n // rectangleParity x = 0})
    (i : {x : Fin m × Fin n // ¬rectangleParity x = 0}) :
    rectangleMove j = some i ↔
      (2 ∣ (j.val.2 : ℕ) ∧ (i.val.1 : ℕ) = j.val.1 + 1 ∧ (i.val.2 : ℕ) = j.val.2) ∨
      (2 ∣ (j.val.2 : ℕ) ∧ (j.val.1 : ℕ) + 1 = m ∧ (i.val.1 : ℕ) = j.val.1 ∧
        (i.val.2 : ℕ) = j.val.2 + 1) ∨
      (¬2 ∣ (j.val.2 : ℕ) ∧ (j.val.1 : ℕ) = i.val.1 + 1 ∧ (i.val.2 : ℕ) = j.val.2) := by
  have hj := (rectangleParity_eq_zero_iff j.val).mp j.property
  have h1 := j.val.1.isLt
  have h2 := i.val.1.isLt
  have h3 := i.val.2.isLt
  unfold rectangleMove
  split_ifs <;> simp only [Option.some.injEq, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff,
    false_iff] <;> omega

variable (m n) in
/-- **The even–odd splitting of the plaquettes of the open lattice** with `m × n` plaquettes, for
all `m` and `n`: the odd plaquettes are reached by moving every control to a neighbouring
plaquette, or by leaving it at rest. Source: arXiv:1607.08121, lines 437–442, 554–556 and 611. -/
def rectanglePlaquettes : EvenOddSplitting (Fin m × Fin n) where
  parity := rectangleParity
  move := rectangleMove
  existsUnique_move i := by
    have hi := (rectangleParity_eq_zero_iff i.val).not.mp i.property
    have h1 := i.val.1.isLt
    have h2 := i.val.2.isLt
    simp only [rectangleMove_eq_some_iff]
    by_cases hb : 2 ∣ (i.val.2 : ℕ)
    · refine ⟨⟨(⟨i.val.1 - 1, by omega⟩, i.val.2), ?_⟩, ?_, ?_⟩
      · rw [rectangleParity_eq_zero_iff]
        dsimp only
        omega
      · dsimp only
        omega
      · rintro ⟨⟨a, b⟩, hj⟩ h
        simp only [Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff] at h ⊢
        omega
    · by_cases ha : (i.val.1 : ℕ) + 1 < m
      · refine ⟨⟨(⟨i.val.1 + 1, ha⟩, i.val.2), ?_⟩, ?_, ?_⟩
        · rw [rectangleParity_eq_zero_iff]
          dsimp only
          omega
        · dsimp only
          omega
        · rintro ⟨⟨a, b⟩, hj⟩ h
          have := a.isLt
          simp only [Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff] at h ⊢
          omega
      · refine ⟨⟨(i.val.1, ⟨i.val.2 - 1, by omega⟩), ?_⟩, ?_, ?_⟩
        · rw [rectangleParity_eq_zero_iff]
          dsimp only
          omega
        · dsimp only
          omega
        · rintro ⟨⟨a, b⟩, hj⟩ h
          have := a.isLt
          simp only [Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff] at h ⊢
          omega

/-- **Plaquettes of the open lattice of the same parity share no link.** Source: arXiv:1607.08121,
line 554. -/
theorem disjoint_links_rectanglePlaquette {p q : Fin m × Fin n} (hpq : p ≠ q)
    (h : rectangleParity p = rectangleParity q) :
    Disjoint (rectanglePlaquette p).links (rectanglePlaquette q).links := by
  have h' : (p.1 + p.2 : ℕ) % 2 = (q.1 + q.2 : ℕ) % 2 :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
  have hne : ¬((p.1 : ℕ) = q.1 ∧ (p.2 : ℕ) = q.2) := fun h ↦
    hpq (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  rw [Finset.disjoint_left]
  intro e hp hq
  simp only [rectanglePlaquette, Lattice.Path.links, insert_empty_eq, Finset.mem_insert,
    Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.ext_iff, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc, reduceCtorEq, false_or, or_false] at hq <;> omega

/-- **The open `L × L` lattice of the source**, `L = m + 1`, has `(L - 1)²` plaquettes and
`2 L (L - 1)` links. Source: arXiv:1607.08121, line 1490. -/
theorem card_plaquettes_and_links_squareRectangle (m : ℕ) :
    Fintype.card (Fin m × Fin m) = m ^ 2 ∧
      Fintype.card ((Fin m × Fin (m + 1)) ⊕ (Fin (m + 1) × Fin m)) = 2 * (m + 1) * m := by
  constructor <;> simp <;> ring

end Rectangle

/-! ### The even–odd magnetic step -/

section Magnetic

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : Type*} [Fintype d]
  [DecidableEq d] (D : G →* Matrix d d ℂ) (lam τ : ℂ)

/-- **The even–odd magnetic step on the torus**, `L` even: `W_{Be} W_{Bo} = e^{-i H_B τ}` on the
controls in `|e⟩`, the controls moved one plaquette to the right in between. Source:
arXiv:1607.08121, lines 554–611 and 704–709. -/
theorem evenOdd_magnetic_evolution_torus {L : ℕ} [NeZero L] (hL : 2 ∣ L) :
    parallelMagneticStep D lam τ squarePlaquette (torusPlaquettes hL).evenPos *
        parallelMagneticStep D lam τ squarePlaquette (torusPlaquettes hL).oddPos *
        attachKet (Pi.single (1 : (torusPlaquettes hL).Even → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : (torusPlaquettes hL).Even → G) (1 : ℂ)) *
        exp ((-Complex.I * τ) • magneticHamiltonian D lam squarePlaquette) :=
  (torusPlaquettes hL).evenOdd_magnetic_evolution squarePlaquette D lam τ

/-- **The even–odd magnetic step on the open lattice** with `(m + 1) × (n + 1)` sites, in particular
on the open `L × L` lattice of the source for every `L`: `W_{Be} W_{Bo} = e^{-i H_B τ}` on the
controls in `|e⟩`, one in each even plaquette. Source: arXiv:1607.08121, lines 554–611
and 704–709. -/
theorem evenOdd_magnetic_evolution_rectangle (m n : ℕ) :
    parallelMagneticStep D lam τ rectanglePlaquette (rectanglePlaquettes m n).evenPos *
        parallelMagneticStep D lam τ rectanglePlaquette (rectanglePlaquettes m n).oddPos *
        attachKet (Pi.single (1 : (rectanglePlaquettes m n).Even → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : (rectanglePlaquettes m n).Even → G) (1 : ℂ)) *
        exp ((-Complex.I * τ) • magneticHamiltonian D lam rectanglePlaquette) :=
  (rectanglePlaquettes m n).evenOdd_magnetic_evolution rectanglePlaquette D lam τ

end Magnetic

end Digital

end LGT
