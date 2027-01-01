/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Sym.Sym2
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic.Tauto

/-!
# Links that interlace in an order of the vertices

Fix a linear order of the vertices of a finite lattice. The Jordan–Wigner string of a hopping
term on the link `e` is the product of the fermion parities over the vertices `l` with
`min e ≤ l < max e`, the **interval** of `e`. The product over these vertices of
`∏_{e' ∋ l} P_{e'}` with `P_{e'}² = 1` is the product of `P_{e'}` over the links with exactly one
end in the interval, the links that **cross** it. This file has the combinatorics of these sets,
without operators.

Two links **interlace** if they have no common vertex and exactly one end of the second lies in the
interval of the first.

## Main results

* `LGT.Lattice.mem_interlaced_comm`: interlacing is symmetric.
* `LGT.Lattice.Path.mem_interlaced_iff`: for a path from `x` to `y` and a link `e'` that has no
  vertex in common with the links of the path, the number of links of the path that interlace with
  `e'` is odd if and only if exactly one of `x` and `y` lies in the interval of `e'`. For a closed
  path it is even: `LGT.Lattice.Path.exists_touches_of_mem_interlaced`.
* `LGT.Lattice.interlaced_eq_empty`: if the vertices in `A` come before all others in the order, a
  link inside `A` does not interlace with a link outside `A`.

These are the signs that a transformation of the gauge field has to absorb when fermions are
replaced by matter that commutes between vertices (Zohar and Cirac, arXiv:1805.05347, treat the same
question with auxiliary modes).
-/

namespace LGT

namespace Lattice

variable {V E : Type*} (Λ : Lattice V E)

/-- Two links have a common vertex. A link touches itself. -/
def Touches (e e' : E) : Prop :=
  Λ.src e = Λ.src e' ∨ Λ.src e = Λ.dst e' ∨ Λ.dst e = Λ.src e' ∨ Λ.dst e = Λ.dst e'

variable {Λ} in
theorem Touches.symm {e e' : E} (h : Λ.Touches e e') : Λ.Touches e' e := by
  unfold Touches at *
  tauto

theorem touches_comm {e e' : E} : Λ.Touches e e' ↔ Λ.Touches e' e :=
  ⟨Touches.symm, Touches.symm⟩

theorem touches_self (e : E) : Λ.Touches e e :=
  .inl rfl

instance [DecidableEq V] : DecidableRel Λ.Touches := fun _ _ ↦ by
  unfold Touches
  infer_instance

section Touching

variable [DecidableEq V] [Fintype E]

/-- The links that touch a set of links. -/
def touching (s : Finset E) : Finset E :=
  Finset.univ.filter fun e' ↦ ∃ e ∈ s, Λ.Touches e e'

variable {Λ}

theorem mem_touching {s : Finset E} {e' : E} :
    e' ∈ Λ.touching s ↔ ∃ e ∈ s, Λ.Touches e e' := by
  simp [touching]

theorem subset_touching (s : Finset E) : s ⊆ Λ.touching s := fun e he ↦
  mem_touching.2 ⟨e, he, Λ.touches_self e⟩

end Touching

section Crossing

variable [DecidableEq V] [Fintype E]

/-- **The links that cross a set of vertices**: those with exactly one end in it. -/
def crossing (I : Finset V) : Finset E :=
  Finset.univ.filter fun e ↦ ¬(Λ.src e ∈ I ↔ Λ.dst e ∈ I)

variable {Λ} in
@[simp]
theorem mem_crossing {I : Finset V} {e : E} : e ∈ Λ.crossing I ↔ ¬(Λ.src e ∈ I ↔ Λ.dst e ∈ I) := by
  simp [crossing]

end Crossing

section Order

variable [LinearOrder V] [Fintype V]

/-- **The interval of a link** in the order of the vertices: from the lower end, included, to the
upper end, not included. -/
def interval (e : E) : Finset V :=
  Finset.univ.filter fun l ↦ min (Λ.src e) (Λ.dst e) ≤ l ∧ l < max (Λ.src e) (Λ.dst e)

variable {Λ} in
theorem mem_interval {e : E} {l : V} :
    l ∈ Λ.interval e ↔ min (Λ.src e) (Λ.dst e) ≤ l ∧ l < max (Λ.src e) (Λ.dst e) := by
  simp [interval]

variable [Fintype E]

/-- **The links that interlace with `e`**: those without a common vertex with `e` that have exactly
one end in the interval of `e`. -/
def interlaced (e : E) : Finset E :=
  (Λ.crossing (Λ.interval e)).filter fun e' ↦ ¬Λ.Touches e e'

/-- **The links that dress the hopping term of `e`**: those with a common vertex with `e` that have
exactly one end in the interval of `e`. If the ends of `e` are different, `e` is one of them. -/
def dressing (e : E) : Finset E :=
  (Λ.crossing (Λ.interval e)).filter fun e' ↦ Λ.Touches e e'

variable {Λ}

theorem mem_interlaced {e e' : E} : e' ∈ Λ.interlaced e ↔
    ¬(Λ.src e' ∈ Λ.interval e ↔ Λ.dst e' ∈ Λ.interval e) ∧ ¬Λ.Touches e e' := by
  simp [interlaced]

theorem mem_dressing {e e' : E} : e' ∈ Λ.dressing e ↔
    ¬(Λ.src e' ∈ Λ.interval e ↔ Λ.dst e' ∈ Λ.interval e) ∧ Λ.Touches e e' := by
  simp [dressing]

theorem touches_of_mem_dressing {e e' : E} (h : e' ∈ Λ.dressing e) : Λ.Touches e e' :=
  (mem_dressing.1 h).2

theorem self_mem_dressing {e : E} (he : Λ.src e ≠ Λ.dst e) : e ∈ Λ.dressing e := by
  refine mem_dressing.2 ⟨?_, Λ.touches_self e⟩
  rcases lt_or_gt_of_ne he with h | h <;>
    simp [mem_interval, h.le, h]

theorem self_notMem_interlaced (e : E) : e ∉ Λ.interlaced e := fun h ↦
  (mem_interlaced.1 h).2 (Λ.touches_self e)

theorem disjoint_dressing_interlaced (e : E) : Disjoint (Λ.dressing e) (Λ.interlaced e) :=
  Finset.disjoint_left.2 fun _ h h' ↦ (mem_interlaced.1 h').2 (mem_dressing.1 h).2

theorem dressing_union_interlaced [DecidableEq E] (e : E) :
    Λ.dressing e ∪ Λ.interlaced e = Λ.crossing (Λ.interval e) := by
  ext e'
  simp only [Finset.mem_union, mem_dressing, mem_interlaced, mem_crossing]
  tauto

/-- **Interlacing is symmetric.** -/
theorem mem_interlaced_comm {e e' : E} : e' ∈ Λ.interlaced e ↔ e ∈ Λ.interlaced e' := by
  rw [mem_interlaced, mem_interlaced, Λ.touches_comm (e := e')]
  refine and_congr_left fun h ↦ ?_
  simp only [mem_interval]
  unfold Touches at h
  push Not at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne h3 with h3 | h3 <;> rcases lt_or_gt_of_ne h4 with h4 | h4 <;>
    simp only [min_le_iff, lt_max_iff, h1, h2, h3, h4, h1.le, h2.le, h3.le, h4.le, h1.not_ge,
      h2.not_ge, h3.not_ge, h4.not_ge, h1.not_gt, h2.not_gt, h3.not_gt, h4.not_gt, or_true,
      or_false, and_true, and_false] <;> tauto

variable (Λ) in
/-- The unordered pairs of links that interlace. -/
def interlacedPairs [DecidableEq E] : Finset (Sym2 E) :=
  (Finset.univ.filter fun p : E × E ↦ p.2 ∈ Λ.interlaced p.1).image fun p ↦ s(p.1, p.2)

theorem mem_interlacedPairs [DecidableEq E] {e e' : E} :
    s(e, e') ∈ Λ.interlacedPairs ↔ e' ∈ Λ.interlaced e := by
  simp only [interlacedPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  refine ⟨?_, fun h ↦ ⟨e, e', h, rfl⟩⟩
  rintro ⟨a, b, h, h'⟩
  rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h, mem_interlaced_comm.1 h]

/-- **Links on different sides do not interlace** if the vertices of one side come first in the
order. -/
theorem notMem_interlaced {A : Finset V} (hA : ∀ x ∈ A, ∀ y ∉ A, x < y) {e e' : E}
    (h1 : Λ.src e ∈ A) (h2 : Λ.dst e ∈ A) (h3 : Λ.src e' ∉ A) (h4 : Λ.dst e' ∉ A) :
    e' ∉ Λ.interlaced e := fun h ↦ by
  have h5 : ∀ y ∉ A, y ∉ Λ.interval e := fun y hy hy' ↦
    (mem_interval.1 hy').2.not_ge (max_le (hA _ h1 _ hy).le (hA _ h2 _ hy).le)
  exact (mem_interlaced.1 h).1 (iff_of_false (h5 _ h3) (h5 _ h4))

namespace Path

variable [DecidableEq E]

/-- **The links that interlace with an odd number of links of a path**, counted with
repetition. -/
def interlaced : ∀ {x y : V}, Λ.Path x y → Finset E
  | _, _, nil _ => ∅
  | _, _, forward e p => symmDiff (Λ.interlaced e) p.interlaced
  | _, _, backward e p => symmDiff (Λ.interlaced e) p.interlaced

/-- **A path crosses the interval of a link that it does not touch** an odd number of times if and
only if exactly one of its ends lies in this interval. -/
theorem mem_interlaced_iff {e' : E} : ∀ {x y : V} (p : Λ.Path x y),
    (∀ e ∈ p.links, ¬Λ.Touches e e') →
      (e' ∈ p.interlaced ↔ ¬(x ∈ Λ.interval e' ↔ y ∈ Λ.interval e'))
  | _, _, nil _, _ => by simp [interlaced]
  | _, _, forward e p, h => by
    have h1 := mem_interlaced_iff p fun e he ↦ h e (Finset.mem_insert_of_mem he)
    have h2 : e' ∈ Λ.interlaced e ↔ ¬(Λ.src e ∈ Λ.interval e' ↔ Λ.dst e ∈ Λ.interval e') := by
      rw [mem_interlaced_comm, Lattice.mem_interlaced, and_iff_left]
      exact fun h' ↦ h e (Finset.mem_insert_self _ _) h'.symm
    rw [interlaced, Finset.mem_symmDiff, h1, h2]
    tauto
  | _, _, backward e p, h => by
    have h1 := mem_interlaced_iff p fun e he ↦ h e (Finset.mem_insert_of_mem he)
    have h2 : e' ∈ Λ.interlaced e ↔ ¬(Λ.src e ∈ Λ.interval e' ↔ Λ.dst e ∈ Λ.interval e') := by
      rw [mem_interlaced_comm, Lattice.mem_interlaced, and_iff_left]
      exact fun h' ↦ h e (Finset.mem_insert_self _ _) h'.symm
    rw [interlaced, Finset.mem_symmDiff, h1, h2]
    tauto

/-- **A closed path interlaces an odd number of times only with links that touch it.** -/
theorem exists_touches_of_mem_interlaced {x : V} (p : Λ.Path x x) {e' : E}
    (h : e' ∈ p.interlaced) : ∃ e ∈ p.links, Λ.Touches e e' := by
  by_contra hne
  push Not at hne
  exact (mem_interlaced_iff p hne).1 h Iff.rfl

omit [Fintype E] [DecidableEq E] in
/-- **The interval of a path** in the order of the vertices: from the lower end, included, to the
upper end, not included. -/
def interval {x y : V} (_ : Λ.Path x y) : Finset V :=
  Finset.univ.filter fun l ↦ min x y ≤ l ∧ l < max x y

omit [Fintype E] [DecidableEq E] in
theorem mem_interval {x y : V} {p : Λ.Path x y} {l : V} :
    l ∈ p.interval ↔ min x y ≤ l ∧ l < max x y := by
  simp [interval]

/-- **The links that dress the hopping term of a path**: those that interlace with an odd number of
links of the path or have exactly one end in its interval, but not both. -/
def dressing {x y : V} (p : Λ.Path x y) : Finset E :=
  symmDiff p.interlaced (Λ.crossing p.interval)

omit [Fintype V] [Fintype E] in
/-- A path between different vertices has a link at its first vertex, and one at its last. -/
theorem exists_mem_links_of_ne : ∀ {x y : V} (p : Λ.Path x y), x ≠ y →
    (∃ e ∈ p.links, Λ.src e = x ∨ Λ.dst e = x) ∧ ∃ e ∈ p.links, Λ.src e = y ∨ Λ.dst e = y
  | _, _, nil _, h => (h rfl).elim
  | _, y, forward e p, _ => by
    refine ⟨⟨e, Finset.mem_insert_self _ _, .inl rfl⟩, ?_⟩
    by_cases h : Λ.dst e = y
    · exact ⟨e, Finset.mem_insert_self _ _, .inr h⟩
    · obtain ⟨-, e', h1, h2⟩ := exists_mem_links_of_ne p h
      exact ⟨e', Finset.mem_insert_of_mem h1, h2⟩
  | _, y, backward e p, _ => by
    refine ⟨⟨e, Finset.mem_insert_self _ _, .inr rfl⟩, ?_⟩
    by_cases h : Λ.src e = y
    · exact ⟨e, Finset.mem_insert_self _ _, .inl h⟩
    · obtain ⟨-, e', h1, h2⟩ := exists_mem_links_of_ne p h
      exact ⟨e', Finset.mem_insert_of_mem h1, h2⟩

/-- **The links that dress the hopping term of a path touch the path**, for every order of the
vertices. -/
theorem exists_touches_of_mem_dressing {x y : V} (hxy : x ≠ y) (p : Λ.Path x y) {e' : E}
    (h : e' ∈ p.dressing) : ∃ e ∈ p.links, Λ.Touches e e' := by
  by_contra hne
  push Not at hne
  obtain ⟨⟨e₁, he₁, h1⟩, e₂, he₂, h2⟩ := p.exists_mem_links_of_ne hxy
  have h3 := hne e₁ he₁
  have h4 := hne e₂ he₂
  have h5 := mem_interlaced_iff p hne
  unfold Touches at h3 h4
  push Not at h3 h4
  have hx1 : x ≠ Λ.src e' := by rcases h1 with h | h <;> rw [← h] <;> tauto
  have hx2 : x ≠ Λ.dst e' := by rcases h1 with h | h <;> rw [← h] <;> tauto
  have hy1 : y ≠ Λ.src e' := by rcases h2 with h | h <;> rw [← h] <;> tauto
  have hy2 : y ≠ Λ.dst e' := by rcases h2 with h | h <;> rw [← h] <;> tauto
  rw [dressing, Finset.mem_symmDiff, h5, mem_crossing] at h
  simp only [mem_interval, Lattice.mem_interval] at h
  rcases lt_or_gt_of_ne hx1 with h1 | h1 <;> rcases lt_or_gt_of_ne hx2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne hy1 with h3 | h3 <;> rcases lt_or_gt_of_ne hy2 with h4 | h4 <;>
    simp only [min_le_iff, lt_max_iff, h1, h2, h3, h4, h1.le, h2.le, h3.le, h4.le, h1.not_ge,
      h2.not_ge, h3.not_ge, h4.not_ge, h1.not_gt, h2.not_gt, h3.not_gt, h4.not_gt, or_true,
      or_false, and_true, and_false] at h <;> tauto

end Path

end Order

end Lattice

end LGT
