/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Divergence

/-!
# The vertices of a path

The vertices visited by a path of a lattice, with its two end points. A Wilson loop or a hopping
term along the path is localized on them when the vertices are taken as the sites of the theory.

## Main definitions

* `LGT.Lattice.linkEnds` — the two ends of a link.
* `LGT.Lattice.Path.vertices` — the vertices visited by a path.

## Main results

* `LGT.Lattice.Path.fst_mem_vertices`, `LGT.Lattice.Path.snd_mem_vertices` — the end points.
* `LGT.Lattice.Path.vertices_append`, `LGT.Lattice.Path.vertices_reverse`.
* `LGT.Lattice.Path.card_vertices_le` — a path of `ℓ` links visits at most `ℓ + 1` vertices, and
  `LGT.Lattice.Path.card_vertices_loop_le` — a closed one at most `max 1 ℓ`.
-/

open Finset

namespace LGT

namespace Lattice

variable {V E : Type*} [DecidableEq V] (Λ : Lattice V E)

/-- The two ends of a link. -/
def linkEnds (e : E) : Finset V := {Λ.src e, Λ.dst e}

theorem card_linkEnds_le (e : E) : #(Λ.linkEnds e) ≤ 2 := card_le_two

theorem mem_linkEnds {e : E} {x : V} : x ∈ Λ.linkEnds e ↔ x = Λ.src e ∨ x = Λ.dst e := by
  simp [linkEnds]

/-- **The divergence of a bounded flux** is at most `g f` at a vertex where at most `g` links end,
if the flux is at most `f` on every link. -/
theorem abs_divergence_le [Fintype E] (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {l : E → ℤ} {f : ℕ}
    (hf : ∀ e, |l e| ≤ f) {g : ℕ} {v : V} (hg : #{e | v ∈ Λ.linkEnds e} ≤ g) :
    |Λ.divergence l v| ≤ g * f := by
  have h1 : Λ.divergence l v = ∑ e with v ∈ Λ.linkEnds e,
      ((if Λ.src e = v then l e else 0) - if Λ.dst e = v then l e else 0) := by
    rw [Lattice.divergence, ← sum_sub_distrib]
    refine (sum_filter_of_ne fun e _ h ↦ ?_).symm
    rw [Λ.mem_linkEnds]
    by_contra hne
    push Not at hne
    exact h (by rw [ite_eq_right hne.1.symm, ite_eq_right hne.2.symm, sub_self])
  rw [h1]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (f : ℤ) fun e _ ↦ ?_).trans ?_)
  · have h2 := hf e
    by_cases hs : Λ.src e = v
    · rw [ite_eq_left hs, ite_eq_right fun hd ↦ hloop e (hs.trans hd.symm), sub_zero]
      exact h2
    · rw [ite_eq_right hs, zero_sub, abs_neg]
      split_ifs
      · exact h2
      · rw [abs_zero]
        exact (abs_nonneg _).trans h2
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (Nat.cast_nonneg f)

namespace Path

variable {Λ}

/-- The vertices visited by a path, with its end points. -/
def vertices : ∀ {x y : V}, Λ.Path x y → Finset V
  | _, _, nil v => {v}
  | _, _, forward e p => insert (Λ.src e) p.vertices
  | _, _, backward e p => insert (Λ.dst e) p.vertices

theorem fst_mem_vertices : ∀ {x y : V} (p : Λ.Path x y), x ∈ p.vertices
  | _, _, nil _ => mem_singleton_self _
  | _, _, forward _ _ => mem_insert_self _ _
  | _, _, backward _ _ => mem_insert_self _ _

theorem snd_mem_vertices : ∀ {x y : V} (p : Λ.Path x y), y ∈ p.vertices
  | _, _, nil _ => mem_singleton_self _
  | _, _, forward _ p => mem_insert_of_mem p.snd_mem_vertices
  | _, _, backward _ p => mem_insert_of_mem p.snd_mem_vertices

/-- A concatenation visits the vertices of both paths. -/
theorem vertices_append : ∀ {x y z : V} (p : Λ.Path x y) (q : Λ.Path y z),
    (p.append q).vertices = p.vertices ∪ q.vertices
  | _, _, _, nil _, q => (insert_eq_of_mem q.fst_mem_vertices).symm
  | _, _, _, forward e p, q => by
    rw [append, vertices, vertices, vertices_append p q, insert_union]
  | _, _, _, backward e p, q => by
    rw [append, vertices, vertices, vertices_append p q, insert_union]

/-- The reversed path visits the same vertices. -/
@[simp]
theorem vertices_reverse : ∀ {x y : V} (p : Λ.Path x y), p.reverse.vertices = p.vertices
  | _, _, nil _ => rfl
  | _, _, forward e p => by
    rw [reverse, vertices_append, vertices_reverse p, vertices, vertices, vertices]
    ext v
    have := p.fst_mem_vertices
    simp only [mem_union, mem_insert, mem_singleton]
    constructor
    · rintro (h | rfl | rfl)
      exacts [Or.inr h, Or.inr this, Or.inl rfl]
    · rintro (h | h)
      exacts [Or.inr (Or.inr h), Or.inl h]
  | _, _, backward e p => by
    rw [reverse, vertices_append, vertices_reverse p, vertices, vertices, vertices]
    ext v
    have := p.fst_mem_vertices
    simp only [mem_union, mem_insert, mem_singleton]
    constructor
    · rintro (h | rfl | rfl)
      exacts [Or.inr h, Or.inr this, Or.inl rfl]
    · rintro (h | h)
      exacts [Or.inr (Or.inr h), Or.inl h]

/-- A path of `ℓ` links visits at most `ℓ + 1` vertices. -/
theorem card_vertices_le : ∀ {x y : V} (p : Λ.Path x y), #p.vertices ≤ p.length + 1
  | _, _, nil _ => (card_singleton _).le
  | _, _, forward _ p => (card_insert_le _ _).trans (Nat.succ_le_succ p.card_vertices_le)
  | _, _, backward _ p => (card_insert_le _ _).trans (Nat.succ_le_succ p.card_vertices_le)

/-- A closed path of `ℓ ≥ 1` links visits at most `ℓ` vertices. -/
theorem card_vertices_loop_le {x : V} (p : Λ.Path x x) (hp : p.length ≠ 0) :
    #p.vertices ≤ p.length := by
  cases p with
  | nil => simp [length] at hp
  | forward e q =>
    rw [vertices, insert_eq_of_mem q.snd_mem_vertices]
    exact q.card_vertices_le
  | backward e q =>
    rw [vertices, insert_eq_of_mem q.snd_mem_vertices]
    exact q.card_vertices_le

/-- Transporting a path along equalities of its end points does not change its vertices. -/
@[simp]
theorem vertices_cast {x x' y y' : V} (hx : x = x') (hy : y = y') (p : Λ.Path x y) :
    (p.cast hx hy).vertices = p.vertices := by
  subst hx hy
  rfl

end Path

end Lattice

end LGT
