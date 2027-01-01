/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.Abel

/-!
# Linking with coefficients in any abelian group

A graph with the edges `i ∈ ι` from `a i` to `b i`, a set `ω` of edges, and an abelian group `A`.

* `LGT.Linking.exists_potential_iff`: **a function `f` on the edges is `g(b i) - g(a i)` on `ω`, for
  a function `g` on the vertices, if and only if its sum along every closed path in `ω`
  vanishes**, where an edge that is passed backwards counts with a minus sign.
* `LGT.Linking.boundary_mem_iff`: let `∂` be a homomorphism from the chains on the edges, whose
  kernel is the functions `g(b i) - g(a i)`. **Then `∂ S` is the boundary of a chain that vanishes
  on `ω` if and only if the sum of `S` along every closed path in `ω` vanishes.**

In the application the vertices are cubes, one of them the exterior, the edges are plaquettes, `ω`
the closed ones and `∂` the boundary: a cycle of links is the boundary of a chain of open
plaquettes if and only if a surface that it bounds has the total intersection zero with every closed
path of closed plaquettes. There is no torsion, since the closed plaquettes enter as a graph; `A`
need not be a field, compare `LGTLean/Net/ClusterLinking.lean`.

The statements mention no gauge theory; the file moves to QICLean.
-/

namespace LGT

namespace Linking

variable {ι X A : Type*} [AddCommGroup A]

/-- **`s` is the sum of `f` along a path** in `ω` from `x` to `y`. -/
inductive PathSum (a b : ι → X) (ω : Set ι) (f : ι → A) (x : X) : X → A → Prop
  | refl : PathSum a b ω f x x 0
  | forward {i : ι} {s : A} : i ∈ ω → PathSum a b ω f x (a i) s →
      PathSum a b ω f x (b i) (s + f i)
  | backward {i : ι} {s : A} : i ∈ ω → PathSum a b ω f x (b i) s →
      PathSum a b ω f x (a i) (s - f i)

variable {a b : ι → X} {ω : Set ι} {f : ι → A} {x y z : X} {s t : A}

namespace PathSum

theorem trans (h : PathSum a b ω f x y s) (h' : PathSum a b ω f y z t) :
    PathSum a b ω f x z (s + t) := by
  induction h' with
  | refl => rwa [add_zero]
  | forward hi _ ih => rw [← add_assoc]; exact ih.forward hi
  | backward hi _ ih => rw [← add_sub_assoc]; exact ih.backward hi

theorem symm (h : PathSum a b ω f x y s) : PathSum a b ω f y x (-s) := by
  induction h with
  | refl => rw [neg_zero]; exact .refl
  | @forward i s hi _ ih =>
    have h1 := (PathSum.refl (a := a) (b := b) (ω := ω) (f := f) (x := b i)).backward hi
    have h2 := h1.trans ih
    rwa [zero_sub, ← neg_add, add_comm] at h2
  | @backward i s hi _ ih =>
    have h1 := (PathSum.refl (a := a) (b := b) (ω := ω) (f := f) (x := a i)).forward hi
    have h2 := h1.trans ih
    rwa [zero_add, ← sub_eq_add_neg, ← neg_sub] at h2

/-- The sum along a path of the differences of a function. -/
theorem eq_sub {g : X → A} (hg : ∀ i ∈ ω, f i = g (b i) - g (a i)) (h : PathSum a b ω f x y s) :
    s = g y - g x := by
  induction h with
  | refl => rw [sub_self]
  | forward hi _ ih => rw [ih, hg _ hi]; abel
  | backward hi _ ih => rw [ih, hg _ hi]; abel

end PathSum

/-- **A function on the edges is the difference of a function on the vertices** on `ω`, if and only
if its sums along the closed paths in `ω` vanish. -/
theorem exists_potential_iff : (∃ g : X → A, ∀ i ∈ ω, f i = g (b i) - g (a i)) ↔
    ∀ x s, PathSum a b ω f x x s → s = 0 := by
  constructor
  · rintro ⟨g, hg⟩ x s h
    rw [h.eq_sub hg, sub_self]
  · intro h
    -- one vertex in every cluster
    let R : Setoid X := ⟨fun x y ↦ ∃ s, PathSum a b ω f x y s, fun x ↦ ⟨0, .refl⟩,
      fun ⟨s, h⟩ ↦ ⟨-s, h.symm⟩, fun ⟨s, h⟩ ⟨t, h'⟩ ↦ ⟨s + t, h.trans h'⟩⟩
    have hout : ∀ x, ∃ s, PathSum a b ω f (Quotient.mk R x).out x s := fun x ↦
      Quotient.mk_out (s := R) x
    choose g hg using hout
    refine ⟨g, fun i hi ↦ ?_⟩
    have h1 : Quotient.mk R (a i) = Quotient.mk R (b i) :=
      Quotient.sound (s := R) ⟨_, PathSum.refl.forward hi⟩
    have h2 := (hg (a i)).forward hi
    rw [h1] at h2
    have h3 := h _ _ (h2.trans (hg (b i)).symm)
    have h4 : g (b i) = g (a i) + f i := (sub_eq_zero.1 (by rwa [sub_eq_add_neg])).symm
    rw [h4, add_sub_cancel_left]

/-- **Linking**: `∂ S` is the boundary of a chain that vanishes on `ω` if and only if the sums of
`S` along the closed paths in `ω` vanish. -/
theorem boundary_mem_iff {C : Type*} [AddCommGroup C] {d : (ι → A) →+ C}
    (hker : ∀ S, d S = 0 ↔ ∃ g : X → A, ∀ i, S i = g (b i) - g (a i)) (S : ι → A) :
    (∃ S' : ι → A, (∀ i ∈ ω, S' i = 0) ∧ d S' = d S) ↔
      ∀ x s, PathSum a b ω S x x s → s = 0 := by
  rw [← exists_potential_iff]
  constructor
  · rintro ⟨S', h0, h1⟩
    obtain ⟨g, hg⟩ := (hker (S - S')).1 (by rw [map_sub, h1, sub_self])
    refine ⟨g, fun i hi ↦ ?_⟩
    rw [← hg i, Pi.sub_apply, h0 i hi, sub_zero]
  · rintro ⟨g, hg⟩
    refine ⟨S - fun i ↦ g (b i) - g (a i), fun i hi ↦ by rw [Pi.sub_apply, ← hg i hi, sub_self],
      ?_⟩
    rw [map_sub, (hker _).2 ⟨g, fun _ ↦ rfl⟩, sub_zero]

/-- The linking does not depend on the surface. -/
theorem pathSum_eq_zero_congr {C : Type*} [AddCommGroup C] {d : (ι → A) →+ C}
    (hker : ∀ S, d S = 0 ↔ ∃ g : X → A, ∀ i, S i = g (b i) - g (a i)) {S S' : ι → A}
    (h : d S = d S') : (∀ x s, PathSum a b ω S x x s → s = 0) ↔
      ∀ x s, PathSum a b ω S' x x s → s = 0 := by
  rw [← boundary_mem_iff hker, ← boundary_mem_iff hker, h]

end Linking

end LGT
