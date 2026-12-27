/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.LinearCombination

/-!
# Contours are connected

A graph on `V` is given by a relation `adj`, and some of its closed walks of four steps are called
squares. It is *without cycles up to squares* (`LGT.Contour.HasGradients`) if every symmetric
function of pairs with values in `ℤ₂` whose sum vanishes around all squares is a gradient on the
edges.

* `LGT.Contour.hasGradients_path`: the path `0, 1, 2, …` has this property, without any squares.
* `LGT.Contour.HasGradients.prod`: with two connected graphs their product has it, if the products
  of two edges are squares. By induction this covers `ℕ^d` with its elementary squares.
* `LGT.Contour.boundary_connected`: **in such a graph let `C` and `D` be disjoint connected sets,
  such that every edge that leaves `D` ends in `C`. Then the edges between them are connected by the
  relation "both in one square".**

*Proof of the last statement.* A union `S` of classes of the relation gives a function of the edges
without flux, since a square has an even number of edges that leave `D`, and all or none of them are
in `S`. So it is a gradient. Its potential is constant on `C` and on `D`, and `S` is empty or
everything.

A contour of `k` faces around a given place then has at most `const ^ k` shapes. The file mentions
no gauge theory; it belongs in Mathlib.
-/

open Relation

namespace LGT.Contour

variable {V W : Type*}

/-- Every function on the edges without flux through the squares is a gradient. -/
def HasGradients (adj : V → V → Prop) (sq : V → V → V → V → Prop) : Prop :=
  ∀ f : V → V → ZMod 2, (∀ x y, f x y = f y x) →
    (∀ a b c d, sq a b c d → f a b + f b c + f c d + f d a = 0) →
      ∃ g : V → ZMod 2, ∀ x y, adj x y → f x y = g x + g y

/-- A set is connected by the edges inside it. -/
def IsConn (adj : V → V → Prop) (C : Set V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ReflTransGen (fun x y ↦ adj x y ∧ x ∈ C ∧ y ∈ C) x y

theorem eq_of_isConn {adj : V → V → Prop} {C : Set V} (hC : IsConn adj C) {T : Type*} {g : V → T}
    (h : ∀ x ∈ C, ∀ y ∈ C, adj x y → g x = g y) {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    g x = g y := by
  induction hC x hx y hy with
  | refl => rfl
  | tail _ h2 ih => exact (ih h2.2.1).trans (h _ h2.2.1 _ h2.2.2 h2.1)

theorem zmod_two_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

theorem zmod_two_eq_of_add {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b; decide

/-! ### Lattices -/

/-- **A path has no cycles.** -/
theorem hasGradients_path :
    HasGradients (fun x y : ℕ ↦ y = x + 1 ∨ x = y + 1) fun _ _ _ _ ↦ False := by
  intro f hf _
  have h1 : ∀ n, f n (n + 1) = ∑ i ∈ Finset.range n, f i (i + 1) +
      ∑ i ∈ Finset.range (n + 1), f i (i + 1) := fun n ↦ by
    rw [Finset.sum_range_succ, ← add_assoc, zmod_two_add_self, zero_add]
  refine ⟨fun n ↦ ∑ i ∈ Finset.range n, f i (i + 1), ?_⟩
  rintro x y (rfl | rfl)
  · exact h1 x
  · rw [hf, h1 y, add_comm]

/-- The edges of a product. -/
def prodAdj (adj : V → V → Prop) (adj' : W → W → Prop) (p q : V × W) : Prop :=
  (adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ adj' p.2 q.2)

/-- The squares of a product: those of the factors, and the products of two edges. -/
def prodSq (adj : V → V → Prop) (sq : V → V → V → V → Prop) (adj' : W → W → Prop)
    (sq' : W → W → W → W → Prop) (a b c d : V × W) : Prop :=
  (sq a.1 b.1 c.1 d.1 ∧ a.2 = b.2 ∧ b.2 = c.2 ∧ c.2 = d.2) ∨
    (sq' a.2 b.2 c.2 d.2 ∧ a.1 = b.1 ∧ b.1 = c.1 ∧ c.1 = d.1) ∨
      (adj a.1 b.1 ∧ a.2 = b.2 ∧ b.1 = c.1 ∧ adj' b.2 c.2 ∧ c.2 = d.2 ∧ d.1 = a.1)

/-- **Products of lattices.** -/
theorem HasGradients.prod [Nonempty V] {adj : V → V → Prop} {sq : V → V → V → V → Prop}
    {adj' : W → W → Prop} {sq' : W → W → W → W → Prop} (h : HasGradients adj sq)
    (h' : HasGradients adj' sq') (hconn : IsConn adj Set.univ) :
    HasGradients (prodAdj adj adj') (prodSq adj sq adj' sq') := by
  intro f hf hsq
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have h1 : ∀ y, ∃ g : V → ZMod 2, ∀ x x', adj x x' → f (x, y) (x', y) = g x + g x' := fun y ↦
    h (fun x x' ↦ f (x, y) (x', y)) (fun _ _ ↦ hf _ _)
      fun a b c d hs ↦ hsq _ _ _ _ (.inl ⟨hs, rfl, rfl, rfl⟩)
  choose g hg using h1
  obtain ⟨k, hk⟩ := h' (fun y y' ↦ f (x₀, y) (x₀, y')) (fun _ _ ↦ hf _ _)
    fun a b c d hs ↦ hsq _ _ _ _ (.inr (.inl ⟨hs, rfl, rfl, rfl⟩))
  refine ⟨fun p ↦ g p.2 p.1 + g p.2 x₀ + k p.2, ?_⟩
  rintro ⟨x, y⟩ ⟨x', y'⟩ (⟨h2, h3⟩ | ⟨h2, h3⟩)
  · obtain rfl : y = y' := h3
    rw [hg y x x' h2]
    linear_combination -zmod_two_add_self (g y x₀) - zmod_two_add_self (k y)
  · obtain rfl : x = x' := h2
    -- the difference does not depend on `x`
    have h4 := eq_of_isConn hconn (g := fun x ↦ f (x, y) (x, y') + g y x + g y' x)
      (fun a _ b _ hab ↦ by
        have h5 := hsq (a, y) (b, y) (b, y') (a, y') (.inr (.inr ⟨hab, rfl, rfl, h3, rfl, rfl⟩))
        rw [hg y a b hab, hf (b, y') (a, y'), hg y' a b hab, hf (a, y') (a, y)] at h5
        refine zmod_two_eq_of_add ?_
        linear_combination h5) (Set.mem_univ x) (Set.mem_univ x₀)
    simp only [hk y y' h3] at h4
    linear_combination h4 - zmod_two_add_self (g y x) - zmod_two_add_self (g y' x)

/-! ### Contours -/

/-- **The edges between two connected sets are connected by squares.** `Π` is given by its pairs
`(x, y)`, `x ∈ D` and `y ∈ C`; two pairs are related if some square contains both edges. -/
theorem boundary_connected {adj : V → V → Prop} {sq : V → V → V → V → Prop}
    (hadj : ∀ x y, adj x y → adj y x)
    (hsq : ∀ a b c d, sq a b c d → adj a b ∧ adj b c ∧ adj c d ∧ adj d a)
    (hg : HasGradients adj sq) {C D : Set V} (hC : IsConn adj C) (hD : IsConn adj D)
    (hCD : Disjoint C D) (hout : ∀ x ∈ D, ∀ y, adj x y → y ∉ D → y ∈ C)
    {R : V × V → V × V → Prop}
    (hR : ∀ a b c d, sq a b c d → ∀ e e' : V × V,
      (e ∈ [(a, b), (b, a), (b, c), (c, b), (c, d), (d, c), (d, a), (a, d)]) →
      (e' ∈ [(a, b), (b, a), (b, c), (c, b), (c, d), (d, c), (d, a), (a, d)]) →
      e.1 ∈ D → e.2 ∈ C → e'.1 ∈ D → e'.2 ∈ C → R e e')
    {e e' : V × V} (he : adj e.1 e.2 ∧ e.1 ∈ D ∧ e.2 ∈ C)
    (he' : adj e'.1 e'.2 ∧ e'.1 ∈ D ∧ e'.2 ∈ C) : ReflTransGen R e e' := by
  classical
  have hdis : ∀ x, x ∈ C → x ∈ D → False := fun x h1 h2 ↦ Set.disjoint_left.1 hCD h1 h2
  -- the class of `e`
  set S : V → V → Prop := fun x y ↦ x ∈ D ∧ y ∈ C ∧ ReflTransGen R e (x, y) with hS
  have hSC : ∀ {x y}, x ∈ C → ¬S x y := fun hx h ↦ hdis _ hx h.1
  have hSD : ∀ {x y}, y ∈ D → ¬S x y := fun hy h ↦ hdis _ h.2.1 hy
  set f : V → V → ZMod 2 := fun x y ↦ if S x y ∨ S y x then 1 else 0 with hf
  obtain ⟨g, hg'⟩ := hg f (fun x y ↦ by simp only [hf, or_comm]) (fun a b c d hs ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hsq a b c d hs
    -- the four edges: all that leave `D` are in the class, or none
    by_cases hex : ∃ e₁ ∈ [(a, b), (b, a), (b, c), (c, b), (c, d), (d, c), (d, a), (a, d)],
        S e₁.1 e₁.2
    · obtain ⟨e₁, hm, hS₁⟩ := hex
      have key : ∀ x y, (x, y) ∈ [(a, b), (b, a), (b, c), (c, b), (c, d), (d, c), (d, a), (a, d)] →
          (y, x) ∈ [(a, b), (b, a), (b, c), (c, b), (c, d), (d, c), (d, a), (a, d)] → adj x y →
          f x y = (if x ∈ D then 1 else 0) + if y ∈ D then 1 else 0 := fun x y hxy hyx ha ↦ by
        have h5 : ∀ {x y}, (x, y) ∈ [(a, b), (b, a), (b, c), (c, b), (c, d), (d, c), (d, a),
            (a, d)] → adj x y → x ∈ D → y ∉ D → S x y := fun {x y} hxy ha hx hy ↦
          ⟨hx, hout x hx y ha hy, hS₁.2.2.tail (hR a b c d hs e₁ (x, y) hm hxy hS₁.1 hS₁.2.1 hx
            (hout x hx y ha hy))⟩
        by_cases hx : x ∈ D <;> by_cases hy : y ∈ D
        · simp only [hf, hSD hy, hSD hx, hx, hy, or_self, ite_true, ite_false]
          decide
        · simp [hf, h5 hxy ha hx hy, hx, hy]
        · simp [hf, h5 hyx (hadj _ _ ha) hy hx, hx, hy]
        · have h6 : ¬S x y := fun h ↦ hx h.1
          have h7 : ¬S y x := fun h ↦ hy h.1
          simp [hf, h6, h7, hx, hy]
      rw [key a b (by simp) (by simp) h1, key b c (by simp) (by simp) h2,
        key c d (by simp) (by simp) h3, key d a (by simp) (by simp) h4]
      generalize (if a ∈ D then (1 : ZMod 2) else 0) = A
      generalize (if b ∈ D then (1 : ZMod 2) else 0) = B
      generalize (if c ∈ D then (1 : ZMod 2) else 0) = C'
      generalize (if d ∈ D then (1 : ZMod 2) else 0) = D'
      revert A B C' D'
      decide
    · push Not at hex
      have h5 : ∀ x y, (x, y) ∈ [(a, b), (b, a), (b, c), (c, b), (c, d), (d, c), (d, a), (a, d)] →
          (y, x) ∈ [(a, b), (b, a), (b, c), (c, b), (c, d), (d, c), (d, a), (a, d)] →
            f x y = 0 := fun x y h h' ↦ by
        have h6 : ¬S x y := hex _ h
        have h7 : ¬S y x := hex _ h'
        simp [hf, h6, h7]
      rw [h5 a b (by simp) (by simp), h5 b c (by simp) (by simp), h5 c d (by simp) (by simp),
        h5 d a (by simp) (by simp)]
      simp)
  have hgC : ∀ x ∈ C, ∀ y ∈ C, adj x y → g x = g y := fun x hx y hy ha ↦ by
    refine zmod_two_eq_of_add ((hg' x y ha).symm.trans ?_)
    simp [hf, hSC hx, hSC hy]
  have hgD : ∀ x ∈ D, ∀ y ∈ D, adj x y → g x = g y := fun x hx y hy ha ↦ by
    refine zmod_two_eq_of_add ((hg' x y ha).symm.trans ?_)
    simp [hf, hSD hx, hSD hy]
  have h1 : f e.1 e.2 = 1 := by
    have : S e.1 e.2 := ⟨he.2.1, he.2.2, .refl⟩
    simp [hf, this]
  have h2 : f e'.1 e'.2 = 1 := by
    rw [hg' _ _ he'.1, ← eq_of_isConn hD hgD he.2.1 he'.2.1, ← eq_of_isConn hC hgC he.2.2 he'.2.2,
      ← hg' _ _ he.1, h1]
  by_contra h3
  have h4 : ¬S e'.1 e'.2 := fun h ↦ h3 h.2.2
  have h5 : ¬S e'.2 e'.1 := hSC he'.2.2
  simp [hf, h4, h5] at h2

end LGT.Contour
