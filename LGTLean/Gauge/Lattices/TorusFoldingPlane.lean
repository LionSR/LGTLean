/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.TorusFolding
import QICLean.ManyBody.Sites.GraphBoundary
import QICLean.ManyBody.Sites.Lattice.RectangleColumns

/-!
# The folded torus as a region of the plane

The torus `ℤ_L × ℤ_L`, folded in both directions, is a part of the square `{0, …, L - 1}²`
(`LGT.TorusFolding.foldPos`). At most four vertices have the same position, and the positions of
neighbours are equal or neighbours.

**Every rectangle of the torus is the set of the vertices with positions in a rectangle at the
corner** for a suitable folding (`LGT.TorusFolding.exists_foldPos_mem_corner_iff`): the foldings are
centred at the centre of the rectangle, which is a vertex or the midpoint of a link in each of the
two directions. This holds for rectangles of all sizes up to that of the torus. The boundary of the
rectangle at the corner has at most `a + b` edges
(`LGT.TorusFolding.card_edgeBoundary_corner_le`).
-/

open ManyBody

noncomputable section

namespace LGT

namespace TorusFolding

variable {L : ℕ} [NeZero L]

/-- **The position of a vertex of the folded torus.** The folding in the direction `i` is `f_{r_i}`
after the translation by `c_i`. -/
def foldPos (r : ℕ × ℕ) (c v : ZMod L × ZMod L) : ↥(rectangularDomain L L) :=
  ⟨((fold L r.1 (v.1 + c.1) : ℤ), (fold L r.2 (v.2 + c.2) : ℤ)), mem_rectangularDomain.2
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 (fold_lt _ _), Int.natCast_nonneg _,
      Int.ofNat_lt.2 (fold_lt _ _)⟩⟩

theorem foldPos_eq_iff {r : ℕ × ℕ} {c v : ZMod L × ZMod L} {p : ↥(rectangularDomain L L)} :
    foldPos r c v = p ↔ (fold L r.1 (v.1 + c.1) : ℤ) = p.val.1 ∧
      (fold L r.2 (v.2 + c.2) : ℤ) = p.val.2 := by
  rw [Subtype.ext_iff, Prod.ext_iff]
  rfl

/-- **At most four vertices have the same position.** -/
theorem card_foldPos_le {r : ℕ × ℕ} (hr : r.1 ≤ 1 ∧ r.2 ≤ 1) (c : ZMod L × ZMod L)
    (p : ↥(rectangularDomain L L)) :
    (Finset.univ.filter fun v ↦ foldPos r c v = p).card ≤ 4 := by
  classical
  refine (Finset.card_le_card_of_injOn (t := (Finset.univ.filter fun x : ZMod L ↦
    fold L r.1 x = p.val.1.toNat) ×ˢ (Finset.univ.filter fun x : ZMod L ↦
      fold L r.2 x = p.val.2.toNat)) (fun v ↦ (v.1 + c.1, v.2 + c.2)) (fun v hv ↦ ?_)
      fun v _ v' _ h ↦ ?_).trans ?_
  · obtain ⟨h1, h2⟩ := foldPos_eq_iff.1 (Finset.mem_filter.1 hv).2
    exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; omega⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩
  · simp only [Prod.mk.injEq, add_left_inj] at h
    exact Prod.ext h.1 h.2
  · rw [Finset.card_product]
    exact Nat.mul_le_mul (card_fold_eq_le hr.1 _) (card_fold_eq_le hr.2 _)

/-- **The positions of the two ends of a horizontal link** are equal or neighbours. -/
theorem edist_foldPos_fst_le {r : ℕ × ℕ} (hr : r.1 ≤ 1) (c v : ZMod L × ZMod L) :
    (planeDomainGraph (rectangularDomain L L)).edist (foldPos r c v)
      (foldPos r c (v.1 + 1, v.2)) ≤ 1 := by
  have h1 := fold_add_one_le hr (v.1 + c.1)
  have h2 := fold_le_add_one hr (v.1 + c.1)
  have h3 : v.1 + 1 + c.1 = v.1 + c.1 + 1 := by ring
  by_cases h : fold L r.1 (v.1 + c.1) = fold L r.1 (v.1 + c.1 + 1)
  · have h4 : foldPos r c v = foldPos r c (v.1 + 1, v.2) := by
      rw [foldPos_eq_iff]
      simp only [foldPos, h3, h, and_self]
    rw [h4, SimpleGraph.edist_self]
    exact zero_le_one
  · refine (SimpleGraph.edist_eq_one_iff_adj.2 ?_).le
    refine Or.inl ⟨rfl, ?_⟩
    simp only [foldPos, h3]
    omega

/-- **The positions of the two ends of a vertical link** are equal or neighbours. -/
theorem edist_foldPos_snd_le {r : ℕ × ℕ} (hr : r.2 ≤ 1) (c v : ZMod L × ZMod L) :
    (planeDomainGraph (rectangularDomain L L)).edist (foldPos r c v)
      (foldPos r c (v.1, v.2 + 1)) ≤ 1 := by
  have h1 := fold_add_one_le hr (v.2 + c.2)
  have h2 := fold_le_add_one hr (v.2 + c.2)
  have h3 : v.2 + 1 + c.2 = v.2 + c.2 + 1 := by ring
  by_cases h : fold L r.2 (v.2 + c.2) = fold L r.2 (v.2 + c.2 + 1)
  · have h4 : foldPos r c v = foldPos r c (v.1, v.2 + 1) := by
      rw [foldPos_eq_iff]
      simp only [foldPos, h3, h, and_self]
    rw [h4, SimpleGraph.edist_self]
    exact zero_le_one
  · refine (SimpleGraph.edist_eq_one_iff_adj.2 ?_).le
    refine Or.inr ⟨rfl, ?_⟩
    simp only [foldPos, h3]
    omega

omit [NeZero L] in
/-- The rectangle `{0, …, k} × {0, …, k'}` at the corner of the square. -/
def corner (L k k' : ℕ) : Finset ↥(rectangularDomain L L) :=
  Finset.univ.filter fun p ↦ p.val.1 ≤ k ∧ p.val.2 ≤ k'

omit [NeZero L] in
/-- **The boundary of the rectangle at the corner** has at most `(k + 1) + (k' + 1)` edges. -/
theorem card_edgeBoundary_corner_le (k k' : ℕ) :
    (edgeBoundary (planeDomainGraph (rectangularDomain L L)) (corner L k k')).card ≤
      (k + 1) + (k' + 1) := by
  classical
  let step (u : ℤ × ℤ) (x : ↥(rectangularDomain L L)) : ↥(rectangularDomain L L) :=
    if h : x.val + u ∈ rectangularDomain L L then ⟨x.val + u, h⟩ else x
  have hstep : ∀ (u : ℤ × ℤ) (x y : ↥(rectangularDomain L L)), y.val = x.val + u →
      step u x = y := fun u x y h ↦ by
    have h1 : x.val + u ∈ rectangularDomain L L := h ▸ y.property
    simp only [step, dite_eq_left h1]
    exact Subtype.ext h.symm
  have hmem : ∀ x ∈ corner L k k', 0 ≤ x.val.1 ∧ x.val.1 ≤ k ∧ 0 ≤ x.val.2 ∧ x.val.2 ≤ k' :=
    fun x hx ↦ by
      have h1 := (Finset.mem_filter.1 hx).2
      have h2 := mem_rectangularDomain.1 x.property
      omega
  have hsub : edgeBoundary (planeDomainGraph (rectangularDomain L L)) (corner L k k') ⊆
      (((corner L k k').filter fun x ↦ x.val.2 = (k' : ℤ)).image fun x ↦ s(x, step (0, 1) x)) ∪
        (((corner L k k').filter fun x ↦ x.val.1 = (k : ℤ)).image fun x ↦ s(x, step (1, 0) x)) := by
    intro e he
    obtain ⟨hadj, x, hx, y, hy, rfl⟩ := mem_edgeBoundary.1 he
    have h1 := hmem x hx
    have h2 := mem_rectangularDomain.1 y.property
    have h3 : ¬(y.val.1 ≤ k ∧ y.val.2 ≤ k') := fun h3 ↦
      hy (Finset.mem_filter.2 ⟨Finset.mem_univ y, h3⟩)
    rw [SimpleGraph.mem_edgeSet] at hadj
    rcases hadj with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, by omega⟩,
        ?_⟩)
      rw [hstep (1, 0) x y (Prod.ext (by simp only [Prod.fst_add]; omega)
        (by simp only [Prod.snd_add]; omega))]
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, by omega⟩,
        ?_⟩)
      rw [hstep (0, 1) x y (Prod.ext (by simp only [Prod.fst_add]; omega)
        (by simp only [Prod.snd_add]; omega))]
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (add_le_add (Finset.card_image_le.trans ?_) (Finset.card_image_le.trans ?_)))
  · rw [← Finset.card_range (k + 1)]
    refine Finset.card_le_card_of_injOn (fun x ↦ x.val.1.toNat) (fun x hx ↦ ?_) fun x hx y hy h ↦ ?_
    · have h1 := hmem x (Finset.mem_filter.1 hx).1
      exact Finset.mem_coe.2 (Finset.mem_range.2 (by dsimp only; omega))
    · have h1 := hmem x (Finset.mem_filter.1 hx).1
      have h2 := hmem y (Finset.mem_filter.1 hy).1
      have h3 := (Finset.mem_filter.1 hx).2
      have h4 := (Finset.mem_filter.1 hy).2
      dsimp only at h
      exact Subtype.ext (Prod.ext (by omega) (by omega))
  · rw [← Finset.card_range (k' + 1)]
    refine Finset.card_le_card_of_injOn (fun x ↦ x.val.2.toNat) (fun x hx ↦ ?_) fun x hx y hy h ↦ ?_
    · have h1 := hmem x (Finset.mem_filter.1 hx).1
      exact Finset.mem_coe.2 (Finset.mem_range.2 (by dsimp only; omega))
    · have h1 := hmem x (Finset.mem_filter.1 hx).1
      have h2 := hmem y (Finset.mem_filter.1 hy).1
      have h3 := (Finset.mem_filter.1 hx).2
      have h4 := (Finset.mem_filter.1 hy).2
      dsimp only at h
      exact Subtype.ext (Prod.ext (by omega) (by omega))

/-- **The `a × b` rectangle of the torus** with the corner `s`: the vertices `s + (i, j)` with
`0 ≤ i < a` and `0 ≤ j < b`. -/
def torusRectangle (s : ZMod L × ZMod L) (a b : ℕ) : Finset (ZMod L × ZMod L) := by
  classical
  exact Finset.univ.filter fun v ↦ (∃ i < a, v.1 = s.1 + (i : ZMod L)) ∧
    ∃ j < b, v.2 = s.2 + (j : ZMod L)

/-- **Every rectangle of the torus is a rectangle at the corner of a folding of the torus**, with a
boundary of at most `a + b` edges. -/
theorem exists_foldPos_mem_corner_iff {a b : ℕ} (ha : 1 ≤ a) (haL : a ≤ L) (hb : 1 ≤ b)
    (hbL : b ≤ L) (s : ZMod L × ZMod L) :
    ∃ r : ℕ × ℕ, (r.1 ≤ 1 ∧ r.2 ≤ 1) ∧ ∃ c : ZMod L × ZMod L, ∃ k k', (k + 1) + (k' + 1) ≤ a + b ∧
      ∀ v, foldPos r c v ∈ corner L k k' ↔ v ∈ torusRectangle s a b := by
  obtain ⟨r, hr, k, hk, c, hc⟩ := exists_fold_le_iff ha haL s.1
  obtain ⟨r', hr', k', hk', c', hc'⟩ := exists_fold_le_iff hb hbL s.2
  refine ⟨(r, r'), ⟨hr, hr'⟩, (c, c'), k, k', by omega, fun v ↦ ?_⟩
  rw [corner, torusRectangle, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, foldPos, Nat.cast_le, hc, hc']

end TorusFolding

end LGT

end
