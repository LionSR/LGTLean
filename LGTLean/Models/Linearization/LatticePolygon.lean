/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Linearization.TriangulatedDisc
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Two polygons triangulated by regular triangles

The points `(m, n)` stand for `m + n ζ` with `ζ` a primitive cubic root of `1`, so that the edges
oriented along the cubic roots of `1`, as in M. Skopenkov, arXiv:2012.02591, Definition
`def-lattice-gauge`, are the steps `(1, 0)`, `(0, 1)`, `(-1, -1)`.

* `polygon13`: the 13 triangles that meet a triangle with vertices `(0, 0)`, `(1, 0)`, `(1, 1)`. It
  has three nonboundary vertices, joined pairwise, 15 nonboundary edges and 9 boundary edges.
* `polygon24`: the 24 triangles of the regular hexagon with side two. It has seven nonboundary
  vertices, 30 nonboundary edges and 12 boundary edges.

Both are discs in the sense of `OrientedTriangulation.IsDisc`, and `polygon13_lattice` and
`polygon24_lattice` check the positions of the vertices and the directions of the edges.
-/

open Finset

namespace LGT.Euclidean.OrientedTriangulation

/-- A criterion for numbered triangulations: every face, vertex and boundary vertex except the first
is joined to one with a smaller number. -/
theorem isDisc_of_numbering {m n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {T : OrientedTriangulation (Fin (m + 1)) E (Fin (n + 1))}
    (h1 : ∀ e, T.BdryEdge e ∨ T.InnerEdge e)
    (h2 : ∀ f, f ≠ 0 → ∃ g < f, ∃ i i', T.side g i = T.side f i')
    (h3 : ∀ v, v ≠ 0 → ∃ w < v, ∃ e, (T.src e = w ∧ T.tgt e = v) ∨ (T.src e = v ∧ T.tgt e = w))
    (h4 : ∃ e, T.BdryEdge e ∧ T.src e = 0)
    (h5 : ∀ v, v ≠ 0 → T.BdryVertex v → ∃ w < v, ∃ e, T.BdryEdge e ∧
      ((T.src e = w ∧ T.tgt e = v) ∨ (T.src e = v ∧ T.tgt e = w)))
    (h6 : m + 1 + (n + 1) = Fintype.card E + 1) : T.IsDisc where
  bdry_or_inner := h1
  face_connected p := by
    rintro ⟨f₀, hf₀⟩ hp
    have key (f) : p f ↔ p 0 := by
      induction f using WellFoundedLT.induction with
      | _ f ih =>
        by_cases hf : f = 0
        · rw [hf]
        · obtain ⟨g, hg, i, i', h⟩ := h2 f hf
          rw [← ih g hg]
          exact ⟨hp f i' g i h.symm, hp g i f i' h⟩
    exact fun f => (key f).mpr ((key f₀).mp hf₀)
  vertex_connected p := by
    rintro ⟨v₀, hv₀⟩ hp
    have key (v) : p v ↔ p 0 := by
      induction v using WellFoundedLT.induction with
      | _ v ih =>
        by_cases hv : v = 0
        · rw [hv]
        · obtain ⟨w, hw, e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h3 v hv
          · rw [← ih _ hw, hp e]
          · rw [← ih _ hw, hp e]
    exact fun v => (key v).mpr ((key v₀).mp hv₀)
  exists_bdry := h4.imp fun _ h => h.1
  bdry_connected p := by
    rintro ⟨v₀, hb₀, hv₀⟩ hp
    have key (v) : T.BdryVertex v → (p v ↔ p 0) := by
      induction v using WellFoundedLT.induction with
      | _ v ih =>
        intro hb
        by_cases hv : v = 0
        · rw [hv]
        · obtain ⟨w, hw, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h5 v hv hb
          · rw [← ih _ hw ⟨e, he, .inl rfl⟩, hp e he]
          · rw [← ih _ hw ⟨e, he, .inr rfl⟩, hp e he]
    exact fun v hb => (key v hb).mpr ((key v₀ hb₀).mp hv₀)
  euler := by simpa using h6

/-- The 13 triangles that meet a given triangle of the regular lattice. -/
def polygon13 : OrientedTriangulation (Fin 12) (Fin 24) (Fin 13) where
  src := ![0, 2, 3, 3, 5, 6, 6, 8, 0, 1, 8, 9, 9, 9, 2, 7, 10, 10, 10, 11, 11, 11, 5, 4]
  tgt := ![1, 1, 2, 4, 4, 5, 7, 7, 8, 9, 9, 0, 2, 10, 11, 10, 8, 11, 6, 9, 3, 5, 10, 11]
  side := ![![0, 9, 11], ![8, 10, 11], ![9, 12, 1], ![10, 13, 16], ![7, 15, 16], ![12, 14, 19],
    ![13, 17, 19], ![14, 20, 2], ![15, 18, 6], ![17, 21, 22], ![18, 5, 22], ![20, 3, 23],
    ![21, 4, 23]]
  tgt_side := by decide

/-- The positions of the vertices of `polygon13` in the lattice. -/
def polygon13Pos : Fin 12 → ℤ × ℤ :=
  ![(-1, -1), (-1, 0), (0, 1), (1, 2), (2, 2), (2, 1), (2, 0), (1, -1), (0, -1), (0, 0), (1, 0),
    (1, 1)]

/-- The vertices are distinct lattice points and the sides of every face are steps along the three
cubic roots of `1`. -/
theorem polygon13_lattice : Function.Injective polygon13Pos ∧
    ∀ f, univ.image (fun i => polygon13Pos (polygon13.tgt (polygon13.side f i)) -
      polygon13Pos (polygon13.src (polygon13.side f i))) = {(1, 0), (0, 1), (-1, -1)} := by
  decide +kernel

theorem polygon13_isDisc : polygon13.IsDisc :=
  isDisc_of_numbering (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl

/-- The 24 triangles of the regular hexagon with side two. -/
def polygon24 : OrientedTriangulation (Fin 19) (Fin 42) (Fin 24) where
  src := ![0, 1, 3, 4, 4, 5, 7, 8, 8, 9, 11, 0, 1, 2, 11, 12, 12, 12, 13, 13, 13, 3, 10, 14, 14, 14,
    15, 15, 15, 16, 16, 16, 9, 17, 17, 17, 18, 18, 18, 5, 7, 6]
  tgt := ![1, 2, 2, 3, 5, 6, 6, 7, 9, 10, 10, 11, 12, 13, 12, 0, 13, 14, 1, 3, 15, 16, 14, 11, 15,
    9, 12, 16, 17, 13, 4, 18, 17, 14, 18, 8, 15, 5, 7, 16, 17, 18]
  side := ![![0, 12, 15], ![11, 14, 15], ![12, 16, 18], ![1, 13, 18], ![13, 19, 2], ![14, 17, 23],
    ![10, 22, 23], ![16, 20, 26], ![17, 24, 26], ![19, 21, 29], ![20, 27, 29], ![21, 30, 3],
    ![22, 25, 9], ![24, 28, 33], ![25, 32, 33], ![27, 31, 36], ![28, 34, 36], ![30, 4, 39],
    ![31, 37, 39], ![32, 35, 8], ![34, 38, 40], ![35, 7, 40], ![37, 5, 41], ![38, 6, 41]]
  tgt_side := by decide +kernel

/-- The positions of the vertices of `polygon24` in the lattice. -/
def polygon24Pos : Fin 19 → ℤ × ℤ :=
  ![(-2, -2), (-2, -1), (-2, 0), (-1, 1), (0, 2), (1, 2), (2, 2), (2, 1), (2, 0), (1, -1), (0, -2),
    (-1, -2), (-1, -1), (-1, 0), (0, -1), (0, 0), (0, 1), (1, 0), (1, 1)]

theorem polygon24_lattice : Function.Injective polygon24Pos ∧
    ∀ f, univ.image (fun i => polygon24Pos (polygon24.tgt (polygon24.side f i)) -
      polygon24Pos (polygon24.src (polygon24.side f i))) = {(1, 0), (0, 1), (-1, -1)} := by
  decide +kernel

theorem polygon24_isDisc : polygon24.IsDisc :=
  isDisc_of_numbering (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl

end LGT.Euclidean.OrientedTriangulation
