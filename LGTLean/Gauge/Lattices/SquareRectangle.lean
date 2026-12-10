/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import Mathlib.Data.Fin.Basic

/-!
# The square lattice on a rectangle

The planar square lattice with open boundaries on the rectangle of `(m + 1) × (n + 1)` vertices.
The vertices are the pairs `(a, b) : Fin (m + 1) × Fin (n + 1)`. The horizontal link `inl (i, b)`
goes from `(i, b)` to `(i + 1, b)` for `i : Fin m`, and the vertical link `inr (a, j)` from
`(a, j)` to `(a, j + 1)` for `j : Fin n`. The `m × n` plaquettes are the unit squares, each
traversed counterclockwise from its lower left corner as on the torus (1409.3085v2, `mag`,
lines 387–390, `Tr(U₁ U₂ U₃† U₄†)`).

## Main definitions

* `LGT.squareRectangle` — the square lattice on the rectangle with open boundaries.
* `LGT.rectanglePlaquette` — the plaquette with lower left corner `(i, j)`, a closed path.

## Main results

* `LGT.holonomy_rectanglePlaquette` — the holonomy of a plaquette is `g₁ g₂ g₃⁻¹ g₄⁻¹`.
* `LGT.card_links_rectanglePlaquette` — the four links of a plaquette are distinct.
-/

namespace LGT

/-- The square lattice on the rectangle of `(m + 1) × (n + 1)` vertices with open boundaries: the
horizontal link `inl (i, b)` goes from `(i, b)` to `(i + 1, b)` and the vertical link `inr (a, j)`
from `(a, j)` to `(a, j + 1)`. -/
abbrev squareRectangle (m n : ℕ) :
    Lattice (Fin (m + 1) × Fin (n + 1)) ((Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)) where
  src
    | .inl e => (e.1.castSucc, e.2)
    | .inr e => (e.1, e.2.castSucc)
  dst
    | .inl e => (e.1.succ, e.2)
    | .inr e => (e.1, e.2.succ)

/-- The plaquette with lower left corner `(i, j)`: the boundary of the unit square traversed
counterclockwise, along the lower horizontal link, up the right vertical link, back along the
upper horizontal link and down the left vertical link. -/
def rectanglePlaquette {m n : ℕ} (p : Fin m × Fin n) :
    (squareRectangle m n).Path (p.1.castSucc, p.2.castSucc) (p.1.castSucc, p.2.castSucc) :=
  .forward (Sum.inl (p.1, p.2.castSucc)) <|
    .forward (Sum.inr (p.1.succ, p.2)) <|
      .backward (Sum.inl (p.1, p.2.succ)) <|
        .backward (Sum.inr (p.1.castSucc, p.2)) <|
          .nil _

/-- The holonomy of a plaquette of the rectangle: `g₁ g₂ g₃⁻¹ g₄⁻¹`, with the links in the order
of 1409.3085v2, `mag`. -/
theorem holonomy_rectanglePlaquette {m n : ℕ} {G : Type*} [Group G]
    (g : (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n) → G) (p : Fin m × Fin n) :
    (rectanglePlaquette p).holonomy g =
      g (Sum.inl (p.1, p.2.castSucc)) * g (Sum.inr (p.1.succ, p.2)) *
        (g (Sum.inl (p.1, p.2.succ)))⁻¹ * (g (Sum.inr (p.1.castSucc, p.2)))⁻¹ := by
  simp [rectanglePlaquette, Lattice.Path.holonomy, mul_assoc]

/-- A plaquette of the rectangle has four links. -/
theorem length_rectanglePlaquette {m n : ℕ} (p : Fin m × Fin n) :
    (rectanglePlaquette p).length = 4 :=
  rfl

/-- **A plaquette of the rectangle follows no link twice**: its four links are distinct. -/
theorem card_links_rectanglePlaquette {m n : ℕ} (p : Fin m × Fin n) :
    (rectanglePlaquette p).links.card = (rectanglePlaquette p).length := by
  simp [rectanglePlaquette, Lattice.Path.links, Lattice.Path.length, Fin.ext_iff]

end LGT
