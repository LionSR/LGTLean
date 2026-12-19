/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import Mathlib.Data.ZMod.Defs

/-!
# The square lattice on a torus

The vertices are the pairs of residues modulo `L`; every vertex `v` has a horizontal link
`(v, false)` to `v + (1, 0)` and a vertical link `(v, true)` to `v + (0, 1)`. The plaquette at
`v` is the closed path around the unit square with lower left corner `v`: along the horizontal
link at `v`, the vertical link at `v + (1, 0)`, back along the horizontal link at `v + (0, 1)`
and back along the vertical link at `v`, the orientation of 1409.3085v2, `mag` (lines 387–390),
`Tr(U₁ U₂ U₃† U₄†)`.

## Main definitions

* `LGT.squareTorus` — the square lattice on the `L × L` torus.
* `LGT.squarePlaquette` — the plaquette at a vertex, a closed path.
* `LGT.squareTorusPlaquettes` — the family of all plaquettes, indexed by their lower left
  corners.
-/

namespace LGT

/-- The square lattice on the `L × L` torus: the link `(v, false)` goes from `v` to `v + (1, 0)`
and the link `(v, true)` from `v` to `v + (0, 1)`. -/
abbrev squareTorus (L : ℕ) : Lattice (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) where
  src e := e.1
  dst e := match e.2 with
    | false => (e.1.1 + 1, e.1.2)
    | true => (e.1.1, e.1.2 + 1)

/-- The plaquette at the vertex `v`: the boundary of the unit square with lower left corner
`v`, traversed counterclockwise. -/
def squarePlaquette {L : ℕ} (v : ZMod L × ZMod L) : (squareTorus L).Path v v :=
  .forward (v, false) <|
    .forward ((v.1 + 1, v.2), true) <|
      .backward ((v.1, v.2 + 1), false) <|
        .backward (v, true) <|
          .nil v

/-- The plaquettes of the square torus, as closed paths at their lower left corners. -/
abbrev squareTorusPlaquettes (L : ℕ) :
    ZMod L × ZMod L → Σ x : ZMod L × ZMod L, (squareTorus L).Path x x :=
  fun v ↦ ⟨v, squarePlaquette v⟩

/-- The holonomy of a plaquette: `g₁ g₂ g₃⁻¹ g₄⁻¹`, with the links in the order of
1409.3085v2, `mag`. -/
theorem holonomy_squarePlaquette {L : ℕ} {G : Type*} [Group G]
    (g : (ZMod L × ZMod L) × Bool → G) (v : ZMod L × ZMod L) :
    (squarePlaquette v).holonomy g =
      g (v, false) * g ((v.1 + 1, v.2), true) * (g ((v.1, v.2 + 1), false))⁻¹ *
        (g (v, true))⁻¹ := by
  simp [squarePlaquette, Lattice.Path.holonomy, mul_assoc]

end LGT
