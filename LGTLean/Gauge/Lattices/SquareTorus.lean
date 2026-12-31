/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.RectangularTorus
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# The square lattice on a torus

Square specialization `M = N = L` of `LGTLean/Gauge/Lattices/RectangularTorus.lean`. The vertices
are the pairs of residues modulo `L`; every vertex `v` has a horizontal link `(v, false)` to
`v + (1, 0)` and a vertical link `(v, true)` to `v + (0, 1)`. The plaquette at `v` is the closed
path around the unit square with lower left corner `v`: along the horizontal link at `v`, the
vertical link at `v + (1, 0)`, back along the horizontal link at `v + (0, 1)` and back along the
vertical link at `v`, the orientation of 1409.3085v2, `mag` (lines 387–390),
`Tr(U₁ U₂ U₃† U₄†)`.

## Main definitions

* `LGT.squareTorus` — the square lattice on the `L × L` torus.
* `LGT.squarePlaquette` — the plaquette at a vertex, a closed path.
* `LGT.squareTorusPlaquettes` — the family of all plaquettes, indexed by their lower left
  corners.
-/

namespace LGT

/-- The square lattice on the `L × L` torus: the `M = N = L` specialization of
`LGT.rectangularTorus`. -/
abbrev squareTorus (L : ℕ) : Lattice (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) :=
  rectangularTorus L L

/-- The `L × L` torus is `LGT.squareTorus L`. -/
theorem rectangularTorus_self (L : ℕ) : rectangularTorus L L = squareTorus L :=
  rfl

/-- The plaquette at the vertex `v`: the boundary of the unit square with lower left corner
`v`, traversed counterclockwise. -/
abbrev squarePlaquette {L : ℕ} (v : ZMod L × ZMod L) : (squareTorus L).Path v v :=
  rectangularPlaquette v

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
  simp [squarePlaquette, rectangularPlaquette, Lattice.Path.holonomy, mul_assoc]

/-- The square torus has `2 L²` links. -/
theorem card_squareTorus_links (L : ℕ) [NeZero L] :
    (Fintype.card ((ZMod L × ZMod L) × Bool) : ℝ) = 2 * L ^ 2 := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool]
  push_cast
  ring

/-- A square of side `L - m` has at most as many sites as the torus of side `L`. -/
theorem SquareTorus.sq_sub_le_card (L m : ℕ) [NeZero L] :
    (L - m) ^ 2 ≤ Fintype.card (ZMod L × ZMod L) := by
  rw [Fintype.card_prod, ZMod.card, ← sq]
  exact Nat.pow_le_pow_left (Nat.sub_le ..) _

/-- The four links of the plaquette at `v`. -/
def SquareTorus.plaquetteLinks {L : ℕ} (v : ZMod L × ZMod L) : Finset ((ZMod L × ZMod L) × Bool) :=
  {(v, false), ((v.1 + 1, v.2), true), ((v.1, v.2 + 1), false), (v, true)}

namespace SquareTorus

/-- The translation of the links of the square torus by `z`. -/
def linkTranslation {L : ℕ} (z : ZMod L × ZMod L) : Equiv.Perm ((ZMod L × ZMod L) × Bool) :=
  (Equiv.addRight z).prodCongr (Equiv.refl _)

end SquareTorus

end LGT
