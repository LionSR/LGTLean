/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.LatticeIso
import LGTLean.Gauge.Lattices.SquareTorus
import Mathlib.Tactic.Abel

/-!
# Translations and rotations of the square torus

The translation by a vector `v` preserves the orientation of all links. The rotation by `π/2`
about the origin, here in the clockwise direction `(x₁, x₂) ↦ (x₂, -x₁)`, carries the vertical
links to horizontal ones with the same orientation and the horizontal links to vertical ones with
the reversed orientation.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, `Transop` and `latrot`,
lines 185–208 (the counterclockwise rotation is `Λ(x₁, x₂) = (-x₂, x₁)`).

## Main definitions

* `LGT.squareTorusTranslation`, `LGT.squareTorusRotation` — the isomorphisms.
-/

namespace LGT

variable (L : ℕ)

/-- **The translation of the square torus** by the vector `v`. Source: arXiv:1507.08837,
`Transop`, lines 185–194. -/
def squareTorusTranslation (v : ZMod L × ZMod L) : (squareTorus L).Iso (squareTorus L) where
  vertex := Equiv.addRight v
  link := Equiv.prodCongr (Equiv.addRight v) (Equiv.refl Bool)
  rev _ := false
  src_link _ := rfl
  dst_link := by
    rintro ⟨⟨x, y⟩, _ | _⟩ <;> refine Prod.ext ?_ ?_ <;> simp <;> abel

/-- **The clockwise rotation of the square torus by `π/2`**, `(x₁, x₂) ↦ (x₂, -x₁)`. The link from
`x` to `x + e₁` goes to the link from `Rx - e₂` to `Rx`, reversed, and the link from `x` to
`x + e₂` to the link from `Rx` to `Rx + e₁`. Source: arXiv:1507.08837, `latrot`, lines 203–208, for
the inverse. -/
def squareTorusRotation : (squareTorus L).Iso (squareTorus L) where
  vertex :=
    { toFun := fun x ↦ (x.2, -x.1)
      invFun := fun x ↦ (-x.2, x.1)
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp }
  link :=
    { toFun := fun e ↦ match e with
        | (x, false) => ((x.2, -x.1 - 1), true)
        | (x, true) => ((x.2, -x.1), false)
      invFun := fun e ↦ match e with
        | (x, false) => ((-x.2, x.1), true)
        | (x, true) => ((-x.2 - 1, x.1), false)
      left_inv := by rintro ⟨⟨x, y⟩, _ | _⟩ <;> simp
      right_inv := by rintro ⟨⟨x, y⟩, _ | _⟩ <;> simp }
  rev e := !e.2
  src_link := by
    rintro ⟨⟨x, y⟩, _ | _⟩ <;> refine Prod.ext ?_ ?_ <;> simp
    abel
  dst_link := by rintro ⟨⟨x, y⟩, _ | _⟩ <;> refine Prod.ext ?_ ?_ <;> simp

end LGT
