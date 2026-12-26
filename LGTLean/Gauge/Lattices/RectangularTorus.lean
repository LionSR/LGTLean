/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorusLinks

/-!
# The square lattice on a rectangular torus

The square lattice with periodic boundary conditions and dimensions `M × N`, the lattice of
Irmejs, Bañuls and Cirac, arXiv:2206.08909, lines 122–123: the vertices are the pairs of residues
modulo `M` and `N`, and every vertex `v` has a link `(v, false)` to `v + (1, 0)` and a link
`(v, true)` to `v + (0, 1)`. There are `2 M N` links and `M N` vertices. For `M = N = L` this is
`LGT.squareTorus L`, whose conventions for the links and the plaquettes are used here
(`LGT.rectangularTorus_self`).

## Main definitions

* `LGT.rectangularTorus` — the square lattice on the `M × N` torus.
* `LGT.rectangularPlaquette` — the plaquette at a vertex.
* `LGT.rectLeft`, `LGT.rectDown` — the links that enter a vertex.

## Main results

* `LGT.rectLinks_iff`, `LGT.nodup_rectLinks` — the four links at a vertex.
* `LGT.rect_src_ne_dst` — the links join two different vertices for `M, N ≥ 2`.
-/

namespace LGT

/-- **The square lattice on the `M × N` torus**: the link `(v, false)` goes from `v` to
`v + (1, 0)` and the link `(v, true)` from `v` to `v + (0, 1)`. Source: arXiv:2206.08909,
lines 122–123. -/
abbrev rectangularTorus (M N : ℕ) : Lattice (ZMod M × ZMod N) ((ZMod M × ZMod N) × Bool) where
  src e := e.1
  dst e := match e.2 with
    | false => (e.1.1 + 1, e.1.2)
    | true => (e.1.1, e.1.2 + 1)

/-- The `L × L` torus is `LGT.squareTorus L`. -/
theorem rectangularTorus_self (L : ℕ) : rectangularTorus L L = squareTorus L :=
  rfl

variable {M N : ℕ}

/-- The plaquette at the vertex `v`: the boundary of the unit square with lower left corner
`v`, traversed counterclockwise. -/
def rectangularPlaquette (v : ZMod M × ZMod N) : (rectangularTorus M N).Path v v :=
  .forward (v, false) <|
    .forward ((v.1 + 1, v.2), true) <|
      .backward ((v.1, v.2 + 1), false) <|
        .backward (v, true) <|
          .nil v

/-- The link to the left of a vertex `v`, from `v - (1, 0)` to `v`. -/
def rectLeft (v : ZMod M × ZMod N) : (ZMod M × ZMod N) × Bool :=
  ((v.1 - 1, v.2), false)

/-- The link down from a vertex `v`, from `v - (0, 1)` to `v`. -/
def rectDown (v : ZMod M × ZMod N) : (ZMod M × ZMod N) × Bool :=
  ((v.1, v.2 - 1), true)

/-- The link to the left of `v + (1, 0)` is the link to the right of `v`. -/
@[simp] theorem rectLeft_add_one (a : ZMod M) (b : ZMod N) :
    rectLeft (a + 1, b) = ((a, b), false) := by
  simp [rectLeft]

/-- The link down from `v + (0, 1)` is the link up from `v`. -/
@[simp] theorem rectDown_add_one (a : ZMod M) (b : ZMod N) :
    rectDown (a, b + 1) = ((a, b), true) := by
  simp [rectDown]

/-- **The links right, up, left and down are the links at the vertex.** -/
theorem rectLinks_iff (v : ZMod M × ZMod N) (e : (ZMod M × ZMod N) × Bool) :
    e ∈ [(v, false), (v, true), rectLeft v, rectDown v] ↔
      (rectangularTorus M N).src e = v ∨ (rectangularTorus M N).dst e = v := by
  obtain ⟨⟨a, b⟩, _ | _⟩ := e <;> obtain ⟨c, d⟩ := v <;>
    simp [rectLeft, rectDown, Prod.ext_iff, eq_sub_iff_add_eq]

/-- **The four links at a vertex are distinct** for `M, N ≥ 2`. -/
theorem nodup_rectLinks [Fact (1 < M)] [Fact (1 < N)] (v : ZMod M × ZMod N) :
    [(v, false), (v, true), rectLeft v, rectDown v].Nodup := by
  obtain ⟨c, d⟩ := v
  simp [rectLeft, rectDown, Prod.ext_iff, eq_sub_iff_add_eq]

/-- A link of the torus joins two different vertices for `M, N ≥ 2`. -/
theorem rect_src_ne_dst [Fact (1 < M)] [Fact (1 < N)] (e : (ZMod M × ZMod N) × Bool) :
    (rectangularTorus M N).src e ≠ (rectangularTorus M N).dst e := by
  obtain ⟨⟨a, b⟩, _ | _⟩ := e <;> simp [Prod.ext_iff]

end LGT
