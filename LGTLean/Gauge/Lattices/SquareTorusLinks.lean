/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorus
import Mathlib.Data.ZMod.Basic

/-!
# The links at a vertex of the square lattice on a torus

Every vertex `v` of the square lattice `LGT.squareTorus L` on the `L × L` torus has four links:
the link to the right `v → v + (1, 0)`, the link up `v → v + (0, 1)`, the link to the left
`v - (1, 0) → v` and the link down `v - (0, 1) → v`, the links `h, v, h', v'` of Zohar and Cirac
(arXiv:1805.05347, Fig. 1e and Fig. 2a). Unlike on the rectangle, no link is missing. For
`L ≥ 2` the four links are distinct and every link joins two different vertices; for `L = 1` the
links are loops.

## Main definitions

* `LGT.torusRight`, `LGT.torusUp`, `LGT.torusLeft`, `LGT.torusDown` — the links at a vertex in
  the four directions.

## Main results

* `LGT.torusLinks_iff` — the four links are exactly the links at the vertex.
* `LGT.nodup_torusLinks` — the four links are distinct for `L ≥ 2`.
* `LGT.torus_src_ne_dst` — the links join two different vertices for `L ≥ 2`.
-/

namespace LGT

variable {L : ℕ}

/-- The link to the right of a vertex `v` of the torus, from `v` to `v + (1, 0)`. -/
abbrev torusRight (v : ZMod L × ZMod L) : (ZMod L × ZMod L) × Bool :=
  (v, false)

/-- The link up from a vertex `v` of the torus, from `v` to `v + (0, 1)`. -/
abbrev torusUp (v : ZMod L × ZMod L) : (ZMod L × ZMod L) × Bool :=
  (v, true)

/-- The link to the left of a vertex `v` of the torus, from `v - (1, 0)` to `v`. -/
def torusLeft (v : ZMod L × ZMod L) : (ZMod L × ZMod L) × Bool :=
  ((v.1 - 1, v.2), false)

/-- The link down from a vertex `v` of the torus, from `v - (0, 1)` to `v`. -/
def torusDown (v : ZMod L × ZMod L) : (ZMod L × ZMod L) × Bool :=
  ((v.1, v.2 - 1), true)

/-- The link to the left of `v + (1, 0)` is the link to the right of `v`. -/
@[simp] theorem torusLeft_add_one (a b : ZMod L) : torusLeft (a + 1, b) = ((a, b), false) := by
  simp [torusLeft]

/-- The link down from `v + (0, 1)` is the link up from `v`. -/
@[simp] theorem torusDown_add_one (a b : ZMod L) : torusDown (a, b + 1) = ((a, b), true) := by
  simp [torusDown]

/-- **The four links are the links at the vertex**: a link is one of them exactly when the vertex
is one of its ends. -/
theorem torusLinks_iff (v : ZMod L × ZMod L) (e : (ZMod L × ZMod L) × Bool) :
    e ∈ [torusRight v, torusUp v, torusLeft v, torusDown v] ↔
      (squareTorus L).src e = v ∨ (squareTorus L).dst e = v := by
  obtain ⟨⟨a, b⟩, _ | _⟩ := e <;> obtain ⟨c, d⟩ := v <;>
    simp [torusLeft, torusDown, Prod.ext_iff, eq_sub_iff_add_eq]

/-- **The four links at a vertex are distinct** for `L ≥ 2`. -/
theorem nodup_torusLinks [Fact (1 < L)] (v : ZMod L × ZMod L) :
    [torusRight v, torusUp v, torusLeft v, torusDown v].Nodup := by
  obtain ⟨c, d⟩ := v
  simp [torusLeft, torusDown, Prod.ext_iff, eq_sub_iff_add_eq]

/-- A link of the torus joins two different vertices for `L ≥ 2`. -/
theorem torus_src_ne_dst [Fact (1 < L)] (e : (ZMod L × ZMod L) × Bool) :
    (squareTorus L).src e ≠ (squareTorus L).dst e := by
  obtain ⟨⟨a, b⟩, _ | _⟩ := e <;> simp [Prod.ext_iff]

end LGT
