/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BoxCells

/-!
# Plaquettes at a set of cubes, and links inside a sub-box

Let the box have `n j` unit intervals in the direction `j = 0, 1, 2`. Its vertices, links and
plaquettes are `LGT.CubicCells.BoxVertex n`, `BoxLink n` and `BoxPlaq n`; the two sides of a
plaquette `p` are `plaqSrc p` and `plaqDst p`, each of them a cube of the box or the exterior
(`none : Option (BoxCube n)`).

## Main definitions

* `LGT.CubicCells.touching R`: the plaquettes with at least one side in the set `R` of cubes.
* `LGT.CubicCells.verticesIn lo hi`: the vertices `x` with `lo j ≤ x j ≤ hi j` for all `j`.

## Main results

* `LGT.CubicCells.ends_linksIn_subset`: both ends of a link that lies in the sub-box with the
  corners `lo` and `hi` (`LGT.CubicCells.linksIn`) are vertices of this sub-box.

These are used for the shells between two boxes in `LGTLean/Net/OrientedShell.lean` and
`LGTLean/Net/GoodShell.lean`.
-/

open Finset

noncomputable section

namespace LGT.CubicCells

open Linking

local notation "𝔽" => ZMod 2

variable {n : Fin 3 → ℕ}

/-- The plaquettes with at least one of their two sides in the set `R`; `none ∈ R` stands for the
exterior of the box. -/
def touching (R : Set (Option (BoxCube n))) : Set (BoxPlaq n) := {p | plaqSrc p ∈ R ∨ plaqDst p ∈ R}

/-- The vertices `x` of the box with `lo j ≤ x j ≤ hi j` for `j = 0, 1, 2`. -/
def verticesIn (lo hi : Fin 3 → ℕ) : Set (BoxVertex n) :=
  {x | ∀ j, lo j ≤ (x j : ℕ) ∧ (x j : ℕ) ≤ hi j}

/-- If all links of `E` lie in the sub-box with the corners `lo` and `hi`, so do all ends of links
of `E`. -/
theorem ends_linksIn_subset {lo hi : Fin 3 → ℕ} {E : Set (BoxLink n)} (h : E ⊆ linksIn lo hi) :
    ends linkSrc linkDst E ⊆ verticesIn lo hi := by
  rintro x ⟨l, hl, rfl | rfl⟩ j
  exacts [(mem_linksIn_ends (h hl) j).1, (mem_linksIn_ends (h hl) j).2]

end LGT.CubicCells
