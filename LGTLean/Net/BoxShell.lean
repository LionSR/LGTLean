/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BoxCells

/-!
# The vertices of a sub-box, and the plaquettes at a set of cubes

Two definitions for the shells of `LGTLean/Net/OrientedShell.lean` and `LGTLean/Net/GoodShell.lean`.

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset

noncomputable section

namespace LGT.CubicCells

open Linking

local notation "𝔽" => ZMod 2

variable {n : Fin 3 → ℕ}

/-- The plaquettes with a side in the set `R` of cubes. -/
def touching (R : Set (Option (BoxCube n))) : Set (BoxPlaq n) := {p | plaqSrc p ∈ R ∨ plaqDst p ∈ R}

/-- The vertices of a sub-box. -/
def verticesIn (lo hi : Fin 3 → ℕ) : Set (BoxVertex n) :=
  {x | ∀ j, lo j ≤ (x j : ℕ) ∧ (x j : ℕ) ≤ hi j}

theorem ends_linksIn_subset {lo hi : Fin 3 → ℕ} {E : Set (BoxLink n)} (h : E ⊆ linksIn lo hi) :
    ends linkSrc linkDst E ⊆ verticesIn lo hi := by
  rintro x ⟨l, hl, rfl | rfl⟩ j
  exacts [(mem_linksIn_ends (h hl) j).1, (mem_linksIn_ends (h hl) j).2]

end LGT.CubicCells
