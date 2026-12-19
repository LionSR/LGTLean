/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import Mathlib.Algebra.Group.Commutator
import Mathlib.Data.List.FinRange

/-!
# The closed orientable surface of genus `n` as a lattice

The closed orientable surface `Σ_n` of genus `n` is the `4n`-gon with its sides identified in the
pattern `a₁ b₁ a₁⁻¹ b₁⁻¹ ⋯ a_n b_n a_n⁻¹ b_n⁻¹`. This is a cellulation with one vertex (all the
corners of the polygon are identified), `2n` links `a_i = (i, false)` and `b_i = (i, true)`, all
of them loops at the vertex, and one plaquette, the polygon, whose boundary is the closed path
`a₁ b₁ a₁⁻¹ b₁⁻¹ ⋯ a_n b_n a_n⁻¹ b_n⁻¹`. Its holonomy in a configuration `g` is the product of
the commutators `⁅g aᵢ, g bᵢ⁆`, the relator of the standard presentation of the fundamental group
`π₁(Σ_n) = ⟨a₁, b₁, …, a_n, b_n | ∏ᵢ [aᵢ, bᵢ]⟩`.

For `n = 0` this is the sphere with one vertex, no links and one plaquette, the constant path.

## Main definitions

* `LGT.surfacePolygon` — the one-vertex cellulation of the surface of genus `n`.
* `LGT.surfaceCommutatorPath` — the closed path `aᵢ bᵢ aᵢ⁻¹ bᵢ⁻¹`.
* `LGT.surfacePlaquette` — the boundary of the `4n`-gon.
* `LGT.surfacePlaquettes` — the family of plaquettes, of which there is one.

## Main results

* `LGT.holonomy_surfacePlaquette` — the holonomy of the plaquette is `∏ᵢ ⁅g aᵢ, g bᵢ⁆`.
-/

open scoped commutatorElement

namespace LGT

/-- **The one-vertex cellulation of the closed orientable surface of genus `n`**: one vertex and
`2n` loops at it, `aᵢ = (i, false)` and `bᵢ = (i, true)`, the sides of the `4n`-gon identified
in the pattern `a₁ b₁ a₁⁻¹ b₁⁻¹ ⋯ a_n b_n a_n⁻¹ b_n⁻¹`. -/
abbrev surfacePolygon (n : ℕ) : Lattice Unit (Fin n × Bool) where
  src _ := ()
  dst _ := ()

/-- The closed path `aᵢ bᵢ aᵢ⁻¹ bᵢ⁻¹` along four consecutive sides of the polygon. -/
def surfaceCommutatorPath {n : ℕ} (i : Fin n) : (surfacePolygon n).Path () () :=
  .forward (i, false) <|
    .forward (i, true) <|
      .backward (i, false) <|
        .backward (i, true) <|
          .nil ()

/-- The concatenation of the closed paths `aᵢ bᵢ aᵢ⁻¹ bᵢ⁻¹` for the indices of a list. -/
def surfaceWordPath {n : ℕ} : List (Fin n) → (surfacePolygon n).Path () ()
  | [] => .nil ()
  | i :: l => (surfaceCommutatorPath i).append (surfaceWordPath l)

/-- **The plaquette of the surface of genus `n`**: the boundary of the `4n`-gon,
`a₁ b₁ a₁⁻¹ b₁⁻¹ ⋯ a_n b_n a_n⁻¹ b_n⁻¹`. -/
def surfacePlaquette (n : ℕ) : (surfacePolygon n).Path () () :=
  surfaceWordPath (List.finRange n)

/-- The plaquettes of the surface of genus `n`: the single plaquette, the polygon. -/
abbrev surfacePlaquettes (n : ℕ) : Unit → Σ x : Unit, (surfacePolygon n).Path x x :=
  fun _ ↦ ⟨(), surfacePlaquette n⟩

section Holonomy

variable {G : Type*} [Group G] {n : ℕ}

theorem holonomy_surfaceCommutatorPath (g : Fin n × Bool → G) (i : Fin n) :
    (surfaceCommutatorPath i).holonomy g = ⁅g (i, false), g (i, true)⁆ := by
  simp [surfaceCommutatorPath, Lattice.Path.holonomy, commutatorElement_def, mul_assoc]

theorem holonomy_surfaceWordPath (g : Fin n × Bool → G) (l : List (Fin n)) :
    (surfaceWordPath l).holonomy g = (l.map fun i ↦ ⁅g (i, false), g (i, true)⁆).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [surfaceWordPath, Lattice.Path.holonomy_append, holonomy_surfaceCommutatorPath, ih,
      List.map_cons, List.prod_cons]

/-- **The holonomy of the plaquette of the surface of genus `n`** is the product of the
commutators `⁅g aᵢ, g bᵢ⁆`, in the order of the indices. -/
theorem holonomy_surfacePlaquette (g : Fin n × Bool → G) :
    (surfacePlaquette n).holonomy g = (List.ofFn fun i ↦ ⁅g (i, false), g (i, true)⁆).prod := by
  rw [surfacePlaquette, holonomy_surfaceWordPath, List.ofFn_eq_map]

end Holonomy

end LGT
