/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareSurfaceRefined
import LGTLean.Models.PureGauge.SquareSurfaceQuantumDouble

/-!
# The quantum double on a refined square cellulation of the surface of genus `n`

The cellulation `LGT.refinedSquareSurface n K L` of the closed orientable surface `Σ_n` of genus
`n ≥ 1` cuts every side of the `4n`-gon into `K ≥ 1` links and the polygon into `L` rings of
`4nK` squares around `2nK` central squares, so that it is fine in both the radial and the angular
direction. Its fundamental group, presented from the spanning tree of the radial links, the
spoke `0` and all side links but the last of every side (`LGT.refinedSquareSurfaceTree`), is the
surface group `⟨a₁, b₁, …, a_n, b_n | ∏ᵢ [aᵢ, bᵢ]⟩`
(`LGT.QuantumDouble.refinedSquareSurfaceFundamentalGroupEquiv`), the fundamental group of the
one-vertex cellulation by the `4n`-gon
(`LGT.QuantumDouble.refinedSquareSurfaceFundamentalGroupEquivSurface`). So the ground space of
the quantum double of a finite group `G` has the same dimension `|Hom(π₁(Σ_n), G) / G|` on the
refined cellulation as on the polygon, for all `K` and `L`
(`LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_refinedSquareSurface`).

As for `LGT.squareSurface n L`, the isomorphism is computed directly from the spanning tree
rather than through a sequence of subdivisions of links and faces. The generators of the
fundamental group form a flat configuration trivial on the tree, which is therefore the
configuration of its values on the last links of the sides
(`LGT.RefinedSquareSurface.eq_refinedConfig`), and these values satisfy the relator
(`LGT.RefinedSquareSurface.relator_eq_one`); conversely the generators of the surface group
extend to the cellulation (`LGT.RefinedSquareSurface.refinedConfig`). A side `aᵢ` or `bᵢ` goes
to its last link, a ring link to the step of the boundary of the polygon at its position, a
radial link and every other side link to the identity, and the spoke `u` to the product of the
first `2u` steps of the boundary.

Sources: arXiv:1409.3085v2, lines 603–605, for the identification of the magnetic ground space
with that of the quantum double; the degeneracy `|Hom(π₁, G) / G|` on a closed surface is
Kitaev, Ann. Phys. 303 (2003) 2, Sections 4–5, and is proved here.

## Main definitions

* `LGT.QuantumDouble.refinedSquareSurfaceToSurface`,
  `LGT.QuantumDouble.surfaceToRefinedSquareSurface` — the homomorphisms between the fundamental
  group of the refined cellulation and the surface group.
* `LGT.QuantumDouble.refinedSquareSurfaceFundamentalGroupEquiv` — `π₁` of the refined
  cellulation is the surface group.
* `LGT.QuantumDouble.refinedSquareSurfaceFundamentalGroupEquivSurface` — `π₁` of the refined
  cellulation is that of the `4n`-gon.

## Main results

* `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_refinedSquareSurface_eq_card_homConjClass`
  — the degeneracy on the refined cellulation is `|Hom(π₁(Σ_n), G) / G|`.
* `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_refinedSquareSurface` — it is the
  degeneracy on the `4n`-gon.
* `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_refinedSquareSurface_eq_squareSurface` —
  it is the degeneracy on the cellulation refined only radially, `LGT.squareSurface n L'`, for
  every `L'`.
-/

open LGT.GroupElement LGT.Lattice LGT.RefinedSquareSurface
open scoped commutatorElement

noncomputable section

namespace LGT

namespace QuantumDouble

variable {n K L : ℕ} [NeZero n] [NeZero K]

/-- The generators of the fundamental group of the refined cellulation. -/
abbrev refinedSquareSurfaceGens (e : RefinedSquareSurface.Link n K L) :
    FundamentalGroup (refinedSquareSurfaceTree n K L) (refinedSquareSurfacePlaquettes n K L) :=
  PresentedGroup.of e

/-- The generators of the fundamental group are trivial on the tree. -/
theorem refinedSquareSurfaceGens_of_mem :
    ∀ e ∈ (refinedSquareSurfaceTree n K L).links,
      refinedSquareSurfaceGens (n := n) (K := K) (L := L) e = 1 :=
  fun _ he ↦ FundamentalGroup.of_eq_one _ _ he

/-- The generators of the fundamental group are flat: their holonomy around every face is
trivial. -/
theorem holonomy_refinedSquareSurfaceGens (i : RefinedSquareSurface.Face n K L) :
    (refinedSquareSurfacePlaquettes n K L i).2.holonomy refinedSquareSurfaceGens = 1 :=
  (FundamentalGroup.holonomy_of _ _ _).trans (FundamentalGroup.mk_word_plaquette _ _ i)

variable (n K L) in
/-- The homomorphism from the fundamental group of the refined cellulation to the surface group:
the configuration of the generators of the surface group on the sides. -/
def refinedSquareSurfaceToSurface :
    FundamentalGroup (refinedSquareSurfaceTree n K L) (refinedSquareSurfacePlaquettes n K L) →*
      SurfaceGroup n :=
  (FundamentalGroup.homEquiv _ _).symm
    ⟨refinedConfig K L PresentedGroup.of, refinedConfig_of_mem _,
      holonomy_refinedConfig _ (surfaceRelator_toTuple_comp_of (MonoidHom.id _))⟩

variable (n K L) in
/-- The homomorphism from the surface group to the fundamental group of the refined cellulation:
the generators `aᵢ` and `bᵢ` go to the last links of the sides of the polygon. -/
def surfaceToRefinedSquareSurface :
    SurfaceGroup n →*
      FundamentalGroup (refinedSquareSurfaceTree n K L) (refinedSquareSurfacePlaquettes n K L) :=
  surfaceTupleEquivHom _ n ⟨toTuple fun s ↦ refinedSquareSurfaceGens (sideLink L s),
    relator_eq_one refinedSquareSurfaceGens_of_mem holonomy_refinedSquareSurfaceGens⟩

/-- The generator of the surface group of a side goes to the last link of that side. -/
theorem surfaceToRefinedSquareSurface_of (s : Fin n × Bool) :
    surfaceToRefinedSquareSurface n K L (PresentedGroup.of s) =
      refinedSquareSurfaceGens (sideLink L s) := by
  simp [surfaceToRefinedSquareSurface, surfaceTupleEquivHom]

variable (n K L) in
/-- **The fundamental group of the refined square cellulation of the surface of genus `n` is the
surface group** `⟨a₁, b₁, …, a_n, b_n | ∏ᵢ [aᵢ, bᵢ]⟩`, for every number `K` of links on each side
of the polygon and every number `L` of rings: a side goes to its last link, a ring link to the
step of the boundary of the polygon at its position, a radial link and every other side link to
the identity, and the spoke `u` to the product of the first `2u` steps of the boundary. -/
def refinedSquareSurfaceFundamentalGroupEquiv :
    FundamentalGroup (refinedSquareSurfaceTree n K L) (refinedSquareSurfacePlaquettes n K L) ≃*
      SurfaceGroup n :=
  (refinedSquareSurfaceToSurface n K L).toMulEquiv (surfaceToRefinedSquareSurface n K L)
    (PresentedGroup.ext fun e ↦ by
      rw [MonoidHom.comp_apply, refinedSquareSurfaceToSurface,
        FundamentalGroup.homEquiv_symm_apply_of, map_refinedConfig, MonoidHom.id_apply]
      simp only [surfaceToRefinedSquareSurface_of]
      exact (congrFun (eq_refinedConfig refinedSquareSurfaceGens_of_mem
        holonomy_refinedSquareSurfaceGens) e).symm)
    (PresentedGroup.ext fun s ↦ by
      rw [MonoidHom.comp_apply, surfaceToRefinedSquareSurface_of, refinedSquareSurfaceToSurface,
        FundamentalGroup.homEquiv_symm_apply_of]
      simp [refinedConfig, sideLink, sideConfig, Nat.sub_add_cancel (NeZero.one_le : 1 ≤ K)])

variable (n K L) in
/-- **The refined square cellulation and the `4n`-gon have isomorphic fundamental groups**, each
by its presentation from its spanning tree. -/
def refinedSquareSurfaceFundamentalGroupEquivSurface :
    FundamentalGroup (refinedSquareSurfaceTree n K L) (refinedSquareSurfacePlaquettes n K L) ≃*
      FundamentalGroup (surfaceTree n) (surfacePlaquettes n) :=
  (refinedSquareSurfaceFundamentalGroupEquiv n K L).trans (surfaceFundamentalGroupEquiv n).symm

variable (G : Type*) [Group G] (𝕜 : Type*) [CommRing 𝕜] [Nontrivial 𝕜] [Finite G]
  [DecidableEq G]

variable (n K L) in
/-- **The degeneracy of the quantum double on the refined square cellulation of the surface of
genus `n` is `|Hom(π₁(Σ_n), G) / G|`**, for all `K` and `L`. Source: arXiv:1409.3085v2, lines
603–605, for the identification with the quantum double; the degeneracy is Kitaev, Ann. Phys. 303
(2003) 2, Sections 4–5, and is proved here. -/
theorem finrank_quantumDoubleGroundSpace_refinedSquareSurface_eq_card_homConjClass :
    Module.finrank 𝕜
        (quantumDoubleGroundSpace 𝕜 G (refinedSquareSurface n K L)
          (refinedSquareSurfacePlaquettes n K L)) =
      Nat.card (HomConjClass G (SurfaceGroup n)) := by
  rw [finrank_quantumDoubleGroundSpace_eq_card_homConjClass G (refinedSquareSurfaceTree n K L) _
    𝕜, Nat.card_congr (homConjClassCongr G (refinedSquareSurfaceFundamentalGroupEquiv n K L))]

variable (n K L) in
/-- **Refinement in both directions in genus `n`**: the ground space of the quantum double has
the same dimension on the square cellulation with `K` links on each side of the polygon and `L`
rings as on the one-vertex cellulation by the `4n`-gon. -/
theorem finrank_quantumDoubleGroundSpace_refinedSquareSurface :
    Module.finrank 𝕜
        (quantumDoubleGroundSpace 𝕜 G (refinedSquareSurface n K L)
          (refinedSquareSurfacePlaquettes n K L)) =
      Module.finrank 𝕜
        (quantumDoubleGroundSpace 𝕜 G (surfacePolygon n) (surfacePlaquettes n)) := by
  rw [finrank_quantumDoubleGroundSpace_refinedSquareSurface_eq_card_homConjClass,
    finrank_quantumDoubleGroundSpace_surface_eq_card_homConjClass]

variable (n K L) in
/-- The ground space of the quantum double has the same dimension on the cellulation refined in
both directions as on the cellulation refined only radially, `LGT.squareSurface n L'`, with any
number `L'` of rings. -/
theorem finrank_quantumDoubleGroundSpace_refinedSquareSurface_eq_squareSurface (L' : ℕ) :
    Module.finrank 𝕜
        (quantumDoubleGroundSpace 𝕜 G (refinedSquareSurface n K L)
          (refinedSquareSurfacePlaquettes n K L)) =
      Module.finrank 𝕜
        (quantumDoubleGroundSpace 𝕜 G (squareSurface n L') (squareSurfacePlaquettes n L')) := by
  rw [finrank_quantumDoubleGroundSpace_refinedSquareSurface_eq_card_homConjClass,
    finrank_quantumDoubleGroundSpace_squareSurface_eq_card_homConjClass]

end QuantumDouble

end LGT

end
