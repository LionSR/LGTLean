/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareSurface
import LGTLean.Models.PureGauge.QuantumDoubleGeneral

/-!
# The quantum double on a square cellulation of the surface of genus `n`

The square cellulation `LGT.squareSurface n L` of the closed orientable surface `Σ_n` of genus
`n ≥ 1` cuts the `4n`-gon into `L` rings of `4n` squares around `2n` central squares, with
`4nL + 2` vertices. Its fundamental group, presented from the spanning tree of the radial links
and the spoke `0` (`LGT.squareSurfaceTree`), is the surface group
`⟨a₁, b₁, …, a_n, b_n | ∏ᵢ [aᵢ, bᵢ]⟩` (`LGT.QuantumDouble.squareSurfaceFundamentalGroupEquiv`),
the fundamental group of the one-vertex cellulation by the `4n`-gon
(`LGT.QuantumDouble.squareSurfaceFundamentalGroupEquivSurface`). So the ground space of the
quantum double of a finite group `G` has the same dimension `|Hom(π₁(Σ_n), G) / G|` on the square
cellulation as on the polygon, for every number `L` of rings
(`LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_squareSurface`).

The isomorphism is computed directly from the spanning tree rather than through a sequence of
moves. The generators of the fundamental group form a flat configuration trivial on the tree,
which is therefore the configuration of its values on the sides of the polygon
(`LGT.SquareSurface.eq_polygonConfig`), and these values satisfy the relator
(`LGT.SquareSurface.relator_eq_one`); conversely the generators of the surface group extend to
the cellulation (`LGT.SquareSurface.polygonConfig`). A side `aᵢ` or `bᵢ` goes to itself, a ring
link to the side of the polygon at its position, a radial link to the identity and the spoke `k`
to the product of the first `2k` sides of the polygon.

Sources: arXiv:1409.3085v2, lines 603–605, for the identification of the magnetic ground space
with that of the quantum double; the degeneracy `|Hom(π₁, G) / G|` on a closed surface is
Kitaev, Ann. Phys. 303 (2003) 2, Sections 4–5, and is proved here.

## Main definitions

* `LGT.QuantumDouble.squareSurfaceToSurface`, `LGT.QuantumDouble.surfaceToSquareSurface` — the
  homomorphisms between the fundamental group of the square cellulation and the surface group.
* `LGT.QuantumDouble.squareSurfaceFundamentalGroupEquiv` — `π₁` of the square cellulation is the
  surface group.
* `LGT.QuantumDouble.squareSurfaceFundamentalGroupEquivSurface` — `π₁` of the square cellulation
  is that of the `4n`-gon.

## Main results

* `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_squareSurface_eq_card_homConjClass` — the
  degeneracy on the square cellulation is `|Hom(π₁(Σ_n), G) / G|`.
* `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_squareSurface` — it is the degeneracy on
  the `4n`-gon.
-/

open LGT.GroupElement LGT.Lattice LGT.SquareSurface
open scoped commutatorElement

noncomputable section

namespace LGT

namespace QuantumDouble

variable {n L : ℕ} [NeZero n]

/-- The generators of the fundamental group of the square cellulation. -/
abbrev squareSurfaceGens
    (e : (Fin L × (ZMod (2 * n) × Bool)) × Bool ⊕ (Fin n × Bool ⊕ ZMod (2 * n))) :
    FundamentalGroup (squareSurfaceTree n L) (squareSurfacePlaquettes n L) :=
  PresentedGroup.of e

theorem squareSurfaceGens_of_mem :
    ∀ e ∈ (squareSurfaceTree n L).links, squareSurfaceGens (n := n) (L := L) e = 1 :=
  fun _ he ↦ FundamentalGroup.of_eq_one _ _ he

theorem holonomy_squareSurfaceGens (i : Fin L × (ZMod (2 * n) × Bool) ⊕ ZMod (2 * n)) :
    (squareSurfacePlaquettes n L i).2.holonomy squareSurfaceGens = 1 :=
  (FundamentalGroup.holonomy_of _ _ _).trans (FundamentalGroup.mk_word_plaquette _ _ i)

variable (n L) in
/-- The homomorphism from the fundamental group of the square cellulation to the surface group:
the configuration of the generators of the surface group on the sides. -/
def squareSurfaceToSurface :
    FundamentalGroup (squareSurfaceTree n L) (squareSurfacePlaquettes n L) →* SurfaceGroup n :=
  (FundamentalGroup.homEquiv _ _).symm
    ⟨polygonConfig L PresentedGroup.of, polygonConfig_of_mem _,
      holonomy_polygonConfig _ (surfaceRelator_toTuple_comp_of (MonoidHom.id _))⟩

variable (n L) in
/-- The homomorphism from the surface group to the fundamental group of the square cellulation:
the generators `aᵢ` and `bᵢ` go to the sides of the polygon. -/
def surfaceToSquareSurface :
    SurfaceGroup n →* FundamentalGroup (squareSurfaceTree n L) (squareSurfacePlaquettes n L) :=
  surfaceTupleEquivHom _ n ⟨toTuple fun s ↦ squareSurfaceGens (.inr (.inl s)),
    relator_eq_one squareSurfaceGens_of_mem holonomy_squareSurfaceGens⟩

theorem surfaceToSquareSurface_of (s : Fin n × Bool) :
    surfaceToSquareSurface n L (PresentedGroup.of s) = squareSurfaceGens (.inr (.inl s)) := by
  simp [surfaceToSquareSurface, surfaceTupleEquivHom]

variable (n L) in
/-- **The fundamental group of the square cellulation of the surface of genus `n` is the surface
group** `⟨a₁, b₁, …, a_n, b_n | ∏ᵢ [aᵢ, bᵢ]⟩`, for every number `L` of rings: a side goes to
itself, a ring link to the side of the polygon at its position, a radial link to the identity and
the spoke `k` to the product of the first `2k` sides. -/
def squareSurfaceFundamentalGroupEquiv :
    FundamentalGroup (squareSurfaceTree n L) (squareSurfacePlaquettes n L) ≃* SurfaceGroup n :=
  (squareSurfaceToSurface n L).toMulEquiv (surfaceToSquareSurface n L)
    (PresentedGroup.ext fun e ↦ by
      rw [MonoidHom.comp_apply, squareSurfaceToSurface,
        FundamentalGroup.homEquiv_symm_apply_of, map_polygonConfig, MonoidHom.id_apply]
      simp only [surfaceToSquareSurface_of]
      exact (congrFun (eq_polygonConfig squareSurfaceGens_of_mem holonomy_squareSurfaceGens)
        e).symm)
    (PresentedGroup.ext fun s ↦ by
      rw [MonoidHom.comp_apply, surfaceToSquareSurface_of, squareSurfaceToSurface,
        FundamentalGroup.homEquiv_symm_apply_of]
      rfl)

variable (n L) in
/-- **The square cellulation and the `4n`-gon have isomorphic fundamental groups**, each by its
presentation from its spanning tree. -/
def squareSurfaceFundamentalGroupEquivSurface :
    FundamentalGroup (squareSurfaceTree n L) (squareSurfacePlaquettes n L) ≃*
      FundamentalGroup (surfaceTree n) (surfacePlaquettes n) :=
  (squareSurfaceFundamentalGroupEquiv n L).trans (surfaceFundamentalGroupEquiv n).symm

variable (G : Type*) [Group G] (𝕜 : Type*) [CommRing 𝕜] [Nontrivial 𝕜] [Finite G]
  [DecidableEq G]

variable (n L) in
/-- **The degeneracy of the quantum double on the square cellulation of the surface of genus `n`
is `|Hom(π₁(Σ_n), G) / G|`**, for every number `L` of rings. Source: arXiv:1409.3085v2, lines
603–605, for the identification with the quantum double; the degeneracy is Kitaev, Ann. Phys. 303
(2003) 2, Sections 4–5, and is proved here. -/
theorem finrank_quantumDoubleGroundSpace_squareSurface_eq_card_homConjClass :
    Module.finrank 𝕜
        (quantumDoubleGroundSpace 𝕜 G (squareSurface n L) (squareSurfacePlaquettes n L)) =
      Nat.card (HomConjClass G (SurfaceGroup n)) := by
  rw [finrank_quantumDoubleGroundSpace_eq_card_homConjClass G (squareSurfaceTree n L) _ 𝕜,
    Nat.card_congr (homConjClassCongr G (squareSurfaceFundamentalGroupEquiv n L))]

variable (n L) in
/-- **Refinement in genus `n`**: the ground space of the quantum double has the same dimension
on the square cellulation with `L` rings as on the one-vertex cellulation by the `4n`-gon. -/
theorem finrank_quantumDoubleGroundSpace_squareSurface :
    Module.finrank 𝕜
        (quantumDoubleGroundSpace 𝕜 G (squareSurface n L) (squareSurfacePlaquettes n L)) =
      Module.finrank 𝕜
        (quantumDoubleGroundSpace 𝕜 G (surfacePolygon n) (surfacePlaquettes n)) := by
  rw [finrank_quantumDoubleGroundSpace_squareSurface_eq_card_homConjClass,
    finrank_quantumDoubleGroundSpace_surface_eq_card_homConjClass]

end QuantumDouble

end LGT

end
