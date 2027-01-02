/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.FluxTube
import LGTLean.Realization.CompactLinkGap
import LGTLean.Realization.EigenProducts
import LGTLean.Realization.IrrepBasis

/-!
# Wilson transport in a second representation

If the entries of a representation `B` carry Casimir `c` on the link
space of `D`, then so do the entries of `B(g⁻¹)`. On a path with
no repeated link the holonomy in `B` thus gives a sum of products of
eigenfunctions with that Casimir on precisely the links traversed.
This is the single-link input to the electric string construction
of arXiv:1503.02312v2, lines 1127–1157.
-/

open Matrix Finset LGT.CompactGroup

noncomputable section

namespace LGT.RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {E : Type*} {K : Module.End ℂ (Space D)} {c : ℂ}
  {m : Type*} [Fintype m] [DecidableEq m] {B : G →* Matrix m m ℂ}
variable {V : Type*} [DecidableEq E] {Λ : Lattice V E}
  {α : Type*} [Fintype α] [DecidableEq α] {T : α → lieAlgebra D}

/-- An irreducible representation from the Peter–Weyl basis supplies
eigenfunctions in the ordinary matrix-entry convention. -/
theorem IsIrrepBasis.hasEigenEntries [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    {R : IrrepFamily G d} {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)}
    (hb : IsIrrepBasis R b) (hT : IsColourBasis T) {C : ι → ℝ}
    (hC : ∀ i, casimir T (b i) = (C i.1 : ℂ) • b i) (J : ι) :
    HasEigenEntries (casimir T) (C J) (R.rep J) := by
  intro i j
  refine ⟨(sqrtDim d J)⁻¹ • inversion D (b ⟨J, j, i⟩), ?_, fun g ↦ ?_⟩
  · rw [map_smul, casimir_inversion hT, hC, map_smul, smul_comm]
  rw [smul_apply, inversion_apply, hb.val_eq, inv_mul_cancel_left₀ (R.sqrtDim_ne_zero J)]
  exact R.star_rep_inv J g j i

/-- Each matrix element of the holonomy is a sum of products of
Casimir eigenfunctions on the path. -/
theorem HasEigenEntries.holonomy (h : HasEigenEntries (casimir T) c B)
    (hT : IsColourBasis T) : ∀ {x y : V} (p : Λ.Path x y),
    p.links.card = p.length → ∀ i j,
      (fun u : E → G ↦ B (p.holonomy u) i j) ∈ eigenProducts (casimir T) c p.links
  | _, _, .nil _, _, i, j => const_mem_eigenProducts (B 1 i j)
  | _, _, .forward e p, hp, i, j => by
    obtain ⟨he, hp⟩ := p.notMem_links_of_card e hp
    have hu : (fun u : E → G ↦ B ((Lattice.Path.forward e p).holonomy u) i j) =
        ∑ k, fun u : E → G ↦ B (u e) i k * B (p.holonomy u) k j := by
      funext u
      rw [Finset.sum_apply, Lattice.Path.holonomy, map_mul, Matrix.mul_apply]
    rw [hu, Lattice.Path.links]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    obtain ⟨f, hf, heq⟩ := h i k
    simpa only [heq] using mul_mem_eigenProducts he hf (h.holonomy hT p hp k j)
  | _, _, .backward e p, hp, i, j => by
    obtain ⟨he, hp⟩ := p.notMem_links_of_card e hp
    have hu : (fun u : E → G ↦ B ((Lattice.Path.backward e p).holonomy u) i j) =
        ∑ k, fun u : E → G ↦ B (u e)⁻¹ i k * B (p.holonomy u) k j := by
      funext u
      rw [Finset.sum_apply, Lattice.Path.holonomy, map_mul, Matrix.mul_apply]
    rw [hu, Lattice.Path.links]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    obtain ⟨f, hf, heq⟩ := h i k
    have hf' : casimir T (inversion D f) = c • inversion D f := by
      rw [casimir_inversion hT, hf, map_smul]
    simpa only [inversion_apply, heq] using
      mul_mem_eigenProducts he hf' (h.holonomy hT p hp k j)

end LGT.RepFunctions
