/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Rep.PiKroneckerRepresentation
import LGTLean.Rep.SectorBasis

/-!
# Gauge-invariant operators for a basis sorted into factorized sectors

Let a group `G` and a finite set `V` of vertices be given, and a state space with a basis
`|s, x⟩`, `x = (x_v)_v`, in which every gauge transformation `k : V → G` keeps the sector `s` and
acts on the indices vertex by vertex,
`Θ_k |s, x⟩ = Σ_{x'} Π_v R_{s,v}(k_v)_{x'_v x_v} |s, x'⟩`,
with finite-dimensional representations `R_{s,v}` of `G`. There may be infinitely many sectors.
Lattice gauge theories in the representation basis have this form, with and without matter
(`LGTLean/Realization/RepresentationBasisMatterOperators.lean`).

* An operator commutes with every gauge transformation exactly when each of its blocks
  `⟨s, x| O |s', x'⟩` is a combination of products `Π_v T_v(x_v, x'_v)` of intertwiners `T_v` from
  `R_{s',v}` to `R_{s,v}` (`LGT.commute_gauge_iff_block_mem_span`).
* The operators with finitely many nonzero blocks that commute with every gauge transformation are
  the finite combinations of the operator spin networks
  `Σ_{x, x'} Π_v T_v(x_v, x'_v) |s, x⟩⟨s', x'|`
  (`LGT.commute_gauge_iff_mem_span_sectorSpinNetwork`).

This is the case of a representation of `V → G` that is a Kronecker product in every sector of the
statements of `LGTLean/Rep/SectorBasis.lean`. The group is arbitrary and nothing is averaged over
it.
-/

open Matrix

noncomputable section

namespace LGT

variable {G : Type*} [Group G] {V : Type*} [Fintype V] [DecidableEq V] {S W : Type*}
  [AddCommGroup W] [Module ℂ W] {X : S → V → Type*} [∀ s v, Fintype (X s v)]
  [∀ s v, DecidableEq (X s v)] (b : Module.Basis (Σ s, ∀ v, X s v) ℂ W)
  {R : ∀ s v, G →* Matrix (X s v) (X s v) ℂ} {Θ : (V → G) → Module.End ℂ W}

/-- **The operator spin network** of a pair of sectors `(s, s')` and a family `T` of matrices at
the vertices: `Σ_{x, x'} Π_v T_v(x_v, x'_v) |s, x⟩⟨s', x'|`. -/
def sectorSpinNetwork (s s' : S) (T : ∀ v, Matrix (X s v) (X s' v) ℂ) : Module.End ℂ W :=
  SectorBasis.sectorOp b s s' (Matrix.of fun x x' ↦ ∏ v, T v (x v) (x' v))

variable {b}

/-- **An operator is gauge invariant exactly when each of its blocks is a combination of products
of intertwiners at the vertices.** This holds for every linear operator. -/
theorem commute_gauge_iff_block_mem_span
    (hΘ : ∀ k, SectorBasis.IsSectorAction b (Θ k) fun s ↦ piKroneckerHom (R s) k)
    (O : Module.End ℂ W) :
    (∀ k, Commute (Θ k) O) ↔ ∀ s s', SectorBasis.block b s s' O ∈
      Submodule.span ℂ {M | ∃ T : ∀ v, Matrix (X s v) (X s' v) ℂ,
        (∀ v, T v ∈ repIntertwiners (R s v) (R s' v)) ∧
          M = Matrix.of fun x x' ↦ ∏ v, T v (x v) (x' v)} := by
  simp only [SectorBasis.commute_iff_mem_repIntertwiners hΘ,
    repIntertwiners_piKroneckerHom_eq_span]

/-- **Operator spin networks span the gauge-invariant operators with finitely many nonzero
blocks.** -/
theorem commute_gauge_iff_mem_span_sectorSpinNetwork
    (hΘ : ∀ k, SectorBasis.IsSectorAction b (Θ k) fun s ↦ piKroneckerHom (R s) k)
    (O : Module.End ℂ W) :
    (O ∈ SectorBasis.finiteBlockOperators b ∧ ∀ k, Commute (Θ k) O) ↔
      O ∈ Submodule.span ℂ {O' | ∃ (s s' : S) (T : ∀ v, Matrix (X s v) (X s' v) ℂ),
        (∀ v, T v ∈ repIntertwiners (R s v) (R s' v)) ∧ O' = sectorSpinNetwork b s s' T} := by
  have h := SectorBasis.invariantOperators_eq_span hΘ fun s s' ↦
    repIntertwiners_piKroneckerHom_eq_span (R s) (R s')
  exact SetLike.ext_iff.mp h O

end LGT
