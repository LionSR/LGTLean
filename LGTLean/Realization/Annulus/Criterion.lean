/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.Annulus.Invariant
import LGTLean.Net.ThreeRegions.Supported

/-!
# Two string operators and a projection on a ring for every finite group

Let `G` be a finite group with at least two elements, and consider the Hilbert space with basis
the configurations `E → G` on the links of a lattice. Let `Λ.Detour D S M N C K o a b` hold:

* `M`, `N ⊆ S` are link sets, each containing a path from a vertex `a` of the region `D` to a
  vertex `b` outside `D`, and `S` contains the links inside `D`;
* `K` contains the links between `D` and its complement and a set `C` of links inside `D` that
  joins the vertex `o` to the ends of these links in `D`.

Let `W` be a subspace whose vectors are supported on configurations that are pure gauge on `S` and
invariant under gauge transformations trivial outside `D` (`LGT.Annulus.LocalWave`); the ground
states of a quantum double model are an example. Then there are unitaries `U₁` on `M`, `U₂` on `N`
and a projection `Q` on `K` with

    Q z = z,    U₂ z = U₁ z,    Q U₁ z = 0    for all z ∈ W.

This is the predicate `ManyBody.ThreeRegions.Realizes`, the input of the bound on the preparation
of `W` by shallow circuits. The unitaries are multiplication by a function of modulus one and mean
zero of the transport. The function need not be a character, so perfect groups are included.

## Main results

* `LGT.Annulus.realizes`.
-/

open Finset Matrix ManyBody LGT.GroupElement ManyBody.ThreeRegions

noncomputable section

namespace LGT.Annulus

variable {V E : Type} [DecidableEq E] {Λ : Lattice V E} {S M N C K : Finset E}
  {a b c o : V} {D : Finset V} {G : Type} [Group G] {x y : E → G} {k : V → G}

variable [DecidableEq V] {g h : G}

variable [Fintype E] [Fintype G] [DecidableEq G] {f : G → ℂ}

local notation "𝕏" => (fun _ : E ↦ G)
local notation "𝕐" => (E → G)
local notation "ℋ" => EuclideanSpace ℂ (E → G)

variable [Nontrivial G] {W : Submodule ℂ (EuclideanSpace ℂ (E → G))}

omit [DecidableEq V] in
/-- Let `G` be a nontrivial finite group and `Λ.Detour D S M N C K o a b`. If every vector of `W`
is supported on configurations that are pure gauge on `S` and invariant under gauge
transformations trivial outside `D`, then there are unitaries on `M` and `N` that agree on `W`,
and a projection on `K` that fixes `W` and annihilates the image of `W` under the unitaries. -/
theorem realizes (hp : Λ.Detour D S M N C K o a b)
    (hw : ∀ z ∈ W, LocalWave Λ D S z.ofLp) : Realizes 𝕏 W M N K := by
  classical
  obtain ⟨f, hf, he⟩ := balanced G
  let p : Paths 𝕐 :=
    ⟨stringOp Λ M a b f, stringOp Λ N a b f, detector G hp.toCollar,
      stringOp_unitary hf, stringOp_unitary hf, orbitPin_projection _⟩
  refine ⟨p, ⟨stringOp_mem f, stringOp_mem f, detector_mem _⟩, ?_⟩
  intro z hz
  have hu := hw z hz
  exact ⟨hu.accepts hp, hu.routes hp f, hu.rejects hp he⟩

end LGT.Annulus

end
