/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.Annulus.Invariant
import LGTLean.Net.ThreeRegions.Supported

/-!
# A three-region witness from two routes and a collar

This applies to any group, including perfect groups, subject to the
finite nontrivial alphabet and local wave conditions in the theorem.
The two unitaries and one measurement work on an entire subspace.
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
/-- **Local detour obstruction.** Trivial holonomy on the patch
in the form of a potential, together with interior gauge invariance,
gives two localized unitaries acting alike on the subspace and a
localized projection which distinguishes the result perfectly. -/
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
