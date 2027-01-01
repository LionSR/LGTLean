/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.GroundStatePEPS.GaussLaw
import TNLean.PEPS.Approximation.Exact.ExactSquareRepresentation

/-!
# Every state on a small square is a projected entangled pair state

Every vector of the links of the open square `{0, …, L - 1}²`, with finitely many values `B` on a
link, is exactly a projected entangled pair state with bonds of dimension at most `|B|^{2L²}`
(`LGT.GroundStatePEPS.isLinkPEPS_card_pow`). The dimension grows exponentially with the number of
links, so this is of use only for squares of bounded size: there it closes the gap that a theorem
for large `L` leaves.

The input is the theorem of TNLean that every vector on an open square grid is the contraction of a
network supported on a spanning tree
(`TNLean.PEPS.ExactTreeRepresentation.exists_exact_square_tensor`).

## Main results

* `LGT.GroundStatePEPS.IsLinkPEPS.mono` — a larger bound of the bond dimension.
* `LGT.GroundStatePEPS.isLinkPEPS_card_pow` — **every state of the links is a projected entangled
  pair state**.
-/

open Finset Matrix ManyBody TNLean.PEPS

noncomputable section

namespace LGT

namespace GroundStatePEPS

variable {L : ℕ} {B : Type*} [Fintype B] [DecidableEq B] {b₀ : B}

omit [Fintype B] in
/-- A larger bound of the bond dimension. -/
theorem IsLinkPEPS.mono {D D' : ℝ} {Ψ : EuclideanSpace ℂ (HypercubicOpenLink L 2 → B)}
    (h : IsLinkPEPS b₀ D Ψ) (hD : D ≤ D') : IsLinkPEPS b₀ D' Ψ := by
  obtain ⟨q, σ, A, h1, h2⟩ := h
  exact ⟨q, σ, A, fun e ↦ ⟨(h1 e).1, (h1 e).2.trans hD⟩, h2⟩

/-- **Every state of the links is a projected entangled pair state**, with bonds of dimension at
most `(|B|²)^{L²}`. -/
theorem isLinkPEPS_card_pow (hL : 0 < L) (b₀ : B)
    (Ψ : EuclideanSpace ℂ (HypercubicOpenLink L 2 → B)) :
    IsLinkPEPS b₀ ((Fintype.card (Fin 2 → B) : ℝ) ^ (L * L)) Ψ := by
  have hq : 0 < Fintype.card (Fin 2 → B) := Fintype.card_pos_iff.2 ⟨fun _ ↦ b₀⟩
  obtain ⟨A, h1, h2, h3⟩ := ExactTreeRepresentation.exists_exact_square_tensor hq hL
    (WithLp.ofLp (gridState (linkPos L) (Fintype.equivFin (Fin 2 → B)).symm b₀ Ψ))
  exact ⟨_, (Fintype.equivFin (Fin 2 → B)).symm, A,
    fun e ↦ ⟨h1 e, by exact_mod_cast h2 e⟩, fun c ↦ congrFun h3 c⟩

end GroundStatePEPS

end LGT
