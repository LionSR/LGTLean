/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.AdaptiveOrder
import LGTLean.Examples.AbelianLocalOperators
import LGTLean.Net.SpectralFlow.MatrixElements
import QICLean.ManyBody.Sites.Placement.Basic

/-!
# Indistinguishability for local matrices acting on functions of configurations

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed; in this file the group structure of `G` is not used. For a set `R` of links and a matrix
`A` indexed by the configurations on `R`, the operator `AbelianPotts.localOperator R A` acts on
functions of all configurations by `A` on the links of `R`. It is multiplication by the matrix
`place R A`, and its operator norm is at most `‖A‖`.

Let `ψ i`, `i < |G| ^ 2`, be orthonormal functions whose span `W` satisfies
`HasUniformCodeBounds W g M`, as for low-energy bands of the abelian gauge model. Let `R` consist of
links with base points in a square `v + {0, …, k}²` with `k + η L ≤ L`, `0 < η ≤ 1`, `η L ≥ 8`. Then
there is a number `m` such that for all `i`, `j`

    |⟨ψ i, localOperator R A (ψ j)⟩ - m δ_{ij}| ≤ C exp (-c L / (1 + log (1 + L))) ‖A‖,

with `C = regionCost (g / 4) M η` and `c = regionRate (g / 4) M η`. The norm of `A` is the operator
norm, and the size of `R` does not enter.

## Main results

* `LGT.AbelianFields.place_mulVec_eq_localOperator`: the operator as a matrix.
* `LGT.AbelianFields.HasUniformCodeBounds.localOperator`: the bound above.
-/

open Matrix ManyBody ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality AbelianPotts

variable {G : Type*} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {R : Finset (TorusLink L L)} {g M η : ℝ} {k : ℕ}
  {ψ : Fin (Fintype.card G ^ 2) → (TorusLink L L → G) → ℂ}

/-- The operator `localOperator R A` is multiplication by the matrix that acts as `A` on the links
of `R` and as the identity elsewhere. -/
theorem place_mulVec_eq_localOperator (A : Matrix (R → G) (R → G) ℂ)
    (f : (TorusLink L L → G) → ℂ) :
    place (X := fun _ ↦ G) R A *ᵥ f = localOperator R A f := by
  funext x
  rw [place_mulVec_apply]
  rfl

/-- **Matrix elements of a local matrix.** Let the `ψ i` be orthonormal functions whose span
satisfies `HasUniformCodeBounds` with `g` and `M`. Let `0 < η ≤ 1`, `η L ≥ 8`, `k + η L ≤ L`, and
let the links of `R` have base points in `v + {0, …, k}²`. For every matrix `A` on the
configurations of `R` there is a number `m` such that the matrix elements of `localOperator R A`
between `ψ i` and `ψ j` differ from `m δ_{ij}` by at most
`regionCost (g / 4) M η * exp (-regionRate (g / 4) M η * L / (1 + log (1 + L))) * ‖A‖`. -/
theorem HasUniformCodeBounds.localOperator
    (h : HasUniformCodeBounds (Submodule.span ℂ (Set.range fun i ↦ WithLp.toLp 2 (ψ i))) g M)
    (ho : ∀ i j, dot (ψ i) (ψ j) = if i = j then 1 else 0)
    (hη : 0 < η) (hη' : η ≤ 1) (hL : 8 ≤ η * L) (v : ZMod L × ZMod L)
    (hk : (k : ℝ) + η * L ≤ L)
    (hR : ∀ e ∈ R, ∃ i j : ℕ, i ≤ k ∧ j ≤ k ∧ e.1 = (v.1 + (i : ZMod L), v.2 + (j : ZMod L)))
    (A : Matrix (R → G) (R → G) ℂ) :
    ∃ m : ℂ, ∀ i j,
      ‖dot (ψ i) (AbelianPotts.localOperator R A (ψ j)) - if i = j then m else 0‖ ≤
        regionCost (g / 4) M η * Real.exp (-(regionRate (g / 4) M η * nearLinear L)) * ‖A‖ := by
  have h1 := h.macroscopic hη hη' hL v hk hR
    (place_mem_supportedOperators (X := fun _ ↦ G) (D := R) A)
  have h2 := h1.mono (mul_le_mul_of_nonneg_left (norm_place_le (X := fun _ ↦ G) (D := R) A)
    (mul_nonneg (regionCost_pos ..).le (Real.exp_pos _).le))
  obtain ⟨m, hm⟩ := h2.coordinates ho
  refine ⟨m, fun i j ↦ ?_⟩
  have h3 := hm i j
  rw [place_mulVec_eq_localOperator] at h3
  exact h3

end LGT.AbelianFields

end
