/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CompactSpinNetwork
import LGTLean.Realization.SU2RegularRep

/-!
# The `SU(2)` spin networks as a Hilbert basis of gauge-invariant functions

The instance `G = SU(2)` of `LGTLean/Realization/CompactSpinNetwork.lean`: on any finite lattice
with links `E` and vertices `V`, the gauge-invariant functions in `L²(SU(2)^E)`, for the product of
the normalized Haar measures, have a Hilbert basis of spin networks
(`LGT.SU2Lattice.exists_hilbertBasis_spinNetwork`). The labels are the doubled spins
`j : E → ℕ` of the links together with one of `dim Inv_v(j)` intertwiners at every vertex, and the
matrices are the Wigner matrices `D^{j_e/2}(U_e)`. All spins occur; there is no truncation.

On finitely supported wave functions in the representation basis, with blocks in the monomial
bases, the corresponding statement is `LGT.SU2Lattice.exists_basis_physical_spinNetwork`
(`LGTLean/Models/SU2Lattice/OrthonormalSpinNetwork.lean`).

Source: arXiv:1409.3085v2 (Zohar, Burrello), lines 76–110, for the two bases of the link space and
the group actions, and lines 680–697 for `SU(2)`. The spin-network basis is Baez,
arXiv:gr-qc/9411007, `main.tex`, lines 305–320, for a compact Lie group.
-/

open Matrix MeasureTheory Module

noncomputable section

namespace LGT

namespace SU2Lattice

open CompactGroup SU2Irreps

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **The gauge-invariant functions in `L²(SU(2)^E)` have a Hilbert basis of spin networks**,
indexed by the doubled spins `j : E → ℕ` of the links and one of `dim Inv_v(j)` intertwiners at
every vertex: the functions
`U ↦ ∏_e √(j_e + 1) Σ_{m,n} ∏_v T_v(m, n at v) ∏_e D^{j_e/2}_{m_e n_e}(U_e)` with
`T_v ∈ Inv_v(j)`. -/
theorem exists_hilbertBasis_spinNetwork (Λ : Lattice V E) :
    ∃ B : HilbertBasis (Σ j : E → ℕ, ∀ v, Fin (finrank ℂ (intertwiners Λ wignerFamily.rep j v))) ℂ
        (gaugeInvariantL2 haarSU2 Λ),
      ∀ p : Σ j : E → ℕ, ∀ v, Fin (finrank ℂ (intertwiners Λ wignerFamily.rep j v)),
        ∃ T : ∀ v, VertexIdx Λ (fun k : ℕ ↦ Fin (k + 1)) p.1 v → ℂ,
          (∀ v, T v ∈ intertwiners Λ wignerFamily.rep p.1 v) ∧
            (B p : Lp ℂ 2 (Measure.pi fun _ : E ↦ haarSU2)) =ᵐ[Measure.pi fun _ : E ↦ haarSU2]
              fun U ↦ (∏ e, sqrtDim (p.1 e)) *
                ∑ a : ∀ e, Fin (p.1 e + 1) × Fin (p.1 e + 1),
                  (∏ v, T v (vertexEquiv Λ p.1 a v)) *
                    ∏ e, wigner (p.1 e) (U e) (a e).1 (a e).2 := by
  obtain ⟨B, hB⟩ := wignerFamily.exists_hilbertBasis_spinNetwork haarSU2 Λ
  refine ⟨B, fun p ↦ ?_⟩
  obtain ⟨T, hT, h⟩ := hB p
  refine ⟨T, hT, ?_⟩
  simpa only [compact_sqrtDim, wignerFamily_rep] using h

end SU2Lattice

end LGT

end
