/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Readout.Insert

/-!
# The partial trace onto a region and the placement of operators

Let `V` be a finite set of sites with product basis `Config X`, and let `C` be a set of sites. A
configuration is a pair of a configuration of `C` and one of the other sites. The linear map
`retain X C` is the partial trace over all sites outside `C`. For a matrix `A` on the
configurations of `C` let `place C A = A ⊗ 1` be the corresponding operator on the whole system.
Then

    tr (retain X C ρ * A) = tr (ρ * place C A).

For a unit vector `z` of the sites outside `C`, the isometry `insertKet _ z : f ↦ f ⊗ z`
intertwines `A` with `place C A`, and the partial trace of `ρ ⊗ |z⟩⟨z|` is `ρ`.

## Main definitions

* `ManyBody.Registers.retain`: the partial trace onto `C`.

## Main results

* `ManyBody.Registers.retain_channel`: it is a channel, that is, completely positive and trace
  preserving.
* `ManyBody.Registers.retain_trace`: the duality with `place C`.
* `ManyBody.Registers.retain_insertKet`: adjoining a fixed pure state is a right inverse.
-/

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Registers

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {C K S : Finset V}
  {W : Submodule ℂ (EuclideanSpace ℂ (Config X))}
  {U O : Matrix (Config X) (Config X) ℂ}
  {z : EuclideanSpace ℂ (ComplConfig X C)}

local notation "𝑴 " X:max => Matrix X X ℂ
local notation "𝒜" => RegionConfig X C
local notation "𝒯" => Config X
local notation "𝒆" => cutEquiv X C

/-- The partial trace over all sites outside `C`. -/
def retain (X : V → Type) [∀ i, Fintype (X i)] (C : Finset V) :
    𝑴 (Config X) →ₗ[ℂ] 𝑴 (RegionConfig X C) :=
  BellCut.discard ((cutEquiv X C).trans (Equiv.prodComm _ _))

omit [∀ i, DecidableEq (X i)] in
/-- The entry of the partial trace at configurations `a`, `b` of `C` is the sum of
`ρ (a, c) (b, c)` over the configurations `c` of the other sites. -/
theorem retain_apply (ρ : 𝑴 𝒯) (a b : 𝒜) :
    retain X C ρ a b = ∑ c, ρ (𝒆.symm (a, c)) (𝒆.symm (b, c)) := rfl

omit [∀ i, DecidableEq (X i)] in
/-- The partial trace onto `C` is completely positive and trace preserving. -/
theorem retain_channel (C : Finset V) : IsChannel (retain X C) :=
  BellCut.discard_channel _

/-- `tr (retain X C ρ * A) = tr (ρ * (A ⊗ 1))` for every matrix `ρ` of the whole system and every
matrix `A` on the configurations of `C`. -/
theorem retain_trace (ρ : 𝑴 𝒯) (A : 𝑴 𝒜) :
    (retain X C ρ * A).trace = (ρ * place C A).trace := by
  change ((ρ.submatrix 𝒆.symm 𝒆.symm).partialTraceRight * A).trace = _
  rw [trace_partialTraceRight_mul, place, reindex_apply, Equiv.symm_symm,
    ← trace_submatrix_equiv 𝒆.symm (ρ * _), ← submatrix_mul_equiv _ _ _ 𝒆.symm]
  simp

/-- The operator `A ⊗ 1` maps `f ⊗ z` to `(A f) ⊗ z`. -/
theorem place_insertKet (A : 𝑴 𝒜) :
    place C A * insertKet 𝒆 z = insertKet 𝒆 z * A := by
  refine Matrix.ext_of_mulVec_single fun a ↦ ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  funext x
  rw [place_mulVec_apply, insertKet_mulVec, mulVec, dotProduct, sum_mul]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [insertKet_mulVec, Equiv.apply_symm_apply, mul_assoc]
  rfl

/-- If `‖z‖ = 1`, the partial trace onto `C` of `ρ ⊗ |z⟩⟨z|` is `ρ`, for every matrix `ρ` on the
configurations of `C`. -/
theorem retain_insertKet (hz : ‖z‖ = 1) (ρ : 𝑴 𝒜) :
    retain X C (singleKrausMap (insertKet 𝒆 z) ρ) = ρ := by
  apply Matrix.ext_iff_trace_mul_right.2
  intro A
  rw [retain_trace, singleKrausMap_apply, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, place_insertKet, Matrix.mul_assoc, trace_mul_comm,
    ← Matrix.mul_assoc, Matrix.mul_assoc ρ, insertKet_isometry _ hz, mul_one]

end ManyBody.Registers

end
