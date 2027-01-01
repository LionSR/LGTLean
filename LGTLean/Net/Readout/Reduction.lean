/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Readout.Insert

/-!
# Regional reductions and local observables

The partial trace is dual to placement. Reinserting any fixed pure
state into the discarded subsystem is a channel and a right inverse.

These finite-register lemmas belong with site placement and channels in QICLean.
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

/-- Discard all sites off `C`. -/
def retain (X : V → Type) [∀ i, Fintype (X i)] (C : Finset V) :
    𝑴 (Config X) →ₗ[ℂ] 𝑴 (RegionConfig X C) :=
  BellCut.discard ((cutEquiv X C).trans (Equiv.prodComm _ _))

omit [∀ i, DecidableEq (X i)] in
theorem retain_apply (ρ : 𝑴 𝒯) (a b : 𝒜) :
    retain X C ρ a b = ∑ c, ρ (𝒆.symm (a, c)) (𝒆.symm (b, c)) := rfl

omit [∀ i, DecidableEq (X i)] in
theorem retain_channel (C : Finset V) : IsChannel (retain X C) :=
  BellCut.discard_channel _

theorem retain_trace (ρ : 𝑴 𝒯) (A : 𝑴 𝒜) :
    (retain X C ρ * A).trace = (ρ * place C A).trace := by
  change ((ρ.submatrix 𝒆.symm 𝒆.symm).partialTraceRight * A).trace = _
  rw [trace_partialTraceRight_mul, place, reindex_apply, Equiv.symm_symm,
    ← trace_submatrix_equiv 𝒆.symm (ρ * _), ← submatrix_mul_equiv _ _ _ 𝒆.symm]
  simp

theorem place_insertKet (A : 𝑴 𝒜) :
    place C A * insertKet 𝒆 z = insertKet 𝒆 z * A := by
  refine Matrix.ext_of_mulVec_single fun a ↦ ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  funext x
  rw [place_mulVec_apply, insertKet_mulVec, mulVec, dotProduct, sum_mul]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [insertKet_mulVec, Equiv.apply_symm_apply, mul_assoc]
  rfl

theorem retain_insertKet (hz : ‖z‖ = 1) (ρ : 𝑴 𝒜) :
    retain X C (singleKrausMap (insertKet 𝒆 z) ρ) = ρ := by
  apply Matrix.ext_iff_trace_mul_right.2
  intro A
  rw [retain_trace, singleKrausMap_apply, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, place_insertKet, Matrix.mul_assoc, trace_mul_comm,
    ← Matrix.mul_assoc, Matrix.mul_assoc ρ, insertKet_isometry _ hz, mul_one]

end ManyBody.Registers

end
