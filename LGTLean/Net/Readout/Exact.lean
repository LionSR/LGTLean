/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Readout.Observables

/-!
# An exposed register contains a whole subspace

The register may strictly contain the logical subspace. The isometry
extends to the entire register, so the decoding and reconstruction
channels need no projection onto legal classical labels.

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

/-- `U` exposes the input in `C` with fixed residual vector `z`.
Everything outside `K` can be inaccessible. -/
structure Exposes (C K : Finset V) (W : Submodule ℂ (EuclideanSpace ℂ 𝒯))
    (U : 𝑴 𝒯) (z : EuclideanSpace ℂ (ComplConfig X C)) : Prop where
  subset : C ⊆ K
  support : U ∈ supportedOperators X K
  unitary : U ∈ unitaryGroup _ ℂ
  unit : ‖z‖ = 1
  common : ∀ x ∈ W, ∃ f, U *ᵥ x.ofLp = insertKet (cutEquiv X C) z *ᵥ f

/-- Isometry from the exposed register, with the residual state adjoined. -/
def put (U : 𝑴 𝒯) (z : EuclideanSpace ℂ (ComplConfig X C)) : Matrix 𝒯 𝒜 ℂ :=
  Uᴴ * insertKet 𝒆 z

namespace Exposes

variable (h : Exposes C K W U z)
include h

theorem unpack : U * put U z = insertKet 𝒆 z := by
  rw [put, ← Matrix.mul_assoc, show U * Uᴴ = 1 from h.unitary.2, Matrix.one_mul]

theorem isometry : (put U z)ᴴ * put U z = 1 := by
  rw [show (put U z)ᴴ = (insertKet 𝒆 z)ᴴ * U by
    rw [put, conjTranspose_mul, conjTranspose_conjTranspose], Matrix.mul_assoc,
    h.unpack, insertKet_isometry _ h.unit]

theorem range {x : EuclideanSpace ℂ 𝒯} (hx : x ∈ W) : ∃ f, x.ofLp = put U z *ᵥ f := by
  obtain ⟨f, hf⟩ := h.common _ hx
  refine ⟨f, ?_⟩
  rw [put, ← mulVec_mulVec, ← hf, mulVec_mulVec, show Uᴴ * U = 1 from h.unitary.1, one_mulVec]

/-- The encoded logical algebra acts on all labels. -/
theorem intertwine (A : 𝑴 𝒜) : pull U A * put U z = put U z * A := by
  rw [pull, Matrix.mul_assoc, h.unpack, Matrix.mul_assoc, place_insertKet, put,
    Matrix.mul_assoc]

theorem intertwine_left (A : 𝑴 𝒜) : (put U z)ᴴ * pull U A = A * (put U z)ᴴ := by
  have hh := congrArg Matrix.conjTranspose (h.intertwine Aᴴ)
  simpa only [pull, conjTranspose_mul, ← place_conjTranspose, conjTranspose_conjTranspose,
    Matrix.mul_assoc] using hh

theorem inverse (ρ : 𝑴 𝒜) : read C U (singleKrausMap (put U z) ρ) = ρ := by
  rw [read, LinearMap.comp_apply, singleKrausMap_apply, singleKrausMap_apply,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.unpack, Matrix.mul_assoc _ (put _ _)ᴴ,
    ← conjTranspose_mul, h.unpack]
  exact retain_insertKet h.unit ρ

end Exposes

end ManyBody.Registers

end
