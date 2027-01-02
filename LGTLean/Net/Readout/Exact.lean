/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Readout.Observables

/-!
# Unitaries that move a subspace into a register

Let `V` be a finite set of sites with product basis `Config X`, let `W` be a subspace of the
Hilbert space and let `C ⊆ K` be sets of sites. A unitary `U` supported on `K` exposes `W` in the
register `C` with the residual vector `z` if `z` is a unit vector of the sites outside `C` and
every `x ∈ W` satisfies

    U x = f ⊗ z   for some vector f of the register C.

This is the structure `Exposes C K W U z`. The vectors `f` that occur may form a proper subspace
of the register.

Let `put U z = Uᴴ (· ⊗ z)`, a matrix from the register to the whole system. It is an isometry
whose range contains `W`. It intertwines operators `A` on the register with
`pull U A = Uᴴ (A ⊗ 1) U`, which is supported on `K`, and reading the register `C` after `U`
inverts the encoding `ρ ↦ put U z ρ (put U z)ᴴ` for every matrix `ρ` on the register.

## Main definitions

* `ManyBody.Registers.Exposes`: the hypothesis on `U`.
* `ManyBody.Registers.put`: the isometry from the register.

## Main results

* `ManyBody.Registers.Exposes.isometry`, `ManyBody.Registers.Exposes.range`: properties of
  `put U z`.
* `ManyBody.Registers.Exposes.intertwine`: the action of operators on the register.
* `ManyBody.Registers.Exposes.inverse`: reading inverts encoding.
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

/-- The unitary `U` is supported on `K ⊇ C` and maps every vector of `W` to a product `f ⊗ z` of a
vector of the register `C` and the fixed unit vector `z` of the other sites. -/
structure Exposes (C K : Finset V) (W : Submodule ℂ (EuclideanSpace ℂ 𝒯))
    (U : 𝑴 𝒯) (z : EuclideanSpace ℂ (ComplConfig X C)) : Prop where
  /-- The register lies in the region `K`. -/
  subset : C ⊆ K
  /-- The unitary acts only on the sites in `K`. -/
  support : U ∈ supportedOperators X K
  /-- The matrix `U` is unitary. -/
  unitary : U ∈ unitaryGroup _ ℂ
  /-- The residual vector is normalized. -/
  unit : ‖z‖ = 1
  /-- The image of every vector of `W` is a product with the same residual vector. -/
  common : ∀ x ∈ W, ∃ f, U *ᵥ x.ofLp = insertKet (cutEquiv X C) z *ᵥ f

/-- The matrix of the map `f ↦ Uᴴ (f ⊗ z)` from the register `C` to the whole system. -/
def put (U : 𝑴 𝒯) (z : EuclideanSpace ℂ (ComplConfig X C)) : Matrix 𝒯 𝒜 ℂ :=
  Uᴴ * insertKet 𝒆 z

namespace Exposes

variable (h : Exposes C K W U z)
include h

/-- The unitary `U` maps `Uᴴ (f ⊗ z)` back to `f ⊗ z`. -/
theorem unpack : U * put U z = insertKet 𝒆 z := by
  rw [put, ← Matrix.mul_assoc, show U * Uᴴ = 1 from h.unitary.2, Matrix.one_mul]

/-- The map `f ↦ Uᴴ (f ⊗ z)` is an isometry. -/
theorem isometry : (put U z)ᴴ * put U z = 1 := by
  rw [show (put U z)ᴴ = (insertKet 𝒆 z)ᴴ * U by
    rw [put, conjTranspose_mul, conjTranspose_conjTranspose], Matrix.mul_assoc,
    h.unpack, insertKet_isometry _ h.unit]

/-- Every vector of `W` lies in the range of the map `f ↦ Uᴴ (f ⊗ z)`. -/
theorem range {x : EuclideanSpace ℂ 𝒯} (hx : x ∈ W) : ∃ f, x.ofLp = put U z *ᵥ f := by
  obtain ⟨f, hf⟩ := h.common _ hx
  refine ⟨f, ?_⟩
  rw [put, ← mulVec_mulVec, ← hf, mulVec_mulVec, show Uᴴ * U = 1 from h.unitary.1, one_mulVec]

/-- For every operator `A` on the register, `Uᴴ (A ⊗ 1) U` maps `Uᴴ (f ⊗ z)` to `Uᴴ ((A f) ⊗ z)`. -/
theorem intertwine (A : 𝑴 𝒜) : pull U A * put U z = put U z * A := by
  rw [pull, Matrix.mul_assoc, h.unpack, Matrix.mul_assoc, place_insertKet, put,
    Matrix.mul_assoc]

/-- The adjoint relation: `(put U z)ᴴ * pull U A = A * (put U z)ᴴ`. -/
theorem intertwine_left (A : 𝑴 𝒜) : (put U z)ᴴ * pull U A = A * (put U z)ᴴ := by
  have hh := congrArg Matrix.conjTranspose (h.intertwine Aᴴ)
  simpa only [pull, conjTranspose_mul, ← place_conjTranspose, conjTranspose_conjTranspose,
    Matrix.mul_assoc] using hh

/-- Reading the register after `U` recovers every matrix `ρ` on the register from its image under
conjugation with the isometry `put U z`. -/
theorem inverse (ρ : 𝑴 𝒜) : read C U (singleKrausMap (put U z) ρ) = ρ := by
  rw [read, LinearMap.comp_apply, singleKrausMap_apply, singleKrausMap_apply,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.unpack, Matrix.mul_assoc _ (put _ _)ᴴ,
    ← conjTranspose_mul, h.unpack]
  exact retain_insertKet h.unit ρ

end Exposes

end ManyBody.Registers

end
