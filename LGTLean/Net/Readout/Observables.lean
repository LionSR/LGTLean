/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Readout.Reduction

/-!
# Reading a register after a unitary supported on a region

Let `V` be a finite set of sites with product basis `Config X`, let `C` be a set of sites and `U`
a unitary. Reading the register `C` after `U` is the channel

    read C U ρ = tr_{V \ C} (U ρ Uᴴ).

It is dual to the map `pull U A = Uᴴ (A ⊗ 1) U` from operators on `C` to operators on the whole
system: `tr (read C U ρ * A) = tr (ρ * pull U A)`.

If `U` is supported on a region `K` that contains `C`, then so is `pull U A`, and `read C U ρ`
depends only on the partial trace of `ρ` onto `K`. So there is a channel `localRead C K U` from
matrices on `K` to matrices on `C` with

    localRead C K U (tr_{V \ K} ρ) = tr_{V \ C} (U ρ Uᴴ)   for every matrix ρ.

It fills the sites outside `K` with a fixed basis state and then applies `read C U`. There is no
error, and `ρ` need not be a state.

## Main definitions

* `ManyBody.Registers.pull`, `ManyBody.Registers.read`, `ManyBody.Registers.localRead`.

## Main results

* `ManyBody.Registers.read_trace`: the duality.
* `ManyBody.Registers.localRead_retain`: the displayed identity.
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

/-- The operator `Uᴴ (A ⊗ 1) U` on the whole system, for a matrix `A` on the configurations of
`C`. -/
def pull (U : 𝑴 𝒯) (A : 𝑴 𝒜) : 𝑴 𝒯 := Uᴴ * place C A * U

/-- If `C ⊆ K` and `U` is supported on `K`, then `Uᴴ (A ⊗ 1) U` is supported on `K`. -/
theorem pull_mem (hC : C ⊆ K) (hU : U ∈ supportedOperators X K) (A : 𝑴 𝒜) :
    pull U A ∈ supportedOperators X K :=
  mul_mem (mul_mem (star_mem hU) (supportedOperators_mono hC (place_mem_supportedOperators _))) hU

/-- The state of the register `C` after the unitary `U`: the linear map `ρ ↦ tr_{V \ C} (U ρ Uᴴ)`.
-/
def read (C : Finset V) (U : 𝑴 𝒯) : 𝑴 𝒯 →ₗ[ℂ] 𝑴 (RegionConfig X C) :=
  retain X C ∘ₗ singleKrausMap U

/-- For `U` unitary the map `read C U` is completely positive and trace preserving. -/
theorem read_channel (C : Finset V) (hU : U ∈ unitaryGroup _ ℂ) :
    IsChannel (read C U) :=
  isChannel_comp (singleKrausMap_isChannel _ hU.1) (retain_channel _)

/-- `tr (read C U ρ * A) = tr (ρ * pull U A)` for every matrix `ρ` of the whole system and every
matrix `A` on `C`. -/
theorem read_trace (U ρ : 𝑴 𝒯) (A : 𝑴 𝒜) :
    (read C U ρ * A).trace = (ρ * pull U A).trace := by
  rw [read, LinearMap.comp_apply, retain_trace, singleKrausMap_apply,
    Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, pull]
  simp only [Matrix.mul_assoc]

/-- If `C ⊆ K` and `U` is supported on `K`, then matrices with the same partial trace onto `K`
have the same image under `read C U`. -/
theorem read_eq_of_retain_eq (hC : C ⊆ K) (hU : U ∈ supportedOperators X K)
    {ρ σ : 𝑴 𝒯} (h : retain X K ρ = retain X K σ) :
    read C U ρ = read C U σ := by
  apply Matrix.ext_iff_trace_mul_right.2
  intro A
  obtain ⟨B, hb⟩ := exists_eq_place_of_mem_supportedOperators (pull_mem hC hU A)
  rw [read_trace, read_trace, hb, ← retain_trace, ← retain_trace, h]

/-- A basis vector of the sites outside `K`, used to fill these sites with a fixed state. -/
def filler (X : V → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Nonempty (X i)] (K : Finset V) : EuclideanSpace ℂ (ComplConfig X K) :=
  EuclideanSpace.single (Classical.arbitrary _) 1

variable [∀ v, Nonempty (X v)]

/-- The filling vector is a unit vector. -/
theorem norm_filler : ‖filler X K‖ = 1 := by simp [filler]

/-- The map from matrices on `K` to matrices on `C` that adjoins a fixed basis state outside `K`,
applies `U` and takes the partial trace onto `C`. -/
def localRead (C K : Finset V) (U : 𝑴 𝒯) :
    𝑴 (RegionConfig X K) →ₗ[ℂ] 𝑴 (RegionConfig X C) :=
  read C U ∘ₗ singleKrausMap (insertKet (cutEquiv X K) (filler X K))

/-- For `U` unitary the map `localRead C K U` is completely positive and trace preserving. -/
theorem localRead_channel (C K : Finset V) (hU : U ∈ unitaryGroup _ ℂ) :
    IsChannel (localRead C K U) :=
  isChannel_comp (singleKrausMap_isChannel _ (insertKet_isometry _ norm_filler))
    (read_channel C hU)

/-- If `C ⊆ K` and `U` is supported on `K`, then `read C U ρ` is obtained from the partial trace
of `ρ` onto `K` by the channel `localRead C K U`, for every matrix `ρ`. -/
theorem localRead_retain (hC : C ⊆ K) (hU : U ∈ supportedOperators X K) (ρ : 𝑴 𝒯) :
    localRead C K U (retain X K ρ) = read C U ρ :=
  read_eq_of_retain_eq hC hU (retain_insertKet norm_filler _)

end ManyBody.Registers

end
