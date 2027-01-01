/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Readout.Reduction

/-!
# Logical observables from an exposed register

To reproduce the logical marginal, a channel may replace everything
outside the readout support by a fixed state. This costs no accuracy,
even on transition matrices.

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

/-- Conjugate the action on the exposed register back to the original sites. -/
def pull (U : 𝑴 𝒯) (A : 𝑴 𝒜) : 𝑴 𝒯 := Uᴴ * place C A * U

theorem pull_mem (hC : C ⊆ K) (hU : U ∈ supportedOperators X K) (A : 𝑴 𝒜) :
    pull U A ∈ supportedOperators X K :=
  mul_mem (mul_mem (star_mem hU) (supportedOperators_mono hC (place_mem_supportedOperators _))) hU

/-- The logical density matrix, before discarding the inaccessible sites. -/
def read (C : Finset V) (U : 𝑴 𝒯) : 𝑴 𝒯 →ₗ[ℂ] 𝑴 (RegionConfig X C) :=
  retain X C ∘ₗ singleKrausMap U

theorem read_channel (C : Finset V) (hU : U ∈ unitaryGroup _ ℂ) :
    IsChannel (read C U) :=
  isChannel_comp (singleKrausMap_isChannel _ hU.1) (retain_channel _)

theorem read_trace (U ρ : 𝑴 𝒯) (A : 𝑴 𝒜) :
    (read C U ρ * A).trace = (ρ * pull U A).trace := by
  rw [read, LinearMap.comp_apply, retain_trace, singleKrausMap_apply,
    Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, pull]
  simp only [Matrix.mul_assoc]

theorem read_eq_of_retain_eq (hC : C ⊆ K) (hU : U ∈ supportedOperators X K)
    {ρ σ : 𝑴 𝒯} (h : retain X K ρ = retain X K σ) :
    read C U ρ = read C U σ := by
  apply Matrix.ext_iff_trace_mul_right.2
  intro A
  obtain ⟨B, hb⟩ := exists_eq_place_of_mem_supportedOperators (pull_mem hC hU A)
  rw [read_trace, read_trace, hb, ← retain_trace, ← retain_trace, h]

/-- A normalized state used only to fill the erased slots. -/
def filler (X : V → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Nonempty (X i)] (K : Finset V) : EuclideanSpace ℂ (ComplConfig X K) :=
  EuclideanSpace.single (Classical.arbitrary _) 1

variable [∀ v, Nonempty (X v)]

theorem norm_filler : ‖filler X K‖ = 1 := by simp [filler]

/-- Logical readout with access only to `K`. -/
def localRead (C K : Finset V) (U : 𝑴 𝒯) :
    𝑴 (RegionConfig X K) →ₗ[ℂ] 𝑴 (RegionConfig X C) :=
  read C U ∘ₗ singleKrausMap (insertKet (cutEquiv X K) (filler X K))

theorem localRead_channel (C K : Finset V) (hU : U ∈ unitaryGroup _ ℂ) :
    IsChannel (localRead C K U) :=
  isChannel_comp (singleKrausMap_isChannel _ (insertKet_isometry _ norm_filler))
    (read_channel C hU)

theorem localRead_retain (hC : C ⊆ K) (hU : U ∈ supportedOperators X K) (ρ : 𝑴 𝒯) :
    localRead C K U (retain X K ρ) = read C U ρ :=
  read_eq_of_retain_eq hC hU (retain_insertKet norm_filler _)

end ManyBody.Registers

end
