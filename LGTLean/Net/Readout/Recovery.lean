/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Readout.Exact

/-!
# Uniform recovery after discarding every site outside the support

Both the encoding and the recovery are channels on *all* density
matrices. The logical register can contain unused dimensions.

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

variable [∀ i, Nonempty (X i)]

/-- Decode from `K`, add the common spectator and undo the unitary. -/
def rebuild (K : Finset V) (U : 𝑴 𝒯) (z : EuclideanSpace ℂ (ComplConfig X C)) :
    𝑴 (RegionConfig X K) →ₗ[ℂ] 𝑴 𝒯 :=
  singleKrausMap (put U z) ∘ₗ localRead C K U

namespace Exposes

variable (h : Exposes C K W U z)
include h

theorem channel : IsChannel (rebuild K U z) :=
  isChannel_comp (localRead_channel C K h.unitary) (singleKrausMap_isChannel _ h.isometry)

/-- Recovery is exact even on arbitrary transition matrices in the larger range. -/
theorem rebuild_image (ρ : 𝑴 𝒜) :
    rebuild K U z (retain X K (singleKrausMap (put U z) ρ)) =
      singleKrausMap (put U z) ρ := by
  rw [rebuild, LinearMap.comp_apply, localRead_retain h.subset h.support, h.inverse]

omit [∀ i, Nonempty (X i)] in
theorem project {x : EuclideanSpace ℂ 𝒯} (hx : x ∈ W) :
    (put U z * (put U z)ᴴ) *ᵥ x.ofLp = x.ofLp := by
  obtain ⟨f, hf⟩ := h.range hx
  rw [hf, mulVec_mulVec, Matrix.mul_assoc, h.isometry, Matrix.mul_one]

omit [∀ i, Nonempty (X i)] in
theorem project_columns (ρ : 𝑴 𝒯) (hc : ∀ y, WithLp.toLp 2 (fun x ↦ ρ x y) ∈ W) :
    put U z * (put U z)ᴴ * ρ = ρ := by
  ext x y
  exact congrFun (h.project (hc y)) x

theorem rebuild_block (ρ : 𝑴 𝒯) (hc : ∀ y, WithLp.toLp 2 (fun x ↦ ρ x y) ∈ W)
    (hr : ∀ y, WithLp.toLp 2 (fun x ↦ ρᴴ x y) ∈ W) :
    rebuild K U z (retain X K ρ) = ρ := by
  have hl := h.project_columns ρ hc
  have hr' := congrArg Matrix.conjTranspose (h.project_columns ρᴴ hr)
  simp only [conjTranspose_mul, conjTranspose_conjTranspose] at hr'
  have he : singleKrausMap (put U z) ((put U z)ᴴ * ρ * put U z) = ρ := by
    rw [singleKrausMap_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hl,
      Matrix.mul_assoc, hr']
  simpa only [he] using h.rebuild_image ((put U z)ᴴ * ρ * put U z)

/-- **Erasure with arbitrary reference.** The column condition is
equivalent to support in the reference tensored with the code for
a Hermitian input. No purity or normalization assumption. -/
theorem with_reference {R : Type*} (ρ : 𝑴 (R × 𝒯)) (hh : ρ.IsHermitian)
    (hs : ∀ a y, WithLp.toLp 2 (fun x ↦ ρ (a, x) y) ∈ W) :
    idTensorMap (rebuild K U z) (idTensorMap (retain X K) ρ) = ρ := by
  ext ⟨a, x⟩ ⟨b, y⟩
  apply congrArg (fun M : 𝑴 𝒯 ↦ M x y)
    (h.rebuild_block (bipartiteBlock ρ a b) (fun t ↦ hs a (b, t)) ?_)
  intro t
  change WithLp.toLp 2 (fun v ↦ star (ρ (a, t) (b, v))) ∈ W
  simp_rw [hh.apply]
  exact hs b (a, t)

end Exposes

end ManyBody.Registers

end
