/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Readout.Exact

/-!
# Recovery of an encoded state from a region

Let `V` be a finite set of sites with product basis `Config X`. Let a unitary `U` supported on `K`
map every vector of a subspace `W` to a product `f ⊗ z`, with `f` in the register `C ⊆ K` and a
fixed unit vector `z` (`Exposes C K W U z`), and let `put U z` be the isometry `f ↦ Uᴴ (f ⊗ z)`.
The recovery map

    rebuild K U z : matrices on K → matrices on the whole system

reads the register `C` from the sites in `K` and encodes the result again with the isometry
`put U z`. It is a channel, and it does not depend on the state.

Let `ρ` be a matrix all of whose columns and all columns of whose adjoint lie in `W`. Then
`rebuild K U z (tr_{V \ K} ρ) = ρ`. The same holds in the presence of a reference system `R`: if
`ρ` is a Hermitian matrix on `R` and the system, whose columns lie in `W` for every label of the
reference, then the partial trace over the sites outside `K`, followed by the recovery, both
acting on the system only, gives back `ρ`. Neither positivity nor normalization is assumed.

## Main definitions

* `ManyBody.Registers.rebuild`: the recovery channel.

## Main results

* `ManyBody.Registers.Exposes.channel`: complete positivity and trace preservation.
* `ManyBody.Registers.Exposes.rebuild_block`: recovery of a matrix supported on `W`.
* `ManyBody.Registers.Exposes.with_reference`: recovery with a reference system.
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

/-- The map from matrices on `K` to matrices on the whole system that reads the register `C` and
applies the encoding `ρ ↦ put U z ρ (put U z)ᴴ`. -/
def rebuild (K : Finset V) (U : 𝑴 𝒯) (z : EuclideanSpace ℂ (ComplConfig X C)) :
    𝑴 (RegionConfig X K) →ₗ[ℂ] 𝑴 𝒯 :=
  singleKrausMap (put U z) ∘ₗ localRead C K U

namespace Exposes

variable (h : Exposes C K W U z)
include h

/-- The recovery map is completely positive and trace preserving. -/
theorem channel : IsChannel (rebuild K U z) :=
  isChannel_comp (localRead_channel C K h.unitary) (singleKrausMap_isChannel _ h.isometry)

/-- The recovery map restores every matrix of the form `put U z ρ (put U z)ᴴ`, for an arbitrary
matrix `ρ` on the register, from its partial trace onto `K`. -/
theorem rebuild_image (ρ : 𝑴 𝒜) :
    rebuild K U z (retain X K (singleKrausMap (put U z) ρ)) =
      singleKrausMap (put U z) ρ := by
  rw [rebuild, LinearMap.comp_apply, localRead_retain h.subset h.support, h.inverse]

omit [∀ i, Nonempty (X i)] in
/-- The projection onto the range of `put U z` fixes every vector of `W`. -/
theorem project {x : EuclideanSpace ℂ 𝒯} (hx : x ∈ W) :
    (put U z * (put U z)ᴴ) *ᵥ x.ofLp = x.ofLp := by
  obtain ⟨f, hf⟩ := h.range hx
  rw [hf, mulVec_mulVec, Matrix.mul_assoc, h.isometry, Matrix.mul_one]

omit [∀ i, Nonempty (X i)] in
/-- The projection onto the range of `put U z` fixes every matrix whose columns lie in `W`. -/
theorem project_columns (ρ : 𝑴 𝒯) (hc : ∀ y, WithLp.toLp 2 (fun x ↦ ρ x y) ∈ W) :
    put U z * (put U z)ᴴ * ρ = ρ := by
  ext x y
  exact congrFun (h.project (hc y)) x

/-- If the columns of `ρ` and the columns of `ρᴴ` lie in `W`, then the recovery map restores `ρ`
from its partial trace onto `K`. -/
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

/-- **Exact recovery with an arbitrary reference system.** Let `ρ` be a Hermitian matrix on a
reference and the system, whose columns, for every label of the reference, lie in `W`. Then the
partial trace over the sites outside `K` followed by the recovery map, both acting on the system
only, gives back `ρ`. No positivity or normalization is assumed. -/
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
