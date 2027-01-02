/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Readout.Exact
import LGTLean.Net.SpectralFlow.Distance
import Mathlib.Data.Matrix.Basis

/-!
# Operators away from an exposed register are scalar on the encoded space

Let `V` be a finite set of sites with product basis `Config X`. Let a unitary `U` supported on `K`
map every vector `x` of a subspace `W` to a product `f ⊗ z`, with `f` in the register `C ⊆ K` and
a fixed unit vector `z` (`Exposes C K W U z`). Let `put U z` be the isometry `f ↦ Uᴴ (f ⊗ z)` from
the register to the system, whose range contains `W`.

If `O` acts on a set of sites disjoint from `K`, then for some complex number `a`

    (put U z)ᴴ O (put U z) = a • 1,

because `O` commutes with the operators `Uᴴ (A ⊗ 1) U`, which act as all matrices `A` on the
register. Consequently `⟪x, O y⟫ = a ⟪x, y⟫` for all `x, y ∈ W`, which is the statement
`ScalarCompression W O 0`.

## Main results

* `ManyBody.Registers.Exposes.scalar`: the compression to the whole register.
* `ManyBody.Registers.Exposes.detection`: the compression to `W`.
-/

open Finset Matrix ManyBody.SpectralFlow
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

namespace Exposes

variable (h : Exposes C K W U z)
include h

/-- If `O` acts on sites disjoint from `K`, then its compression `(put U z)ᴴ O (put U z)` to the
whole register is a multiple of the identity. -/
theorem scalar (hO : O ∈ supportedOperators X S) (hd : Disjoint S K) :
    ∃ a : ℂ, (put U z)ᴴ * O * put U z = a • (1 : 𝑴 𝒜) := by
  have hc (A : 𝑴 𝒜) : Commute A ((put U z)ᴴ * O * put U z) := by
    have ht := commute_of_mem_supportedOperators_of_disjoint
      (pull_mem h.subset h.support A) hO hd.symm
    change _ * _ = _ * _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h.intertwine_left,
      Matrix.mul_assoc _ (pull U A) O, ht.eq, ← Matrix.mul_assoc _ O (pull U A),
      Matrix.mul_assoc _ (pull U A), h.intertwine]
    simp only [Matrix.mul_assoc]
  obtain ⟨a, ha⟩ := Matrix.mem_range_scalar_of_commute_single fun i j _ ↦ hc (single i j 1)
  refine ⟨a, ?_⟩
  rw [← ha]
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.scalar_apply]

/-- If `O` acts on sites disjoint from `K`, there is a complex number `a` with
`⟪x, O y⟫ = a ⟪x, y⟫` for all `x, y ∈ W`. -/
theorem detection (hO : O ∈ supportedOperators X S) (hd : Disjoint S K) :
    ScalarCompression W O 0 := by
  obtain ⟨a, ha⟩ := h.scalar hO hd
  refine ⟨a, fun x hx y hy ↦ ?_⟩
  obtain ⟨f, hf⟩ := h.range hx
  obtain ⟨g, hg⟩ := h.range hy
  let u := WithLp.toLp 2 f
  let v := WithLp.toLp 2 g
  have ex : x = toEuclideanLin (put U z) u := WithLp.ofLp_injective 2 hf
  have ey : y = toEuclideanLin (put U z) v := WithLp.ofLp_injective 2 hg
  rw [ex, ey, ← LinearMap.adjoint_inner_right, ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_mul_apply,
    ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
    ha, h.isometry]
  simp [inner_smul_right]

end Exposes

end ManyBody.Registers

end
