/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Readout.Exact
import LGTLean.Net.SpectralFlow.Distance
import Mathlib.Data.Matrix.Basis

/-!
# Scalar compression outside an exposed register

The lifted algebra acts on every label of the exposed register.
Consequently an observable on disjoint sites compresses to a scalar
even on the larger subspace where all labels are allowed.

These finite-register lemmas belong with site placement and channels in QICLean.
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
