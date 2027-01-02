/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Reject

/-!
# A missing amplitude in a multidimensional subspace

We can choose one unit vector with zero overlap against a specified
input column. This avoids paying a factor of the code dimension.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility

variable {T : Type} [Fintype T] {W : Submodule ℂ (EuclideanSpace ℂ T)}
  {x y : EuclideanSpace ℂ T}

theorem rank_of_pair (hx : x ∈ W) (hy : y ∈ W) (hn : ‖x‖ = 1) (hm : ‖y‖ = 1)
    (ho : ⟪x, y⟫_ℂ = 0) : 1 < Module.finrank ℂ W := by
  by_contra! hh
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 hh
  obtain ⟨c, hc⟩ := hv ⟨x, hx⟩
  obtain ⟨d, hd⟩ := hv ⟨y, hy⟩
  have ha : c • v.val = x := congrArg Subtype.val hc
  have hb : d • v.val = y := congrArg Subtype.val hd
  rw [← ha, ← hb, inner_smul_left, inner_smul_right, mul_eq_zero, mul_eq_zero] at ho
  rcases ho with h | h | h
  · simp at h
    simp [← ha, h] at hn
  · simp [← hb, h] at hm
  · simp [← ha, inner_self_eq_zero.mp h] at hn

theorem zero_coordinate [DecidableEq T] (hd : 1 < Module.finrank ℂ W) (M : Matrix T T ℂ) (a : T) :
    ∃ y ∈ W, ‖y‖ = 1 ∧ (toEuclideanLin M y) a = 0 := by
  let f : W →ₗ[ℂ] ℂ :=
    { toFun y := (toEuclideanLin M y.val) a
      map_add' x y := by simp
      map_smul' z y := by simp }
  have hh := LinearMap.finrank_range_add_finrank_ker f
  have hr := (LinearMap.range f).finrank_le
  rw [Module.finrank_self] at hr
  have hk : LinearMap.ker f ≠ ⊥ := by
    intro he
    rw [he, finrank_bot] at hh
    omega
  obtain ⟨y, hy, hn⟩ := (LinearMap.ker f).exists_mem_ne_zero_of_ne_bot hk
  have hm : y.val ≠ 0 := fun h ↦ hn (Subtype.ext h)
  have hz : (toEuclideanLin M y.val) a = 0 := LinearMap.mem_ker.1 hy
  refine ⟨_, W.smul_mem (‖y.val‖ : ℂ)⁻¹ y.property, by simp [norm_smul, hm], ?_⟩
  simp [hz]

end ManyBody.Visibility

end
