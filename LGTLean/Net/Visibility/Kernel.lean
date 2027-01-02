/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Reject

/-!
# Unit vectors with a vanishing coordinate in a subspace

Let `W` be a subspace of `ℂᵀ`, for a finite type `T`, of dimension at least two. A linear
functional on `W` has a nonzero kernel, so for every matrix `M` and every index `a` there is a
unit vector `y ∈ W` with `(M y) a = 0`. Conversely, two orthogonal unit vectors in `W` show that
its dimension is at least two.

## Main results

* `ManyBody.Visibility.zero_coordinate`: the unit vector with a vanishing coordinate.
* `ManyBody.Visibility.rank_of_pair`: the dimension bound from an orthogonal pair.
-/

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility

variable {T : Type} [Fintype T] {W : Submodule ℂ (EuclideanSpace ℂ T)}
  {x y : EuclideanSpace ℂ T}

/-- A subspace that contains two orthogonal unit vectors has dimension at least two. -/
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

/-- A subspace of dimension at least two contains a unit vector `y` for which the coordinate `a`
of `M y` vanishes, for any given matrix `M` and index `a`. -/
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
