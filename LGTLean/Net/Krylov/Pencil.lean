/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.Krylov.Compatibility
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# A polynomial matrix of order the number of chains

Only the coefficients of the terminal columns occur. Each column has as many
powers below the leading diagonal term as the length of its own chain.
-/

open Matrix Polynomial Finset
open scoped InnerProductSpace
noncomputable section

namespace ManyBody.Krylov

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype ι] {W : Submodule ℂ H} {T : H →ₗ[ℂ] H} {b : ι → H} {x : κ → H}
  {a : ι → κ} {j : ι → ℕ} {m : κ → ℕ} {c : κ → ι → ℂ}

variable [DecidableEq κ] [Fintype κ]

/-- Terminal equations, with one row and one column per chain. -/
def reduced (a : ι → κ) (j : ι → ℕ) (m : κ → ℕ) (c : κ → ι → ℂ) :
    Matrix κ κ ℂ[X] :=
  Matrix.of fun r s ↦ (if r = s then X ^ m s else 0) -
    ∑ i, if a i = s then C (star (c r i)) * X ^ j i else 0

theorem reduced_mulVec (μ : ℂ) (u : κ → ℂ) (r : κ) :
    ((reduced a j m c).map (eval μ) *ᵥ u) r =
      μ ^ m r * u r - ∑ i, star (c r i) * (μ ^ j i * u (a i)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, reduced, Matrix.of_apply, eval_sub,
    eval_finsetSum, apply_ite (eval μ), eval_mul, eval_pow, eval_X, eval_C, eval_zero,
    sub_mul, sum_sub_distrib, sum_mul, ite_mul, zero_mul]
  rw [sum_comm (s := univ (α := κ)) (t := univ (α := ι))]
  simp [mul_assoc]

theorem mem_ker_reduced {μ : ℂ} {u : κ → ℂ} :
    u ∈ LinearMap.ker ((reduced a j m c).map (eval μ)).mulVecLin ↔ Compatible a j m c μ u := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  simp only [reduced_mulVec, Pi.zero_apply, sub_eq_zero, Compatible]

namespace IsShiftBasis

variable (h : IsShiftBasis W T b x a j m c)
include h

/-- The seed coordinates give a linear isomorphism onto the kernel of the
small matrix. In particular the reduction keeps geometric multiplicities. -/
def eigenEquiv (μ : ℂ) :
    (W ⊓ Module.End.eigenspace T μ : Submodule ℂ H) ≃ₗ[ℂ]
      LinearMap.ker ((reduced a j m c).map (eval μ)).mulVecLin := by
  let L := (seedMap x).comp (W ⊓ Module.End.eigenspace T μ).subtype
  refine LinearEquiv.ofBijective (L.codRestrict _ fun y ↦ mem_ker_reduced.mpr
    (h.compatible y.property.1 (Module.End.mem_eigenspace_iff.mp y.property.2))) ⟨?_, ?_⟩
  · exact fun _ _ he ↦ h.seed_injective μ (congrArg Subtype.val he)
  · intro u
    obtain ⟨y, hy, he⟩ := h.exists_eigen (mem_ker_reduced.mp u.property)
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩

theorem isRoot_iff (μ : ℂ) :
    (reduced a j m c).det.IsRoot μ ↔ ∃ y ∈ W, y ≠ 0 ∧ T y = μ • y := by
  change evalRingHom μ (reduced a j m c).det = 0 ↔ _
  rw [RingHom.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨u, hu, he⟩
    have hc : Compatible a j m c μ u := mem_ker_reduced.mp he
    obtain ⟨y, ⟨hy, hy'⟩, rfl⟩ := h.exists_eigen hc
    exact ⟨y, hy, fun hz ↦ hu (hz ▸ map_zero _), Module.End.mem_eigenspace_iff.mp hy'⟩
  · rintro ⟨y, hy, hy0, he⟩
    refine ⟨seedMap x y, ?_, mem_ker_reduced.mpr (h.compatible hy he)⟩
    intro hz
    let v : ↥(W ⊓ Module.End.eigenspace T μ) := ⟨y, hy, Module.End.mem_eigenspace_iff.mpr he⟩
    exact hy0 (congrArg Subtype.val (show v = 0 from
      h.seed_injective μ (hz.trans (map_zero _).symm)))

end IsShiftBasis

end ManyBody.Krylov

end
