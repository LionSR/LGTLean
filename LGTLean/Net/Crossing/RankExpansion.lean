/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.OrbitFidelity
import QICLean.Channel.Schmidt.Rank

/-!
# Writing a bipartite vector as a sum of few products

Let `T ≃ A × B` be the basis of a bipartite space and `y : T → ℂ` a vector of Schmidt rank `k`,
the rank of the matrix `y(a, b)`. Then

    y(a, b) = ∑ i < k, f i a * g i b,    ‖f i‖ = 1,    ∑ i < k, ‖g i‖² = ‖y‖².

The `f i` form an orthonormal basis of the span of the columns, and `g i b` is the coefficient of
the column `b`; the sum of the norms is Parseval's identity in each column. The `g i` are not
claimed orthogonal, so this is weaker than the Schmidt decomposition.

## Main results

* `ManyBody.Crossing.rank_expansion`.
-/

open Matrix Finset
open scoped InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

variable {T J A B : Type*} [Fintype T] [Fintype J] [Fintype A] [Fintype B]
  {x y : T → ℂ}

/-- A vector `y` on `T ≃ A × B` is a sum of `k` products `f i ⊗ g i`, where `k` is its Schmidt
rank, the `f i` have norm one, and the squared norms of the `g i` add up to that of `y`. -/
theorem rank_expansion (e : T ≃ A × B) (y : T → ℂ) :
    ∃ (k : ℕ) (f : Fin k → A → ℂ) (g : Fin k → B → ℂ),
      k = schmidtRank (y ∘ e.symm) ∧
      (∀ t, y t = ∑ i, f i (e t).1 * g i (e t).2) ∧
      (∀ i, normSqSum (f i) = 1) ∧ ∑ i, normSqSum (g i) = normSqSum y := by
  classical
  let M := schmidtCoeffMatrix (y ∘ e.symm)
  let U := LinearMap.range M.toEuclideanLin
  let b := stdOrthonormalBasis ℂ U
  have hc (j : B) : WithLp.toLp 2 (M.col j) ∈ U := by
    refine ⟨WithLp.toLp 2 (Pi.single j 1), ?_⟩
    change WithLp.toLp 2 (M *ᵥ Pi.single j 1) = _
    rw [mulVec_single_one]
  let c := fun j ↦ (⟨_, hc j⟩ : U)
  refine ⟨Module.finrank ℂ U, fun i ↦ (b i).val.ofLp, fun i j ↦ b.repr (c j) i,
    (schmidtRank_eq_finrank_range_toEuclideanLin _).symm, fun t ↦ ?_, fun i ↦ ?_, ?_⟩
  · have h := congrArg (fun z : U ↦ z.val (e t).1) (b.sum_repr (c (e t).2))
    simp only [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at h
    have he : (c (e t).2).val (e t).1 = y t := congrArg y (e.symm_apply_apply t)
    refine he.symm.trans (h.symm.trans ?_)
    exact sum_congr rfl fun i _ ↦ mul_comm _ _
  · rw [sum_norm_sq, Submodule.norm_coe, b.orthonormal.norm_eq_one, one_pow]
  · unfold normSqSum
    rw [sum_comm, ← Equiv.sum_comp e.symm (fun t ↦ ‖y t‖ ^ 2), Fintype.sum_prod_type]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map, ← Submodule.norm_coe,
      EuclideanSpace.norm_sq_eq]
    rfl

end ManyBody.Crossing

end
