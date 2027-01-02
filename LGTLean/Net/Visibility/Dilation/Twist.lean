/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Column

/-!
# A unitary with vanishing expectation in a given state

Let `E` be a complex inner product space of finite dimension at least two, and let `x i` be
finitely many vectors of `E`. There is a unitary `U` on `E` with

    ∑ i, ⟪x i, U (x i)⟫ = 0.

The sum is the trace of `U` against the positive operator `A = ∑ i, |x i⟩⟨x i|`. In an eigenbasis
`b j` of `A`, let `U` permute the basis vectors cyclically. Then `⟪b j, A U b j⟫ = 0` for every
`j`, since `U b j` is another eigenvector of `A`, orthogonal to `b j`.

If the `x i` are the components of a vector `v` of `E ⊗ R` along a basis of `R`, the statement says
that some unitary on `E` maps `v` to a vector orthogonal to `v`. The reduced density matrix on `R`
does not change. There is no condition on the rank of `A`.

## Main results

* `ManyBody.Visibility.Dilation.twist`: the existence of `U`.
-/

open Finset Matrix QuantumCircuit ManyBody.SpectralFlow InnerProductSpace
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility.Dilation

variable {E R : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Fintype R]

/-- For finitely many vectors `x i` in a complex inner product space of finite dimension at least
two there is a unitary `U` with `∑ i, ⟪x i, U (x i)⟫ = 0`. -/
theorem twist (hd : 1 < Module.finrank ℂ E) (x : R → E) :
    ∃ U : E ≃ₗᵢ[ℂ] E, ∑ i, ⟪x i, U (x i)⟫_ℂ = 0 := by
  let n := Module.finrank ℂ E
  have : NeZero n := ⟨(lt_trans one_pos hd).ne'⟩
  let A : E →ₗ[ℂ] E := ∑ i, (rankOne ℂ (x i) (x i)).toLinearMap
  have ha (v : E) : A v = ∑ i, ⟪x i, v⟫_ℂ • x i := by
    simp [A, LinearMap.sum_apply, rankOne_apply]
  have hs : A.IsSymmetric := by
    intro u v
    rw [ha, ha, sum_inner, inner_sum]
    simp only [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
  let b := hs.eigenvectorBasis (n := n) rfl
  let p : Fin n ≃ Fin n := Equiv.addRight 1
  refine ⟨b.equiv b p, ?_⟩
  simp only [OrthonormalBasis.equiv_apply, OrthonormalBasis.repr_apply_apply,
    inner_sum, inner_smul_right]
  rw [sum_comm]
  refine sum_eq_zero fun j _ ↦ ?_
  have hn : j ≠ p j := by
    change j ≠ j + 1
    exact fun he ↦ by
      have ha : (1 : Fin n) = 0 := add_left_cancel (he.symm.trans (add_zero j).symm)
      have h1 : 1 < n := hd
      have he' := congrArg Fin.val ha
      rw [Fin.val_one', Nat.mod_eq_of_lt h1, Fin.val_zero] at he'
      contradiction
  have ho : ⟪b j, b (p j)⟫_ℂ = 0 := (orthonormal_iff_ite.1 b.orthonormal j (p j)).trans
    (ite_eq_right hn)
  have hz : ⟪b j, A (b (p j))⟫_ℂ = 0 := by
    rw [show A (b (p j)) = _ from hs.apply_eigenvectorBasis rfl (p j), inner_smul_right,
      ho, mul_zero]
  rw [ha, inner_sum] at hz
  simpa only [inner_smul_right, mul_comm] using hz

end ManyBody.Visibility.Dilation

end
