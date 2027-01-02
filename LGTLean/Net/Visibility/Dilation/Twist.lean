/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Column

/-!
# Moving a purification off its own ray

Rotate the eigenbasis of the reduced density by one place. The
purified state becomes orthogonal while the environment marginal
stays exactly the same, even at full Schmidt rank.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix QuantumCircuit ManyBody.SpectralFlow InnerProductSpace
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility.Dilation

variable {E R : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Fintype R]

/-- A unitary with zero mean in any specified state, without a
rank restriction on the state. -/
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
