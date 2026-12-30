/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Unitary

/-!
# Moving a test across changing wire dimensions

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix QuantumCircuit ManyBody.SpectralFlow
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility.Dilation

variable {V T Z : Type} [Fintype V] [DecidableEq V] [Fintype T] [Fintype Z]
  [DecidableEq T] [DecidableEq Z] {X : V → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

omit [DecidableEq Z] in
theorem norm_apply {U : Matrix Z T ℂ} (hu : Uᴴ * U = 1) (x : EuclideanSpace ℂ T) :
    ‖toEuclideanLin U x‖ = ‖x‖ := by
  classical
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_mul_apply, hu,
    show toEuclideanLin 1 x = x from WithLp.ofLp_injective 2 (one_mulVec _),
    ← norm_eq_sqrt_re_inner]

theorem norm_move {U : Matrix Z T ℂ} (hu : Uᴴ * U = 1)
    {O : Matrix T T ℂ} (ho : ‖O‖ ≤ 1) : ‖U * O * Uᴴ‖ ≤ 1 := by
  have h : ‖U‖ ≤ 1 := by
    have he := l2_opNorm_conjTranspose_mul_self U
    rw [hu] at he
    have h1 : IsStarProjection (1 : Matrix T T ℂ) := .one _
    nlinarith [h1.norm_le]
  calc
    _ ≤ ‖U * O‖ * ‖Uᴴ‖ := l2_opNorm_mul _ _
    _ ≤ ‖U‖ * ‖O‖ * ‖U‖ := by
      rw [l2_opNorm_conjTranspose]
      gcongr
      exact l2_opNorm_mul _ _
    _ ≤ 1 * 1 * 1 := by gcongr
    _ = _ := by norm_num

theorem pull_test (U : Matrix Z (Config X) ℂ) (a : Config X) (S : Finset V)
    (v : EuclideanSpace ℂ Z) :
    loss a S (toEuclideanLin Uᴴ v) =
      (⟪v, toEuclideanLin (U * reject a S * Uᴴ) v⟫_ℂ).re := by
  rw [loss_eq]
  conv_rhs => rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
    ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint]

theorem coordinate (U : Matrix Z (Config X) ℂ) (a : Config X) (v : EuclideanSpace ℂ Z) :
    ⟪toEuclideanLin U (EuclideanSpace.single a (1 : ℂ)), v⟫_ℂ = (toEuclideanLin Uᴴ v) a := by
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    EuclideanSpace.inner_single_left, map_one, one_mul]

end ManyBody.Visibility.Dilation

end
