/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Unitary

/-!
# Tests conjugated by rectangular isometries

Let `U` be a rectangular complex matrix with `Uᴴ U = 1`. Then `‖U x‖ = ‖x‖`, and `‖U O Uᴴ‖ ≤ 1`
for every matrix `O` with `‖O‖ ≤ 1`.

Let the columns of `U` be labelled by the configurations `Config X` of a system with sites `V`,
and let `a` be one of them. The projection `reject a S` tests whether a configuration differs from
`a` at a site in `S`, and `loss a S` is the weight of these configurations in a vector. For every
rectangular matrix `U`, the weight `loss a S (Uᴴ v)` is the expectation in `v` of
`U (reject a S) Uᴴ`, and `⟪U e_a, v⟫` is the coordinate `a` of `Uᴴ v`.

## Main results

* `ManyBody.Visibility.Dilation.norm_apply`, `ManyBody.Visibility.Dilation.norm_move`: norms.
* `ManyBody.Visibility.Dilation.pull_test`, `ManyBody.Visibility.Dilation.coordinate`: tests and
  coordinates.
-/

open Finset Matrix QuantumCircuit ManyBody.SpectralFlow
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility.Dilation

variable {V T Z : Type} [Fintype V] [DecidableEq V] [Fintype T] [Fintype Z]
  [DecidableEq T] [DecidableEq Z] {X : V → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

omit [DecidableEq Z] in
/-- A rectangular matrix with `Uᴴ U = 1` preserves the Euclidean norm. -/
theorem norm_apply {U : Matrix Z T ℂ} (hu : Uᴴ * U = 1) (x : EuclideanSpace ℂ T) :
    ‖toEuclideanLin U x‖ = ‖x‖ := by
  classical
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_mul_apply, hu,
    show toEuclideanLin 1 x = x from WithLp.ofLp_injective 2 (one_mulVec _),
    ← norm_eq_sqrt_re_inner]

/-- If `Uᴴ U = 1` and `‖O‖ ≤ 1`, then `‖U O Uᴴ‖ ≤ 1`. -/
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

/-- The weight in `Uᴴ v` of the configurations that differ from `a` at a site in `S` is the
expectation in `v` of the matrix `U (reject a S) Uᴴ`, for every rectangular matrix `U`. -/
theorem pull_test (U : Matrix Z (Config X) ℂ) (a : Config X) (S : Finset V)
    (v : EuclideanSpace ℂ Z) :
    loss a S (toEuclideanLin Uᴴ v) =
      (⟪v, toEuclideanLin (U * reject a S * Uᴴ) v⟫_ℂ).re := by
  rw [loss_eq]
  conv_rhs => rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
    ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint]

/-- The inner product of the column `U e_a` with `v` is the coordinate `a` of `Uᴴ v`. -/
theorem coordinate (U : Matrix Z (Config X) ℂ) (a : Config X) (v : EuclideanSpace ℂ Z) :
    ⟪toEuclideanLin U (EuclideanSpace.single a (1 : ℂ)), v⟫_ℂ = (toEuclideanLin Uᴴ v) a := by
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    EuclideanSpace.inner_single_left, map_one, one_mul]

end ManyBody.Visibility.Dilation

end
