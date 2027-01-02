/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Actual

/-!
# The ideal decoded expectation depends only on the environment marginal

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix QuantumCircuit ManyBody.SpectralFlow
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility.Dilation

variable {T R Z : Type} [Fintype T] [Fintype R] [Fintype Z]
  {W : Submodule ℂ (EuclideanSpace ℂ T)}
  {e : T × R ≃ Z} {v w : EuclideanSpace ℂ Z}

local notation "ℍ" => EuclideanSpace ℂ T
local notation "ℙ" => EuclideanSpace ℂ Z

variable [DecidableEq T] [DecidableEq Z] {ι : Type} [Fintype ι]
  {D : ι → Matrix T T ℂ} {b : ι → EuclideanSpace ℂ T} {z : EuclideanSpace ℂ T}
  {ε : ℝ} {O : Matrix Z Z ℂ}

/-- Replace the physical part of the joint input by the fixed
residual ket and keep the logical labels coherently. -/
def ideal (e : T × R ≃ Z) (c : R → ι → ℂ) (z : ℍ) (i : ι) :=
  collect e fun r ↦ c r i • z

/-- Test against a product of the residual density with the
actual environment marginal. -/
def reference (e : T × R ≃ Z) (O : Matrix Z Z ℂ) (v : ℙ) (z : ℍ) :=
  ∑ r, ∑ s, ⟪slice e v r, slice e v s⟫_ℂ * ⟪z, toEuclideanLin (block e O r s) z⟫_ℂ

variable {c : R → ι → ℂ}

omit [DecidableEq Z] in
theorem model_norm (h : Decodes b D z ε)
    (hv : ∀ r, slice e v r = ∑ i, c r i • b i) :
    ∑ r, ∑ i, ‖c r i‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [split_sq e]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [hv, LGT.IsGappedVacua.norm_sq_sum_smul h.orthonormal]

omit [DecidableEq Z] [Fintype R] in
theorem ideal_norm [Finite R] (h : Decodes b D z ε)
    (hv : ∀ r, slice e v r = ∑ i, c r i • b i) :
    ∑ i, ‖ideal e c z i‖ ^ 2 = ‖v‖ ^ 2 := by
  let _ := Fintype.ofFinite R
  simp only [ideal, collect_sq, norm_smul, h.unit, mul_one]
  rw [sum_comm, model_norm h hv]

omit [DecidableEq Z] [Fintype R] in
theorem joint_error [Finite R] (h : Decodes b D z ε) (nv : ‖v‖ = 1)
    (hv : ∀ r, slice e v r = ∑ i, c r i • b i) :
    ∑ i, ‖actual e D v i - ideal e c z i‖ ^ 2 ≤ ε ^ 2 := by
  let _ := Fintype.ofFinite R
  simp only [split_sq e, actual, ideal, slice_sub, slice_collect]
  rw [sum_comm]
  refine (sum_le_sum (s := univ) fun r _ ↦ ?_).trans
    (show ∑ r, ε ^ 2 * ∑ i, ‖c r i‖ ^ 2 ≤ ε ^ 2 by
      rw [← mul_sum, model_norm h hv, nv, one_pow, mul_one])
  rw [hv]
  exact h.error _

theorem ideal_test (h : Decodes b D z ε)
    (hv : ∀ r, slice e v r = ∑ i, c r i • b i) (O : Matrix Z Z ℂ) :
    ∑ i, ⟪ideal e c z i, toEuclideanLin O (ideal e c z i)⟫_ℂ = reference e O v z := by
  simp only [block_inner e, ideal, slice_collect]
  unfold reference
  rw [sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [hv r, hv s, h.orthonormal.inner_sum, sum_mul]
  simp only [map_smul, inner_smul_left, inner_smul_right, mul_assoc, mul_left_comm]

end ManyBody.Visibility.Dilation

end
