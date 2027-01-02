/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Actual

/-!
# The ideal output of a decoder on a joint vector

Let `b j`, `j ∈ ι`, be orthonormal vectors of a system with basis labels `T`. A decoder
(`Decodes b D z ε`) consists of matrices `D i` with `∑ i, (D i)ᴴ D i = 1` and a unit vector `z`
such that for all coefficients `c`

    ∑ i, ‖D i (∑ j, c j b j) - c i z‖ ^ 2 ≤ ε ^ 2 ∑ j, ‖c j‖ ^ 2.

It transfers the coefficients to the index `i` and leaves the system in the fixed vector `z`, up
to the error `ε`.

Let `v` be a joint vector of the system and an environment with labels `R`, whose components are
`slice e v r = ∑ i, c r i b i`. The ideal output at the index `i` is the joint vector with
components `c r i z`; the actual output `actual e D v i` has the components `D i (slice e v r)`.
For `‖v‖ = 1` they differ by at most `ε` in the Hilbert space norm summed over `i`, with no factor
for the dimension of the environment. The expectation of a joint matrix `O` in the ideal output is

    reference e O v z = ∑ r, ∑ s, ⟪slice e v r, slice e v s⟫ ⟪z, block e O r s z⟫,

where `block e O r s` is the block of `O` between environment labels. It depends on `v` only
through its reduced state on the environment.

## Main definitions

* `ManyBody.Visibility.Dilation.ideal`, `ManyBody.Visibility.Dilation.reference`.

## Main results

* `ManyBody.Visibility.Dilation.joint_error`: the distance between actual and ideal output.
* `ManyBody.Visibility.Dilation.ideal_test`: the expectation in the ideal output.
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

/-- The joint vector with components `c r i z`: the output of a perfect decoder at the index `i`,
for a joint vector with components `∑ i, c r i b i`. -/
def ideal (e : T × R ≃ Z) (c : R → ι → ℂ) (z : ℍ) (i : ι) :=
  collect e fun r ↦ c r i • z

/-- The expectation of the joint matrix `O` in the product of the state of `z` on the system and
the reduced state of `v` on the environment. -/
def reference (e : T × R ≃ Z) (O : Matrix Z Z ℂ) (v : ℙ) (z : ℍ) :=
  ∑ r, ∑ s, ⟪slice e v r, slice e v s⟫_ℂ * ⟪z, toEuclideanLin (block e O r s) z⟫_ℂ

variable {c : R → ι → ℂ}

omit [DecidableEq Z] in
/-- If the components of `v` are `∑ i, c r i b i` for an orthonormal family `b`, then the squared
norms of all coefficients add up to `‖v‖ ^ 2`. -/
theorem model_norm (h : Decodes b D z ε)
    (hv : ∀ r, slice e v r = ∑ i, c r i • b i) :
    ∑ r, ∑ i, ‖c r i‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [split_sq e]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [hv, LGT.IsGappedVacua.norm_sq_sum_smul h.orthonormal]

omit [DecidableEq Z] [Fintype R] in
/-- If the components of `v` are `∑ i, c r i b i`, the squared norms of the ideal outputs add up
to `‖v‖ ^ 2`. -/
theorem ideal_norm [Finite R] (h : Decodes b D z ε)
    (hv : ∀ r, slice e v r = ∑ i, c r i • b i) :
    ∑ i, ‖ideal e c z i‖ ^ 2 = ‖v‖ ^ 2 := by
  let _ := Fintype.ofFinite R
  simp only [ideal, collect_sq, norm_smul, h.unit, mul_one]
  rw [sum_comm, model_norm h hv]

omit [DecidableEq Z] [Fintype R] in
/-- Let `b` be decoded with error `ε`, and let the unit vector `v` have the components
`∑ i, c r i b i`. Then the squared distances between the actual outputs `(D i ⊗ 1) v` and the
ideal outputs add up to at most `ε ^ 2`, whatever the dimension of the environment. -/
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

/-- If the components of `v` are `∑ i, c r i b i`, the expectations of `O` in the ideal outputs
add up to `reference e O v z`, which depends on `v` only through its reduced state on the
environment. -/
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
