/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Blocks
import LGTLean.Net.SpectralFlow.Decoder

/-!
# A joint vector after the operators of a decoder on the system

Let `e : T × R ≃ Z` identify pairs of a system label and an environment label with joint labels,
and let `D i`, `i ∈ ι`, be matrices on the system with `∑ i, (D i)ᴴ D i = 1` (`Kraus.IsTP D`), the
Kraus operators of a channel. Applied to the system part of a joint vector `v` they give the joint
vectors `actual e D v i = (D i ⊗ 1) v`, whose components along the environment basis are
`D i (slice e v r)`.

The squared norms of these vectors add up to `‖v‖ ^ 2`. Let `O` be a matrix on the joint system
all of whose blocks `block e O r s` between environment labels commute with every `D i`. Then

    ∑ i, ⟪actual e D v i, O (actual e D v i)⟫ = ⟪v, O v⟫,

so the expectation of `O` can be computed after the channel. This applies when `O` and the `D i`
act on disjoint sets of sites of the system.

## Main definitions

* `ManyBody.Visibility.Dilation.actual`: the vectors `(D i ⊗ 1) v`.

## Main results

* `ManyBody.Visibility.Dilation.actual_norm`, `ManyBody.Visibility.Dilation.actual_test`.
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

/-- The joint vector `(D i ⊗ 1) v`, obtained by applying the matrix `D i` to every component of
`v` along the environment basis. -/
def actual (e : T × R ≃ Z) (D : ι → Matrix T T ℂ) (v : ℙ) (i : ι) :=
  collect e fun r ↦ toEuclideanLin (D i) (slice e v r)

omit [DecidableEq Z] [Fintype R] in
/-- If `∑ i, (D i)ᴴ D i = 1`, the squared norms of the vectors `(D i ⊗ 1) v` add up to `‖v‖ ^ 2`. -/
theorem actual_norm [Finite R] (e : T × R ≃ Z) (hd : Kraus.IsTP D) (v : ℙ) :
    ∑ i, ‖actual e D v i‖ ^ 2 = ‖v‖ ^ 2 := by
  let _ := Fintype.ofFinite R
  simp only [actual, collect_sq]
  rw [sum_comm, split_sq e v]
  simp only [sum_norm_sq_of_isTP hd]

private theorem preserve (hd : Kraus.IsTP D) (P : Matrix T T ℂ)
    (hc : ∀ i, Commute (D i) P) (x y : ℍ) :
    ∑ i, ⟪toEuclideanLin (D i) x, toEuclideanLin P (toEuclideanLin (D i) y)⟫_ℂ =
      ⟪x, toEuclideanLin P y⟫_ℂ := by
  have he : ∑ i, star (D i) * P * D i = P := by
    simp_rw [Matrix.mul_assoc, ← (hc _).eq, ← Matrix.mul_assoc]
    rw [← Matrix.sum_mul, show ∑ i, star (D i) * D i = 1 from hd, Matrix.one_mul]
  conv_rhs => rw [← he, map_sum, LinearMap.sum_apply, inner_sum]
  exact sum_congr rfl fun i _ ↦ (inner_conjugate (D i) P x y).symm

omit [Fintype R] in
/-- If `∑ i, (D i)ᴴ D i = 1` and every block of `O` between environment labels commutes with every
`D i`, then the expectations of `O` in the vectors `(D i ⊗ 1) v` add up to its expectation in `v`.
-/
theorem actual_test [Finite R] (hd : Kraus.IsTP D) (hc : ∀ r s i, Commute (D i) (block e O r s))
    (v : ℙ) :
    ∑ i, ⟪actual e D v i, toEuclideanLin O (actual e D v i)⟫_ℂ =
      ⟪v, toEuclideanLin O v⟫_ℂ := by
  let _ := Fintype.ofFinite R
  simp only [block_inner e, actual, slice_collect]
  rw [sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun s _ ↦ preserve hd _ (hc r s) _ _

end ManyBody.Visibility.Dilation

end
