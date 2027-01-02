/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.SingleTest
import Mathlib.Data.Finset.NoncommProd
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Products of commuting projections

Let `P i`, `i ∈ ι`, be pairwise commuting orthogonal projections on a finite-dimensional Hilbert
space (`Tests ι n`). For a finite set `I` of indices let `P_I = p.joint I` be their product, which
does not depend on the order; it is the projection for the event that all measurements `P i`,
`i ∈ I`, succeed.

For a matrix `U` the predicate `p.Decays U I` says that in each nonempty `J ⊆ I` there is a `j`
with

    ‖[P j, U]‖ ≤ 4^(-|J|) / 64.

When the `P j` act on regions in space and `U` is localized near one point, a region far from the
point provides such a `j`, with room for more distant regions as `J` grows.

## Main definitions

* `ManyBody.Crossing.Tests`, `ManyBody.Crossing.Tests.joint`, `ManyBody.Crossing.Tests.Decays`.

## Main results

* `ManyBody.Crossing.Tests.joint_proj`: the product is an orthogonal projection.
* `ManyBody.Crossing.Tests.joint_erase`, `ManyBody.Crossing.Tests.joint_erase_right`: any factor
  can be split off on the left or on the right.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

/-- A family of pairwise commuting orthogonal projections, indexed by `ι`. -/
structure Tests (ι n : Type*) [Fintype n] where
  /-- The projections. -/
  P : ι → Matrix n n ℂ
  /-- Each `P i` is an orthogonal projection. -/
  proj : ∀ i, IsStarProjection (P i)
  /-- The projections commute with one another. -/
  commute : ∀ i j, Commute (P i) (P j)

namespace Tests

variable {ι n : Type*} [Fintype n] [DecidableEq n]
  {R U V : Matrix n n ℂ} {I J S : Finset ι}

variable (p : Tests ι n)

/-- The product of the projections `P i` over a finite set `I` of indices. -/
def joint (I : Finset ι) : Matrix n n ℂ :=
  I.noncommProd p.P fun i _ j _ _ ↦ p.commute i j

theorem joint_empty : p.joint ∅ = 1 := noncommProd_empty _ _

theorem joint_insert [DecidableEq ι] {i : ι} (hi : i ∉ I) :
    p.joint (insert i I) = p.P i * p.joint I :=
  noncommProd_insert_of_notMem _ _ _ _ hi

theorem joint_erase [DecidableEq ι] {i : ι} (hi : i ∈ I) :
    p.joint I = p.P i * p.joint (I.erase i) :=
  (mul_noncommProd_erase I hi _ (fun j _ k _ _ ↦ p.commute j k)).symm

theorem joint_erase_right [DecidableEq ι] {i : ι} (hi : i ∈ I) :
    p.joint I = p.joint (I.erase i) * p.P i :=
  (noncommProd_erase_mul I hi _ (fun j _ k _ _ ↦ p.commute j k)).symm

/-- The product of commuting projections is an orthogonal projection. -/
theorem joint_proj (I : Finset ι) : IsStarProjection (p.joint I) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [joint_empty]; exact IsStarProjection.one _
  | @insert i I hi ih =>
    rw [joint_insert p hi]
    exact (p.proj i).mul ih (noncommProd_commute _ _ _ _ fun j _ ↦ p.commute i j)

/-- A vector fixed by every `P i`, `i ∈ I`, is fixed by their product. -/
theorem joint_fix {x : EuclideanSpace ℂ n} (h : ∀ i ∈ I, toEuclideanLin (p.P i) x = x) :
    toEuclideanLin (p.joint I) x = x := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [joint_empty]
    exact WithLp.ofLp_injective 2 (one_mulVec _)
  | @insert i I hi ih =>
    rw [joint_insert p hi, toEuclideanLin_mul_apply, ih (fun j hj ↦ h j (mem_insert_of_mem hj)),
      h i (mem_insert_self ..)]

/-- Every nonempty `J ⊆ I` contains a `j` with `‖[P j, U]‖ ≤ 4^(-|J|) / 64`. -/
def Decays (U : Matrix n n ℂ) (I : Finset ι) : Prop :=
  ∀ J ⊆ I, J.Nonempty → ∃ j ∈ J, ‖p.P j * U - U * p.P j‖ ≤ (1 / 4 : ℝ) ^ J.card / 64

variable {p} in
theorem Decays.mono (h : p.Decays U I) (hs : S ⊆ I) : p.Decays U S :=
  fun J hj ↦ h J (hj.trans hs)

end Tests

end ManyBody.Crossing

end
