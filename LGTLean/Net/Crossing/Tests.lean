/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.SingleTest
import Mathlib.Data.Finset.NoncommProd
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Simultaneous success of commuting tests

Use unordered products, so the order of the tests can be chosen again
when estimating the error for each symmetry.

This belongs with the finite-dimensional subspace tools in QICLean.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

/-- A family of compatible projective tests. -/
structure Tests (ι n : Type*) [Fintype n] where
  P : ι → Matrix n n ℂ
  proj : ∀ i, IsStarProjection (P i)
  commute : ∀ i j, Commute (P i) (P j)

namespace Tests

variable {ι n : Type*} [Fintype n] [DecidableEq n]
  {R U V : Matrix n n ℂ} {I J S : Finset ι}

variable (p : Tests ι n)

/-- The outcome where all of the tests indexed by the set succeed. -/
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

theorem joint_proj (I : Finset ι) : IsStarProjection (p.joint I) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [joint_empty]; exact IsStarProjection.one _
  | @insert i I hi ih =>
    rw [joint_insert p hi]
    exact (p.proj i).mul ih (noncommProd_commute _ _ _ _ fun j _ ↦ p.commute i j)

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

/-- Within each nonempty subfamily at least one test is far enough
from the symmetry to have this small commutator. -/
def Decays (U : Matrix n n ℂ) (I : Finset ι) : Prop :=
  ∀ J ⊆ I, J.Nonempty → ∃ j ∈ J, ‖p.P j * U - U * p.P j‖ ≤ (1 / 4 : ℝ) ^ J.card / 64

variable {p} in
theorem Decays.mono (h : p.Decays U I) (hs : S ⊆ I) : p.Decays U S :=
  fun J hj ↦ h J (hj.trans hs)

end Tests

end ManyBody.Crossing

end
