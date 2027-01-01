/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Blocks

/-!
# Extending physical observables to a local environment

Observation on the physical system acts separately on each slice.
The extension is a unital star algebra homomorphism, hence contractive.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix ManyBody.Visibility.Dilation
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.ThreeRegions

variable {T R Z J : Type} [Fintype T] [Fintype R] [Fintype Z] [Fintype J]
  [DecidableEq T] [DecidableEq R] [DecidableEq Z] [DecidableEq J]
  {X : Matrix Z J ℂ} {e : T × R ≃ Z} {O : Matrix T T ℂ} {z : EuclideanSpace ℂ Z}

open scoped Kronecker

/-- Adjoin an idle factor on the right. -/
def idle (T R : Type) [Fintype T] [Fintype R] [DecidableEq T] [DecidableEq R] :
    Matrix T T ℂ →⋆ₐ[ℂ] Matrix (T × R) (T × R) ℂ where
  toFun A := A ⊗ₖ (1 : Matrix R R ℂ)
  map_zero' := zero_kronecker _
  map_add' A B := add_kronecker A B _
  map_one' := one_kronecker_one
  map_mul' A B := by rw [← mul_kronecker_mul, Matrix.one_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_kronecker, one_kronecker_one]
  map_star' A := by
    rw [star_eq_conjTranspose, star_eq_conjTranspose,
      conjTranspose_kronecker, conjTranspose_one]

/-- Distribute the idle environment according to a chosen equivalence. -/
def extend (e : T × R ≃ Z) : Matrix T T ℂ →⋆ₐ[ℂ] Matrix Z Z ℂ :=
  (reindexStarAlgEquiv ℂ ℂ e).toStarAlgHom.comp (idle T R)

theorem extend_apply (e : T × R ≃ Z) (O : Matrix T T ℂ) (i j : Z) :
    extend e O i j = if (e.symm i).2 = (e.symm j).2 then
      O (e.symm i).1 (e.symm j).1 else 0 := by
  change O _ _ * (1 : Matrix R R ℂ) (e.symm i).2 (e.symm j).2 = _
  rw [Matrix.one_apply]
  split <;> simp

theorem slice_extend (e : T × R ≃ Z) (O : Matrix T T ℂ) (z : EuclideanSpace ℂ Z) (r : R) :
    slice e (toEuclideanLin (extend e O) z) r = toEuclideanLin O (slice e z r) := by
  ext i
  change ∑ j, extend e O (e (i, r)) j * z j = ∑ j, O i j * z (e (j, r))
  rw [split_sum e]
  simp [extend_apply, ite_mul]

omit [Fintype T] [Fintype R] [Fintype Z] [DecidableEq T] [DecidableEq R] [DecidableEq Z] in
theorem slice_inj {u v : EuclideanSpace ℂ Z} (e : T × R ≃ Z)
    (h : ∀ r, slice e u r = slice e v r) : u = v := by
  ext i
  obtain ⟨⟨j, r⟩, rfl⟩ := e.surjective i
  exact congrArg (fun x : EuclideanSpace ℂ T ↦ x j) (h r)

end ManyBody.ThreeRegions

end
