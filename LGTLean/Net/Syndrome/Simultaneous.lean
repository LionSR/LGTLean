/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Syndrome.Trace
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Simultaneous outcomes of commuting orthogonal projections

Let `P q`, for `q` in an index type `ι`, be pairwise commuting orthogonal projections on the
finite dimensional space `ℂⁿ`. Each `P q` is a yes or no test, here called a check: a vector `v`
passes it if `P q v = v` and fails it if `P q v = 0`. For finitely many checks there is an
orthonormal basis of vectors each of which passes or fails every check. Attached to a basis vector
is the finite set of the checks that it fails, its syndrome.

The basis is kept as the set of columns `ket U i` of a matrix with `U Uᴴ = 1`, indexed by the same
type `n` as the coordinates.

## Main definitions

* `ManyBody.Syndrome.Checks`: a family of pairwise commuting orthogonal projections.
* `ManyBody.Syndrome.Outcomes`: a common eigenbasis, with the set `bad i` of the checks failed by
  the `i`-th vector.

## Main results

* `ManyBody.Syndrome.Checks.outcomes`: for a finite family of checks such a basis exists. The
  matrices of the projections are diagonalized by one unitary, and an eigenvector of a projection
  that is not mapped to zero is fixed.
-/

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Syndrome

variable {n ι J : Type*} [Fintype n] [DecidableEq n]
  {U A ρ : Matrix n n ℂ} {v : EuclideanSpace ℂ n} {S : Set ℝ} {a : ℝ}

local notation "ℋ" => EuclideanSpace ℂ n

variable {P : ι → Module.End ℂ (EuclideanSpace ℂ n)} {q : ι} {R : Finset ι}

/-- A family of pairwise commuting orthogonal projections on `ℂⁿ`. The projection `P q` is
regarded as a test, passed by the vectors that it fixes and failed by the vectors that it maps to
zero. -/
structure Checks (P : ι → Module.End ℂ (EuclideanSpace ℂ n)) : Prop where
  /-- Every `P q` is an orthogonal projection. -/
  projection : ∀ q, (P q).IsSymmetricProjection
  /-- The projections commute. -/
  commute : ∀ i j, Commute (P i) (P j)

/-- A basis of common eigenvectors of the operators `P q`, given by the columns of a matrix `U`
with `U Uᴴ = 1`, such that each `P q` either fixes the `i`-th column or maps it to zero. -/
structure Outcomes (P : ι → Module.End ℂ (EuclideanSpace ℂ n)) where
  /-- The matrix whose columns are the basis vectors. -/
  U : Matrix n n ℂ
  /-- The matrix `U` is unitary. -/
  unit : U * Uᴴ = 1
  /-- The checks failed by the `i`-th column. -/
  bad : n → Finset ι
  /-- The checks in `bad i` map the `i`-th column to zero. -/
  fails : ∀ i q, q ∈ bad i → P q (ket U i) = 0
  /-- The other checks fix the `i`-th column. -/
  passes : ∀ i q, q ∉ bad i → P q (ket U i) = ket U i

omit [Fintype n] [DecidableEq n] in
/-- If `Q` is idempotent, `Q v = c v` and `Q v ≠ 0`, then `Q v = v`. -/
theorem fixed {Q : Module.End ℂ ℋ} {c : ℂ} (hq : IsIdempotentElem Q)
    (h : Q v = c • v) (hv : Q v ≠ 0) : Q v = v := by
  have hc : c ≠ 0 := fun he ↦ hv (by rw [h, he, zero_smul])
  have he := LinearMap.congr_fun (show Q * Q = Q from hq) v
  change Q (Q v) = Q v at he
  apply smul_right_injective ℋ hc
  change c • Q v = c • v
  rw [← map_smul, ← h, he]

/-- Finitely many pairwise commuting orthogonal projections on `ℂⁿ` have an orthonormal basis of
common eigenvectors, each of which is fixed or mapped to zero by every projection. -/
theorem Checks.outcomes [Finite ι] (h : Checks P) : Nonempty (Outcomes P) := by
  classical
  let := Fintype.ofFinite ι
  let A := fun q ↦ toEuclideanLin.symm (P q)
  have hp (q : ι) : IsStarProjection (A q) := by
    rw [← isSymmetricProjection_toEuclideanLin_iff]
    simpa only [A, LinearEquiv.apply_symm_apply] using h.projection q
  have hc (i j : ι) : Commute (A i) (A j) := by
    apply toEuclideanLin.injective
    apply LinearMap.ext
    intro v
    simp only [toEuclideanLin_mul_apply, A, LinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun (h.commute i j).eq v
  obtain ⟨U, c, hu, hu', he⟩ :=
    exists_unitary_diagonal_of_pairwise_commute A (fun q ↦ (hp q).isSelfAdjoint) hc
  refine ⟨U, hu', fun i ↦ univ.filter fun q ↦ P q (ket U i) = 0,
    fun i q h ↦ (mem_filter.1 h).2, ?_⟩
  intro i q hi
  have hv : P q (ket U i) ≠ 0 := fun he ↦ hi (mem_filter.2 ⟨mem_univ _, he⟩)
  refine fixed (h.projection q).isIdempotentElem (c := (c q i : ℂ)) ?_ hv
  have hh := of_diagonal hu (fun j ↦ (c q j : ℂ)) i
  rw [← he q] at hh
  simpa only [A, LinearEquiv.apply_symm_apply] using hh

end ManyBody.Syndrome

end
