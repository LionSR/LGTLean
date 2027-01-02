/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Syndrome.Trace
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Simultaneous yes or no outcomes for commuting projectors

The outcomes are actual eigenvector equations. They can be used
both for counting defects and imposing selected checks.

These finite-system lemmas belong with measurement in QICLean once
the subspace and weight interfaces settle.
-/

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Syndrome

variable {n ι J : Type*} [Fintype n] [DecidableEq n]
  {U A ρ : Matrix n n ℂ} {v : EuclideanSpace ℂ n} {S : Set ℝ} {a : ℝ}

local notation "ℋ" => EuclideanSpace ℂ n

variable {P : ι → Module.End ℂ (EuclideanSpace ℂ n)} {q : ι} {R : Finset ι}

/-- Compatible local tests on a finite system. -/
structure Checks (P : ι → Module.End ℂ (EuclideanSpace ℂ n)) : Prop where
  projection : ∀ q, (P q).IsSymmetricProjection
  commute : ∀ i j, Commute (P i) (P j)

/-- Basis in which the checks are diagonal with entries zero and one.
The set `bad i` records the zero entries in column `i`. -/
structure Outcomes (P : ι → Module.End ℂ (EuclideanSpace ℂ n)) where
  U : Matrix n n ℂ
  unit : U * Uᴴ = 1
  bad : n → Finset ι
  fails : ∀ i q, q ∈ bad i → P q (ket U i) = 0
  passes : ∀ i q, q ∉ bad i → P q (ket U i) = ket U i

omit [Fintype n] [DecidableEq n] in
theorem fixed {Q : Module.End ℂ ℋ} {c : ℂ} (hq : IsIdempotentElem Q)
    (h : Q v = c • v) (hv : Q v ≠ 0) : Q v = v := by
  have hc : c ≠ 0 := fun he ↦ hv (by rw [h, he, zero_smul])
  have he := LinearMap.congr_fun (show Q * Q = Q from hq) v
  change Q (Q v) = Q v at he
  apply smul_right_injective ℋ hc
  change c • Q v = c • v
  rw [← map_smul, ← h, he]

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
