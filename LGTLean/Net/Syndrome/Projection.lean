/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Syndrome.Simultaneous

/-!
# The subspace on which selected checks are satisfied

Let `P q`, `q : ι`, be pairwise commuting orthogonal projections on `ℂⁿ` (`Checks P`). A vector
satisfies the check `q` if `P q v = v`. For a finite set `R` of checks, `clean P R` is the
subspace of the vectors that satisfy all checks in `R`; nothing is required of the other checks.

Let `a : Outcomes P` be an orthonormal basis of common eigenvectors, where `a.bad i` is the set of
the checks failed by the `i`-th vector and `prob a.U ρ i` is the probability of this vector in the
state `ρ`. The main result is

    Re tr (P_{clean P R} ρ) = ∑ prob a.U ρ i,   over the i with R ∩ a.bad i = ∅.

Indeed a basis vector that fails a check in `R` is orthogonal to `clean P R`.

## Main definitions

* `ManyBody.Syndrome.clean`: the common fixed space of the checks in `R`.

## Main results

* `ManyBody.Syndrome.Outcomes.clean_weight`: the formula above.
-/

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Syndrome

variable {n ι J : Type*} [Fintype n] [DecidableEq n]
  {U A ρ : Matrix n n ℂ} {v : EuclideanSpace ℂ n} {S : Set ℝ} {a : ℝ}

local notation "ℋ" => EuclideanSpace ℂ n

variable {P : ι → Module.End ℂ (EuclideanSpace ℂ n)} {q : ι} {R : Finset ι}

/-- The subspace of the vectors `v` with `P q v = v` for all `q ∈ R`. -/
def clean (P : ι → Module.End ℂ ℋ) (R : Finset ι) : Submodule ℂ ℋ :=
  ⨅ q ∈ R, LinearMap.ker (P q - 1)

omit [Fintype n] [DecidableEq n] in
/-- A vector lies in `clean P R` exactly when it is fixed by every `P q` with `q ∈ R`. -/
theorem mem_clean : v ∈ clean P R ↔ ∀ q ∈ R, P q v = v := by
  simp [clean, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

/-- The weight `Re tr (P_W ρ)` of the subspace `W = clean P R` is the sum of the probabilities of
the basis vectors that fail no check in `R`. -/
theorem Outcomes.clean_weight [DecidableEq ι] (h : Checks P) (a : Outcomes P)
    (ρ : Matrix n n ℂ) (R : Finset ι) :
    ((clean P R).starProjectionMatrix * ρ).trace.re =
      ∑ i with Disjoint R (a.bad i), prob a.U ρ i := by
  apply event a.unit ρ _ (fun i ↦ Disjoint R (a.bad i))
  · intro i hi
    exact mem_clean.2 fun q hq ↦ a.passes _ _ (disjoint_left.1 hi hq)
  intro i hi
  obtain ⟨q, hq, hv⟩ := not_disjoint_iff.1 hi
  refine (Submodule.mem_orthogonal' _ _).2 fun w hw ↦ ?_
  have he := (h.projection q).isSymmetric (ket a.U i) w
  rw [a.fails i q hv, inner_zero_left, mem_clean.1 hw q hq] at he
  exact he.symm

end ManyBody.Syndrome

end
