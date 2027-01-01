/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Syndrome.Simultaneous

/-!
# Subspaces satisfying selected checks

No requirement is made on the checks outside the selected set.
The event is the disjointness of that set and the observed defects.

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

/-- Satisfy the specified checks. -/
def clean (P : ι → Module.End ℂ ℋ) (R : Finset ι) : Submodule ℂ ℋ :=
  ⨅ q ∈ R, LinearMap.ker (P q - 1)

omit [Fintype n] [DecidableEq n] in
theorem mem_clean : v ∈ clean P R ↔ ∀ q ∈ R, P q v = v := by
  simp [clean, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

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
