/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Syndrome.Projection

/-!
# Energy as the number of violations

Recover the mean and every spectral cutoff of the actual linear
operator. This avoids any assumption of a diagonal input.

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

open LGT

variable [Fintype ι] {H : Module.End ℂ (EuclideanSpace ℂ n)}

/-- Unit penalty per failed check. -/
def count (P : ι → Module.End ℂ ℋ) := ∑ q, (1 - P q)

omit [DecidableEq n] in
theorem Checks.symmetric (h : Checks P) : (count P).IsSymmetric :=
  LinearMap.isSymmetric_sum _ fun q _ ↦ LinearMap.IsSymmetric.id.sub (h.projection q).isSymmetric

theorem Outcomes.eigen (y : Outcomes P) (i : n) :
    count P (ket y.U i) = (((y.bad i).card : ℝ) : ℂ) • ket y.U i := by
  classical
  have ht (q : ι) : (1 - P q) (ket y.U i) =
      if q ∈ y.bad i then ket y.U i else 0 := by
    rw [LinearMap.sub_apply, one_apply_eq_self]
    split
    · rename_i hi
      rw [y.fails i q hi, sub_zero]
    rename_i hi
    rw [y.passes i q hi, sub_self]
  simp only [count, LinearMap.sum_apply, ht, ← sum_filter]
  simp [Nat.cast_smul_eq_nsmul]

theorem Outcomes.mean (y : Outcomes P) (hh : H = count P) (ρ : Matrix n n ℂ) :
    (toEuclideanLin.symm H * ρ).trace.re =
      ∑ i, (y.bad i).card * prob y.U ρ i :=
  trace_eq y.unit ρ fun i ↦ by rw [LinearEquiv.apply_symm_apply, hh]; exact y.eigen i

theorem Outcomes.cutoff (h : Checks P) (y : Outcomes P) (hh : H = count P)
    (ρ : Matrix n n ℂ) (k : ℕ) :
    ((spectralSubspace H (Set.Iic (k : ℝ))).starProjectionMatrix * ρ).trace.re =
      ∑ i with (y.bad i).card ≤ k, prob y.U ρ i := by
  subst H
  simpa only [Set.mem_Iic, Nat.cast_le] using
    spectral y.unit ρ h.symmetric (y.eigen) (Set.Iic (k : ℝ))

end ManyBody.Syndrome

end
