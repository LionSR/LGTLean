/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Simplicity of an eigenvalue by counting dimensions

Let `T` be an endomorphism of a vector space `V` over a field and `W` a finite-dimensional
subspace, where `V` may be infinite-dimensional and `W` need not be invariant. Since eigenspaces at
distinct eigenvalues are independent,

  `∑ z ∈ S, dim (W ∩ ker (T - z)) ≤ dim W`

for every finite set `S` of scalars. Consequently, if `W ∩ ker (T - z)` is one-dimensional for the
elements `z` of `S` and `dim W ≤ |S| + 1`, it has dimension at most one for every `z`.

## Main results

* `ManyBody.InversePositive.sum_ranks`, `ManyBody.InversePositive.simple_of_count`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (T : Module.End K V) (W : Submodule K V) [FiniteDimensional K W]

/-- The dimensions of the eigenspaces of `T` in `W` at finitely many distinct scalars add up to at
most the dimension of `W`. -/
theorem sum_ranks (S : Finset K) :
    ∑ z ∈ S, Module.finrank K ↥(W ⊓ T.eigenspace z) ≤ Module.finrank K W := by
  classical
  let E := fun z ↦ W ⊓ T.eigenspace z
  have he : iSupIndep E := T.eigenspaces_iSupIndep.mono (fun _ ↦ inf_le_right)
  have hl (U : Finset K) : (⨆ z ∈ (U : Set K), E z) ≤ W :=
    iSup_le fun _ ↦ iSup_le fun _ ↦ inf_le_left
  suffices h : Module.finrank K ↥(⨆ z ∈ (S : Set K), E z) =
      ∑ z ∈ S, Module.finrank K ↥(E z) from h ▸ Submodule.finrank_mono (hl S)
  induction S using Finset.induction_on with
  | empty => rw [coe_empty, iSup_emptyset, finrank_bot, sum_empty]
  | @insert z S hz ih =>
    have : FiniteDimensional K (⨆ x ∈ (S : Set K), E x : Submodule K V) :=
      Submodule.finiteDimensional_of_le (hl S)
    have : FiniteDimensional K (E z) :=
      Submodule.finiteDimensional_of_le (show E z ≤ W from inf_le_left)
    have hd := he.disjoint_biSup (y := (S : Set K)) hz
    have hk := Submodule.finrank_sup_add_finrank_inf_eq (E z) (⨆ x ∈ (S : Set K), E x)
    rw [hd.eq_bot, finrank_bot, add_zero] at hk
    rw [coe_insert, _root_.iSup_insert, sum_insert hz, hk, ih]

/-- If the eigenspaces of `T` in `W` at the elements of `S` are one-dimensional and
`dim W ≤ |S| + 1`, every eigenspace of `T` in `W` has dimension at most one. -/
theorem simple_of_count (S : Finset K) (hS : ∀ z ∈ S, Module.finrank K ↥(W ⊓ T.eigenspace z) = 1)
    (hW : Module.finrank K W ≤ S.card + 1) (z : K) :
    Module.finrank K ↥(W ⊓ T.eigenspace z) ≤ 1 := by
  classical
  by_cases hz : z ∈ S
  · exact (hS z hz).le
  have h := sum_ranks T W (insert z S)
  rw [sum_insert hz, sum_congr rfl hS, sum_const, smul_eq_mul, mul_one] at h
  omega

end ManyBody.InversePositive

end
