/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Column sums of an operator in a basis

For a basis `b` of a complex vector space, of any size, the **coefficient norm** of a vector is the
sum `Σ_k |x_k|` of the absolute values of its coefficients (`ManyBody.coeffNorm`). An operator `A`
is **column bounded** by `C` if `Σ_k |(A x)_k| ≤ C Σ_k |x_k|` for all `x`
(`ManyBody.IsColumnBounded`), equivalently if every column of its matrix has absolute sum at most
`C` (`ManyBody.IsColumnBounded.of_basis`, `ManyBody.IsColumnBounded.sum_norm_repr_le`). The bounds
are multiplicative and additive, and need no finiteness of the space.

This file mentions no gauge theory and belongs in QICLean; it is stated here until its interface
is settled by the bounds on Wilson loops (`LGTLean/Gauge/WilsonColumnSum.lean`).

## Main definitions

* `ManyBody.coeffNorm` — the sum of the absolute values of the coefficients of a vector.
* `ManyBody.IsColumnBounded` — operators whose column sums are bounded.
-/

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis κ ℂ M)

/-- **The coefficient norm** `Σ_k |x_k|` of a vector in a basis. -/
def coeffNorm (x : M) : ℝ :=
  (b.repr x).sum fun _ c ↦ ‖c‖

/-- The coefficient norm is the sum over any finite set that contains the support. -/
theorem coeffNorm_eq_sum {x : M} {s : Finset κ} (h : (b.repr x).support ⊆ s) :
    coeffNorm b x = ∑ k ∈ s, ‖b.repr x k‖ :=
  Finsupp.sum_of_support_subset _ h _ fun _ _ ↦ norm_zero

/-- Every finite sum of absolute values of coefficients is at most the coefficient norm. -/
theorem sum_norm_repr_le (x : M) (s : Finset κ) : ∑ k ∈ s, ‖b.repr x k‖ ≤ coeffNorm b x := by
  classical
  rw [coeffNorm_eq_sum b (Finset.subset_union_left (s₂ := s))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    fun _ _ _ ↦ norm_nonneg _

theorem coeffNorm_nonneg (x : M) : 0 ≤ coeffNorm b x :=
  (sum_norm_repr_le b x ∅).trans' (by simp)

@[simp]
theorem coeffNorm_zero : coeffNorm b 0 = 0 := by
  simp [coeffNorm]

theorem coeffNorm_add_le (x y : M) : coeffNorm b (x + y) ≤ coeffNorm b x + coeffNorm b y := by
  rw [coeffNorm_eq_sum b subset_rfl]
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
    ((Finset.sum_add_distrib (s := (b.repr (x + y)).support)).le.trans
      (add_le_add (sum_norm_repr_le b x _) (sum_norm_repr_le b y _)))
  rw [map_add, Finsupp.add_apply]
  exact norm_add_le _ _

theorem coeffNorm_smul (c : ℂ) (x : M) : coeffNorm b (c • x) = ‖c‖ * coeffNorm b x := by
  rw [coeffNorm_eq_sum b (s := (b.repr x).support)
    (by rw [map_smul]; exact Finsupp.support_smul), coeffNorm_eq_sum b subset_rfl,
    Finset.mul_sum]
  simp

theorem coeffNorm_sum_le {ι : Type*} (s : Finset ι) (x : ι → M) :
    coeffNorm b (∑ i ∈ s, x i) ≤ ∑ i ∈ s, coeffNorm b (x i) :=
  Finset.le_sum_of_subadditive _ (coeffNorm_zero b).le (coeffNorm_add_le b) s x

@[simp]
theorem coeffNorm_self (k : κ) : coeffNorm b (b k) = 1 := by
  simp [coeffNorm, Finsupp.sum_single_index]

/-- **Column-bounded operators**: `Σ_k |(A x)_k| ≤ C Σ_k |x_k|`. -/
def IsColumnBounded (A : Module.End ℂ M) (C : ℝ) : Prop :=
  ∀ x, coeffNorm b (A x) ≤ C * coeffNorm b x

namespace IsColumnBounded

variable {b} {A B : Module.End ℂ M} {C C' : ℝ}

/-- **The columns decide**: an operator is column bounded by `C` if the images of the basis
vectors have coefficient norm at most `C`. -/
theorem of_basis (h : ∀ k, coeffNorm b (A (b k)) ≤ C) : IsColumnBounded b A C := fun x ↦ by
  conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum]
  refine (coeffNorm_sum_le b _ _).trans ?_
  rw [coeffNorm_eq_sum b (x := x) subset_rfl, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [map_smul, coeffNorm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h k) (norm_nonneg _)

theorem coeffNorm_le (h : IsColumnBounded b A C) (k : κ) : coeffNorm b (A (b k)) ≤ C := by
  simpa using h (b k)

/-- The absolute sum of every column of the matrix of `A`, over any finite set of rows, is at most
`C`. -/
theorem sum_norm_repr_le (h : IsColumnBounded b A C) (k : κ) (s : Finset κ) :
    ∑ i ∈ s, ‖b.repr (A (b k)) i‖ ≤ C :=
  (ManyBody.sum_norm_repr_le b _ s).trans (h.coeffNorm_le k)

theorem mono (h : IsColumnBounded b A C) (hC : C ≤ C') : IsColumnBounded b A C' := fun x ↦
  (h x).trans (mul_le_mul_of_nonneg_right hC (coeffNorm_nonneg b x))

variable (b) in
theorem one : IsColumnBounded b 1 1 := fun x ↦ by simp

variable (b) in
theorem zero : IsColumnBounded b 0 0 := fun x ↦ by simp

theorem add (hA : IsColumnBounded b A C) (hB : IsColumnBounded b B C') :
    IsColumnBounded b (A + B) (C + C') := fun x ↦
  (coeffNorm_add_le b _ _).trans ((add_le_add (hA x) (hB x)).trans_eq (add_mul _ _ _).symm)

theorem smul (hA : IsColumnBounded b A C) (c : ℂ) : IsColumnBounded b (c • A) (‖c‖ * C) :=
  fun x ↦ by
    rw [LinearMap.smul_apply, coeffNorm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA x) (norm_nonneg _)

/-- Column bounds are multiplicative. -/
theorem mul (hA : IsColumnBounded b A C) (hB : IsColumnBounded b B C') (hC : 0 ≤ C) :
    IsColumnBounded b (A * B) (C * C') := fun x ↦
  (hA (B x)).trans ((mul_le_mul_of_nonneg_left (hB x) hC).trans_eq (mul_assoc _ _ _).symm)

theorem sum {ι : Type*} (s : Finset ι) {A : ι → Module.End ℂ M} {C : ι → ℝ}
    (h : ∀ i ∈ s, IsColumnBounded b (A i) (C i)) :
    IsColumnBounded b (∑ i ∈ s, A i) (∑ i ∈ s, C i) := fun x ↦ by
  rw [LinearMap.sum_apply, Finset.sum_mul]
  exact (coeffNorm_sum_le b _ _).trans (Finset.sum_le_sum fun i hi ↦ h i hi x)

end IsColumnBounded

end ManyBody

end
