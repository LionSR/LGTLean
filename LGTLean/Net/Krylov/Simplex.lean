/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Interpolation on the integer simplex

The number of lattice nodes of total weight at most `d` equals the dimension
of the polynomials of total degree at most `d`. Add a slack coordinate to make
the total weight exactly `d`. A product of falling factorials in the resulting
affine coordinates separates one node from all the others.

This general interpolation argument belongs in QICLean after the interface
for recovering local matrix entries from small sectors has settled.
-/

open MvPolynomial Finset
noncomputable section

namespace ManyBody.Simplex

/-- The lattice nodes of total weight at most `d`. -/
abbrev Node (ι : Type*) (d : ℕ) :=
  {m : ι →₀ ℕ // (m.sum fun _ e ↦ e) ≤ d}

variable {ι K : Type*} [Fintype ι] [Field K] {d : ℕ}

def nodeBasis (ι K : Type*) [Field K] (d : ℕ) :
    Module.Basis (Node ι d) K (restrictTotalDegree ι K d) :=
  basisRestrictSupport K {m : ι →₀ ℕ | (m.sum fun _ e ↦ e) ≤ d}

instance nodeFintype (ι : Type*) [Fintype ι] (d : ℕ) : Fintype (Node ι d) :=
  letI := Module.Finite.finite_basis (nodeBasis ι ℚ d)
  Fintype.ofFinite _

theorem sum_le (a : Node ι d) : ∑ i, a.val i ≤ d := by
  have h := a.property
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
  exact h

/-- The extra coordinate carries the unused part of the degree budget. -/
def weight (a : Node ι d) : Option ι → ℕ
  | some i => a.val i
  | none => d - ∑ i, a.val i

theorem sum_weight (a : Node ι d) : ∑ i, weight a i = d := by
  rw [Fintype.sum_option]
  exact Nat.sub_add_cancel (sum_le a)

theorem exists_weight_lt {a b : Node ι d} (hab : a ≠ b) :
    ∃ i, weight a i < weight b i := by
  by_contra! h
  have he : ∀ i, weight b i = weight a i := by
    intro i
    by_contra hne
    have ht := Finset.sum_lt_sum (fun j _ ↦ h j)
      ⟨i, mem_univ _, lt_of_le_of_ne (h i) hne⟩
    rw [sum_weight, sum_weight] at ht
    exact lt_irrefl _ ht
  exact hab (Subtype.ext (Finsupp.ext fun i ↦ (he (some i)).symm))

/-- Coordinates at an arbitrary translation `b` of the simplex. -/
def point (b : ι → K) (a : Node ι d) (i : ι) : K := b i + a.val i

def coord (b : ι → K) (d : ℕ) : Option ι → MvPolynomial ι K
  | some i => X i + C (-b i)
  | none => C (d : K) + C (-1 : K) * ∑ i, (X i + C (-b i))

theorem eval_coord (b : ι → K) (a : Node ι d) (i : Option ι) :
    eval (point b a) (coord b d i) = (weight a i : K) := by
  cases i with
  | some i => simp [coord, point, weight]
  | none =>
    rw [weight, Nat.cast_sub (sum_le a)]
    simp [coord, point, sub_eq_add_neg]

theorem totalDegree_coord (b : ι → K) (d : ℕ) (i : Option ι) :
    (coord b d i).totalDegree ≤ 1 := by
  have he (j : ι) : (X j + C (-b j)).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (by rw [totalDegree_C, totalDegree_X]; decide)
  cases i with
  | some i => exact he i
  | none =>
    refine (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; decide)
      ((totalDegree_mul _ _).trans ?_))
    rw [totalDegree_C, zero_add]
    exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ he j)

/-- A polynomial nonzero precisely at `a` among the nodes. -/
def cardinalPoly (b : ι → K) (a : Node ι d) : MvPolynomial ι K :=
  ∏ i : Option ι, ∏ j ∈ range (weight a i), (coord b d i + C (-(j : K)))

theorem totalDegree_cardinalPoly (b : ι → K) (a : Node ι d) :
    (cardinalPoly b a).totalDegree ≤ d := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (sum_weight a).le
  refine Finset.sum_le_sum fun i _ ↦ (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ ↦ 1) fun j _ ↦
    (totalDegree_add _ _).trans (max_le (totalDegree_coord b d i)
      (by rw [totalDegree_C]; decide))) ?_
  simp

theorem eval_cardinalPoly_of_ne (b : ι → K) {a c : Node ι d} (ha : a ≠ c) :
    eval (point b a) (cardinalPoly b c) = 0 := by
  obtain ⟨i, hi⟩ := exists_weight_lt ha
  rw [cardinalPoly, map_prod]
  apply Finset.prod_eq_zero (mem_univ i)
  rw [map_prod]
  apply Finset.prod_eq_zero (mem_range.mpr hi)
  rw [map_add, eval_coord, eval_C, add_neg_cancel]

theorem eval_cardinalPoly_ne_zero [CharZero K] (b : ι → K) (a : Node ι d) :
    eval (point b a) (cardinalPoly b a) ≠ 0 := by
  rw [cardinalPoly, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  rw [map_add, eval_coord, eval_C, ← sub_eq_add_neg]
  exact sub_ne_zero.mpr (by exact_mod_cast (mem_range.mp hj).ne')

end ManyBody.Simplex

end
