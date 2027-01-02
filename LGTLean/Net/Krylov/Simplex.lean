/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Polynomials separating the lattice points of a simplex

Let `ι` be a finite set and `d ∈ ℕ`. The points `a ∈ ℕ^ι` with `∑ i, a i ≤ d` are called nodes
(`Node ι d`). They are in bijection with the monomials of total degree at most `d`, so there are as
many nodes as the dimension of the space of polynomials of total degree at most `d`.

Over a field `K` and for a translation `b ∈ K^ι`, place the node `a` at the point `b + a`. With the
additional coordinate `d - ∑ i, a i`, the coordinates of a node are natural numbers with sum `d`
(`weight`). They are the values of affine functions `coord b d`, and the product of falling
factorials

  `cardinalPoly b a = ∏ i, ∏ j < weight a i, (coord i - j)`

has total degree at most `d`, vanishes at every other node and, in characteristic zero, is nonzero
at `a`.

## Main definitions

* `ManyBody.Simplex.Node`, `ManyBody.Simplex.point`: the nodes and their positions.
* `ManyBody.Simplex.cardinalPoly`: the polynomial of a node.

## Main results

* `ManyBody.Simplex.totalDegree_cardinalPoly`, `ManyBody.Simplex.eval_cardinalPoly_of_ne`,
  `ManyBody.Simplex.eval_cardinalPoly_ne_zero`.
-/

open MvPolynomial Finset
noncomputable section

namespace ManyBody.Simplex

/-- The exponents `m ∈ ℕ^ι` of total degree at most `d`, regarded as points of a simplex. -/
abbrev Node (ι : Type*) (d : ℕ) :=
  {m : ι →₀ ℕ // (m.sum fun _ e ↦ e) ≤ d}

variable {ι K : Type*} [Fintype ι] [Field K] {d : ℕ}

/-- The monomials of total degree at most `d` form a basis, indexed by the nodes, of the
polynomials of total degree at most `d`. -/
def nodeBasis (ι K : Type*) [Field K] (d : ℕ) :
    Module.Basis (Node ι d) K (restrictTotalDegree ι K d) :=
  basisRestrictSupport K {m : ι →₀ ℕ | (m.sum fun _ e ↦ e) ≤ d}

/-- There are finitely many nodes. -/
instance nodeFintype (ι : Type*) [Fintype ι] (d : ℕ) : Fintype (Node ι d) :=
  letI := Module.Finite.finite_basis (nodeBasis ι ℚ d)
  Fintype.ofFinite _

/-- The coordinates of a node have sum at most `d`. -/
theorem sum_le (a : Node ι d) : ∑ i, a.val i ≤ d := by
  have h := a.property
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
  exact h

/-- The coordinates of a node together with the additional coordinate `d - ∑ i, a i`. -/
def weight (a : Node ι d) : Option ι → ℕ
  | some i => a.val i
  | none => d - ∑ i, a.val i

/-- With the additional coordinate, the coordinates of a node have sum `d`. -/
theorem sum_weight (a : Node ι d) : ∑ i, weight a i = d := by
  rw [Fintype.sum_option]
  exact Nat.sub_add_cancel (sum_le a)

/-- Of two distinct nodes, each has a coordinate smaller than that of the other. -/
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

/-- The position `b + a` of the node `a` in the simplex translated by `b`. -/
def point (b : ι → K) (a : Node ι d) (i : ι) : K := b i + a.val i

/-- The affine polynomials whose values at `b + a` are the coordinates `weight a i` of the node
`a`. -/
def coord (b : ι → K) (d : ℕ) : Option ι → MvPolynomial ι K
  | some i => X i + C (-b i)
  | none => C (d : K) + C (-1 : K) * ∑ i, (X i + C (-b i))

/-- The value of `coord b d i` at the node `a` is `weight a i`. -/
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

/-- The product of the falling factorials of length `weight a i` in the affine coordinates. -/
def cardinalPoly (b : ι → K) (a : Node ι d) : MvPolynomial ι K :=
  ∏ i : Option ι, ∏ j ∈ range (weight a i), (coord b d i + C (-(j : K)))

/-- The polynomial of a node has total degree at most `d`. -/
theorem totalDegree_cardinalPoly (b : ι → K) (a : Node ι d) :
    (cardinalPoly b a).totalDegree ≤ d := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (sum_weight a).le
  refine Finset.sum_le_sum fun i _ ↦ (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ ↦ 1) fun j _ ↦
    (totalDegree_add _ _).trans (max_le (totalDegree_coord b d i)
      (by rw [totalDegree_C]; decide))) ?_
  simp

/-- The polynomial of a node vanishes at all other nodes. -/
theorem eval_cardinalPoly_of_ne (b : ι → K) {a c : Node ι d} (ha : a ≠ c) :
    eval (point b a) (cardinalPoly b c) = 0 := by
  obtain ⟨i, hi⟩ := exists_weight_lt ha
  rw [cardinalPoly, map_prod]
  apply Finset.prod_eq_zero (mem_univ i)
  rw [map_prod]
  apply Finset.prod_eq_zero (mem_range.mpr hi)
  rw [map_add, eval_coord, eval_C, add_neg_cancel]

/-- In characteristic zero the polynomial of a node is nonzero at that node. -/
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
