/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.Krylov.Simplex

/-!
# Lagrange interpolation on the lattice points of a simplex

Let `K` be a field of characteristic zero, `ι` a finite set, `d ∈ ℕ` and `b ∈ K^ι`. A polynomial
`P` in the variables `ι` of total degree at most `d` is determined by its values at the points
`b + a`, where `a` runs over the nodes: the `a ∈ ℕ^ι` with `∑ i, a i ≤ d` (`Node ι d`, with
positions `point b a`). Every set of values occurs. Explicitly,

  `P = ∑ a, P (b + a) / p_a (b + a) * p_a`,

with `p_a = cardinalPoly b a` the product of falling factorials that vanishes at all nodes other
than `a`.

## Main definitions

* `ManyBody.Simplex.interpolate`: the interpolating polynomial of given values.
* `ManyBody.Simplex.sample`: evaluation at the nodes, as a linear map.

## Main results

* `ManyBody.Simplex.sample_bijective`: existence and uniqueness of the interpolating polynomial.
* `ManyBody.Simplex.interpolate_eq`: the explicit formula.
-/

open MvPolynomial Finset
noncomputable section

namespace ManyBody.Simplex

variable {ι K : Type*} [Fintype ι] [Field K] {d : ℕ}

/-- The interpolating polynomial with values `f a` at the nodes `b + a`, a sum of normalized
`cardinalPoly b a`. -/
def interpolate (b : ι → K) (f : Node ι d → K) : MvPolynomial ι K :=
  ∑ a, C (f a / eval (point b a) (cardinalPoly b a)) * cardinalPoly b a

/-- The interpolating polynomial has total degree at most `d`. -/
theorem totalDegree_interpolate (b : ι → K) (f : Node ι d → K) :
    (interpolate b f).totalDegree ≤ d := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ ↦
    (totalDegree_mul _ _).trans ?_)
  rw [totalDegree_C, zero_add]
  exact totalDegree_cardinalPoly b a

/-- In characteristic zero the interpolating polynomial has the prescribed values at the nodes. -/
theorem eval_interpolate [CharZero K] (b : ι → K) (f : Node ι d → K) (a : Node ι d) :
    eval (point b a) (interpolate b f) = f a := by
  rw [interpolate, map_sum, Finset.sum_eq_single a]
  · rw [map_mul, eval_C, div_mul_cancel₀ _ (eval_cardinalPoly_ne_zero b a)]
  · intro c _ hne
    rw [map_mul, eval_cardinalPoly_of_ne b hne.symm, mul_zero]
  · simp

/-- Evaluation of polynomials of total degree at most `d` at the nodes `b + a`. -/
def sample (b : ι → K) (d : ℕ) :
    (restrictTotalDegree ι K d) →ₗ[K] (Node ι d → K) where
  toFun P a := eval (point b a) P.val
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' r P := by
    ext a
    change eval (point b a) (r • P.val) = r * eval (point b a) P.val
    rw [smul_eq_C_mul, map_mul, eval_C]

omit [Fintype ι] in
/-- In characteristic zero, a polynomial of total degree at most `d` is determined by its values at
the nodes, which can be prescribed. -/
theorem sample_bijective [Finite ι] [CharZero K] (b : ι → K) (d : ℕ) :
    Function.Bijective (sample b d) := by
  let _ := Fintype.ofFinite ι
  have he : Module.finrank K (restrictTotalDegree ι K d) =
      Module.finrank K (Node ι d → K) := by
    rw [Module.finrank_eq_card_basis (nodeBasis ι K d), Module.finrank_pi]
  have hs : Function.Surjective (sample b d) := fun f ↦
    ⟨⟨interpolate b f, (mem_restrictTotalDegree _ _ _).mpr (totalDegree_interpolate b f)⟩,
      funext (eval_interpolate b f)⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs, hs⟩

/-- **Interpolation in total degree `d`.** In characteristic zero, a polynomial of total degree at
most `d` equals the interpolating polynomial of its values at the nodes `b + a`. -/
theorem interpolate_eq [CharZero K] (b : ι → K) {P : MvPolynomial ι K}
    (hp : P.totalDegree ≤ d) :
    interpolate b (fun a : Node ι d ↦ eval (point b a) P) = P := by
  let f (a : Node ι d) := eval (point b a) P
  have he : (⟨interpolate b f, (mem_restrictTotalDegree _ _ _).mpr (totalDegree_interpolate b f)⟩ :
      restrictTotalDegree ι K d) = ⟨P, (mem_restrictTotalDegree _ _ _).mpr hp⟩ :=
    (sample_bijective b d).1 (funext (eval_interpolate b f))
  exact congrArg Subtype.val he

end ManyBody.Simplex

end
