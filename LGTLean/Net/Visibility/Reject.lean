/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Distance
import QICLean.ManyBody.Sites.Support

/-!
# The projective test for a change of a basis configuration on given sites

Let `V` be a finite set of sites, and let the Hilbert space have the orthonormal basis
`Config X = ∏ v, X v` of configurations. Fix a configuration `a`. A configuration `x` is changed
on a set `S` of sites if `x i ≠ a i` for some `i ∈ S`. The matrix `reject a S` is the diagonal
projection onto the configurations changed on `S`: the test with outcome "changed" looks only at
the sites in `S`. For a vector `v` its weight is

    loss a S v = ∑ ‖v x‖ ^ 2,   over the configurations x changed on S,

which equals `Re ⟪v, reject a S v⟫`.

The projection is supported on `S` (it lies in `supportedOperators X S`), has norm at most one,
and its weight satisfies `loss a S v + ‖v a‖ ^ 2 ≤ ‖v‖ ^ 2`, because `a` itself is not changed.

## Main definitions

* `ManyBody.Visibility.Changed`, `ManyBody.Visibility.reject`, `ManyBody.Visibility.loss`.

## Main results

* `ManyBody.Visibility.reject_mem`, `ManyBody.Visibility.reject_norm`: support and norm of the
  test.
* `ManyBody.Visibility.loss_eq`, `ManyBody.Visibility.loss_le`: the weight as an expectation, and
  its bound.
-/

open Finset Matrix ManyBody.SpectralFlow
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {S K : Finset V}
  {W : Submodule ℂ (EuclideanSpace ℂ (Config X))}
  {U O : Matrix (Config X) (Config X) ℂ} {a : Config X}
  {v w : EuclideanSpace ℂ (Config X)} {m d : ℕ} {ε : ℝ}

local notation "𝒳" => Config X
local notation "ℋ" => EuclideanSpace ℂ (Config X)

/-- The configuration `x` differs from `a` at some site of `S`. -/
def Changed (a : 𝒳) (S : Finset V) (x : 𝒳) : Prop :=
  ∃ i ∈ S, x i ≠ a i

open scoped Classical in
/-- The diagonal projection onto the configurations that differ from `a` at some site of `S`. -/
def reject (a : 𝒳) (S : Finset V) : Matrix 𝒳 𝒳 ℂ :=
  diagonal fun x ↦ if Changed a S x then 1 else 0

/-- The projection `reject a S` acts only on the sites in `S`. -/
theorem reject_mem (a : 𝒳) (S : Finset V) : reject a S ∈ supportedOperators X S := by
  classical
  refine diagonal_mem_supportedOperators fun x y h ↦ ?_
  apply if_congr _ rfl rfl
  unfold Changed
  exact exists_congr fun i ↦ and_congr_right fun hi ↦ by rw [h i hi]

/-- The projection `reject a S` has operator norm at most one. -/
theorem reject_norm (a : 𝒳) (S : Finset V) : ‖reject a S‖ ≤ 1 := by
  have hp : IsStarProjection (reject a S) := by
    constructor
    · rw [IsIdempotentElem, reject, diagonal_mul_diagonal]
      congr 1
      funext x
      split <;> simp
    · rw [IsSelfAdjoint, star_eq_conjTranspose, reject, diagonal_conjTranspose]
      congr 1
      funext x
      by_cases h : Changed a S x <;> simp [h]
  exact hp.norm_le

open scoped Classical in
/-- The sum of `‖v x‖ ^ 2` over the configurations `x` that differ from `a` at some site of `S`. -/
def loss (a : 𝒳) (S : Finset V) (v : ℋ) : ℝ :=
  ∑ x, if Changed a S x then ‖v x‖ ^ 2 else 0

/-- The weight `loss a S v` is the expectation `Re ⟪v, reject a S v⟫` of the test. -/
theorem loss_eq (a : 𝒳) (S : Finset V) (v : ℋ) :
    loss a S v = (⟪v, toEuclideanLin (reject a S) v⟫_ℂ).re := by
  classical
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  change _ = (((reject a S *ᵥ v.ofLp) x) * star (v x)).re
  rw [reject, mulVec_diagonal]
  split
  · simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]
  simp

omit [∀ v, DecidableEq (X v)] in
/-- The weight of the configurations changed on `S` and the weight of `a` itself add up to at most
`‖v‖ ^ 2`. -/
theorem loss_le (a : 𝒳) (S : Finset V) (v : ℋ) : loss a S v + ‖v a‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  classical
  rw [EuclideanSpace.norm_sq_eq, loss, ← sum_ite_eq' univ a (fun x ↦ ‖v x‖ ^ 2)
    |>.trans (ite_eq_left (mem_univ _)), ← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  by_cases h : x = a
  · subst x
    simp [Changed]
  simp only [ite_eq_right h, add_zero]
  split <;> simp

end ManyBody.Visibility

end
