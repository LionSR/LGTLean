/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.BasisPin

/-!
# The projection onto one configuration of a region

Let `V` be a finite set of sites with a finite alphabet `X v` at each site `v`. A configuration is
a function `x : Config X` with `x v : X v`, and the Hilbert space is
`EuclideanSpace ℂ (Config X)`, with the configurations as orthonormal basis. Fix a configuration
`a`. For a region `K ⊆ V` the projection `Π_K = pin a K` is diagonal in this basis and keeps the
configurations that agree with `a` on `K`:

    (Π_K z)(x) = z(x) if x = a on K, and 0 otherwise.

It acts on the sites of `K` only. This file proves the elementary properties used in the other
files of this directory: `Π_(S ∪ T) = Π_S Π_T`, `‖Π_K z‖ ≤ ‖Π_S z‖` for `S ⊆ K`, the coordinate
bound `|z(a)| ≤ ‖Π_K z‖`, and the inclusion–exclusion inequality

    ‖Π_S z‖² + ‖Π_T z‖² ≤ ‖Π_(S ∪ T) z‖² + ‖z‖².

The last one holds for each basis vector separately: a configuration agreeing with `a` on `S` and
on `T` agrees with it on the union. No vector is normalized.

## Main definitions

* `ManyBody.ThreeRegions.matchOn`: a configuration agrees with `a` on `K`.
* `ManyBody.ThreeRegions.pin`: the projection `Π_K`.

## Main results

* `ManyBody.ThreeRegions.pin_union`, `ManyBody.ThreeRegions.pin_mono`,
  `ManyBody.ThreeRegions.coordinate`, `ManyBody.ThreeRegions.pin_two`.
-/

open Finset Matrix ManyBody.SpectralFlow ManyBody.Crossing
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.ThreeRegions

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {K S T M N : Finset V}
  {a : Config X} {A A' B C : Matrix (Config X) (Config X) ℂ}
  {z y : EuclideanSpace ℂ (Config X)} {s ε : ℝ}

local notation "𝓧" => Config X
local notation "ℋ" => EuclideanSpace ℂ (Config X)

/-- The configurations `x` and `a` agree at every site of `K`. -/
abbrev matchOn (a : 𝓧) (K : Finset V) (x : 𝓧) := (fun i : K ↦ x i) = fun i : K ↦ a i

/-- The projection `Π_K` onto the span of the basis vectors whose configuration agrees with `a` on
the region `K`. -/
def pin (a : 𝓧) (K : Finset V) := basisPin (X := X) (D := K) fun i ↦ a i

/-- `Π_K` is an orthogonal projection. -/
theorem projection (a : 𝓧) (K : Finset V) : IsStarProjection (pin a K) :=
  (basisPin_isPin _).proj

/-- `Π_K` acts on the sites of `K` only. -/
theorem pin_mem (a : 𝓧) (K : Finset V) : pin a K ∈ supportedOperators X K :=
  (basisPin_isPin _).mem

omit [Fintype V] [DecidableEq V] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
/-- Agreement on `K`, stated site by site. -/
theorem match_iff {x : 𝓧} : matchOn a K x ↔ ∀ i ∈ K, x i = a i :=
  ⟨fun h i hi ↦ congrFun h ⟨i, hi⟩, fun h ↦ funext fun i ↦ h i i.property⟩

omit [DecidableEq V] [∀ i, Fintype (X i)] in
/-- `Π_K` is the diagonal matrix of the indicator function of agreement with `a` on `K`. -/
theorem pin_diag (a : 𝓧) (K : Finset V) :
    pin a K = diagonal (fun x ↦ if matchOn a K x then 1 else 0) := rfl

omit [DecidableEq V] [∀ i, Fintype (X i)] in
theorem pin_empty (a : 𝓧) : pin a ∅ = 1 := by
  simp [pin_diag, match_iff, diagonal_one]

/-- `Π_(S ∪ T) = Π_S Π_T`; the regions may overlap. -/
theorem pin_union (a : 𝓧) (S T : Finset V) : pin a (S ∪ T) = pin a S * pin a T := by
  rw [pin_diag, pin_diag, pin_diag, diagonal_mul_diagonal]
  congr 1
  funext x
  have he : matchOn a (S ∪ T) x ↔ matchOn a S x ∧ matchOn a T x := by
    simp only [match_iff, mem_union]
    grind
  rw [if_congr he rfl rfl]
  split_ifs <;> simp
  all_goals grind

/-- `‖Π_K z‖ ≤ ‖z‖`. -/
theorem pin_contraction (a : 𝓧) (K : Finset V) (z : ℋ) :
    ‖toEuclideanLin (pin a K) z‖ ≤ ‖z‖ :=
  (l2_opNorm_mulVec _ _).trans ((mul_le_mul_of_nonneg_right (projection a K).norm_le
    (norm_nonneg _)).trans_eq (one_mul _))

/-- `‖Π_K z‖ ≤ ‖Π_S z‖` for `S ⊆ K`. -/
theorem pin_mono (h : S ⊆ K) (a : 𝓧) (z : ℋ) :
    ‖toEuclideanLin (pin a K) z‖ ≤ ‖toEuclideanLin (pin a S) z‖ := by
  have he := pin_union a K S
  rw [union_eq_left.2 h] at he
  rw [he, toEuclideanLin_mul_apply]
  exact pin_contraction ..

/-- The coordinate of `Π_K z` at `x` is `z x` if `x` agrees with `a` on `K`, and `0` otherwise. -/
theorem pin_entry (a : 𝓧) (K : Finset V) (z : ℋ) (x : 𝓧) :
    toEuclideanLin (pin a K) z x = if matchOn a K x then z x else 0 := by
  change (pin a K *ᵥ z.ofLp) x = _
  rw [pin_diag, mulVec_diagonal]
  split <;> simp

/-- The coordinate of `z` at the reference configuration satisfies `|z(a)| ≤ ‖Π_K z‖` for every
`K`. -/
theorem coordinate (a : 𝓧) (K : Finset V) (z : ℋ) :
    ‖z a‖ ≤ ‖toEuclideanLin (pin a K) z‖ := by
  have he : toEuclideanLin (pin a K) z a = z a := by rw [pin_entry, ite_eq_left rfl]
  rw [← he]
  exact PiLp.norm_apply_le ..

/-- `‖Π_S z‖² + ‖Π_T z‖² ≤ ‖Π_(S ∪ T) z‖² + ‖z‖²`, for arbitrary regions `S` and `T`. -/
theorem pin_two (a : 𝓧) (S T : Finset V) (z : ℋ) :
    ‖toEuclideanLin (pin a S) z‖ ^ 2 + ‖toEuclideanLin (pin a T) z‖ ^ 2 ≤
      ‖toEuclideanLin (pin a (S ∪ T)) z‖ ^ 2 + ‖z‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, ← sum_add_distrib, pin_entry]
  refine sum_le_sum fun x _ ↦ ?_
  have he : matchOn a (S ∪ T) x ↔ matchOn a S x ∧ matchOn a T x := by
    simp only [match_iff, mem_union]
    grind
  rw [if_congr he rfl rfl]
  split_ifs <;> simp
  grind

end ManyBody.ThreeRegions

end
