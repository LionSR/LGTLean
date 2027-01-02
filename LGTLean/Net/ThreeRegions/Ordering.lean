/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Remote

/-!
# The commutator of an operator with a product of distant projections

Let `D i`, `i ∈ I`, be regions, `a` a configuration, and `Π_R` the projection onto the
configurations agreeing with `a` on `⋃ i ∈ R, D i`. Let `A` satisfy `Remote D a i ε A`: in every
nonempty finite set `H` not containing `i` there is a `j` with `‖[Π_j, A]‖ ≤ ε 4^(-|H|)`, where
`ε ≥ 0`. Suppose that `i ∉ R` and, for some `ρ ≥ 1/2`, that `‖Π_H z‖ ≤ ρ ^ |H|` for all `H ⊆ R`
(`ManyBody.ThreeRegions.Passed`). Then

    ‖[Π_R, A] z‖ ≤ ε ρ ^ |R|,

so the error is small relative to the bound on `‖Π_R z‖`, although `‖[Π_j, A]‖` is an absolute
quantity.

The proof removes the projections one at a time. For commuting `P`, `Q` with `‖Q‖ ≤ 1`,
`‖[P Q, A] x‖ ≤ ‖[P, A]‖ ‖x‖ + ‖[Q, A] P x‖`. Take for `P` the projection with the smallest
commutator in the remaining set; it stays on the vector in the second term, which the induction
hypothesis treats with a larger set of projections already applied. The factors `4^(-k) ρ^(-k)`
are at most `2^(-k)` and sum to less than one.

## Main definitions

* `ManyBody.ThreeRegions.error`: the norm `‖[P, A] x‖`.

## Main results

* `ManyBody.ThreeRegions.Remote.ordered`: the estimate with some projections already applied.
* `ManyBody.ThreeRegions.Remote.bound`: the displayed estimate.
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

variable {I : Type*} {D : I → Finset V} {i : I} {R H : Finset I} {ρ : ℝ}

/-- The norm `‖(P A - A P) x‖` of the commutator applied to the vector `x`. -/
def error {n : Type*} [Fintype n] [DecidableEq n] (P A : Matrix n n ℂ)
    (x : EuclideanSpace ℂ n) := ‖toEuclideanLin (P * A - A * P) x‖

/-- For commuting `P`, `Q` with `‖Q‖ ≤ 1`, `‖[P Q, A] x‖ ≤ ‖[P, A]‖ ‖x‖ + ‖[Q, A] P x‖`. -/
theorem error_mul {n : Type*} [Fintype n] [DecidableEq n] {P Q : Matrix n n ℂ}
    (hQ : ‖Q‖ ≤ 1) (h : Commute P Q) (A : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    error (P * Q) A x ≤
      ‖P * A - A * P‖ * ‖x‖ + error Q A (toEuclideanLin P x) := by
  have he' : P * Q * A - A * (P * Q) = Q * (P * A - A * P) + (Q * A - A * Q) * P := by
    rw [h.eq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  unfold error
  rw [he', map_add, LinearMap.add_apply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  exact (norm_add_le _ _).trans (add_le_add_left (((apply_le hQ _).trans_eq (one_mul _)).trans
    (l2_opNorm_mulVec _ _)) _)

variable [DecidableEq I]

/-- Let `R`, `H` be disjoint sets of indices with `i ∉ R`, let `A` satisfy `Remote D a i ε A`, let
`0 ≤ ε` and `1/2 ≤ ρ`, and suppose `‖Π_T z‖ ≤ ρ ^ |T|` for all `T ⊆ R ∪ H`. Then
`‖[Π_R, A] Π_H z‖ ≤ ε (1 - 2^(-|R|)) ρ ^ (|R| + |H|)`. -/
theorem Remote.ordered (hd : Remote D a i ε A) (hε : 0 ≤ ε) (hρ : 1 / 2 ≤ ρ)
    (hi : i ∉ R) (hdis : Disjoint R H) (hp : Passed D a z ρ (R ∪ H)) :
    error (pin a (R.biUnion D)) A (toEuclideanLin (pin a (H.biUnion D)) z) ≤
      ε * (1 - (1 / 2 : ℝ) ^ R.card) * ρ ^ (R.card + H.card) := by
  induction R using Finset.strongInductionOn generalizing H with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl | hr
    · simp [pin_empty, error]
    obtain ⟨j, hj, he⟩ := hd R hi hr
    let T := R.erase j
    have hh : j ∉ H := disjoint_left.1 hdis hj
    have ht : T ∪ insert j H = R ∪ H := by ext; simp [T]; grind
    have ht' : R = insert j T := (insert_erase hj).symm
    have h1 : Disjoint T (insert j H) := by
      refine disjoint_left.2 fun k hk hk' ↦ ?_
      exact (mem_insert.1 hk').elim (mem_erase.1 hk).1 (disjoint_left.1 hdis (mem_erase.1 hk).2)
    have h2 := ih T (erase_ssubset hj) (fun h ↦ hi (mem_of_mem_erase h))
      h1 (ht.symm ▸ hp)
    rw [tested_insert, toEuclideanLin_mul_apply, card_insert_of_notMem hh] at h2
    have hc : Commute (pin a (D j)) (pin a (T.biUnion D)) := by
      rw [Commute, SemiconjBy, ← pin_union, ← pin_union, union_comm]
    have h3 := hp H subset_union_right
    have cn : T.card + 1 = R.card := card_erase_add_one hj
    have h4 := (mul_le_mul he h3 (norm_nonneg _) (by positivity)).trans
      (scale_error hε hρ)
    rw [show pin a (R.biUnion D) = _ from congrArg (fun U ↦ pin a (U.biUnion D)) ht',
      tested_insert]
    refine (error_mul (projection ..).norm_le hc A _).trans ((add_le_add h4 h2).trans_eq ?_)
    rw [← cn, pow_succ, show T.card + (H.card + 1) = T.card + 1 + H.card by omega]
    ring


omit [DecidableEq I] in
/-- Let `A` satisfy `Remote D a i ε A`, let `i ∉ R`, `0 ≤ ε` and `1/2 ≤ ρ`, and suppose
`‖Π_T z‖ ≤ ρ ^ |T|` for all `T ⊆ R`. Then `‖[Π_R, A] z‖ ≤ ε ρ ^ |R|`. -/
theorem Remote.bound (hd : Remote D a i ε A) (hε : 0 ≤ ε) (hρ : 1 / 2 ≤ ρ)
    (hi : i ∉ R) (hp : Passed D a z ρ R) :
    error (pin a (R.biUnion D)) A z ≤ ε * ρ ^ R.card := by
  classical
  have h := hd.ordered (z := z) hε hρ hi (disjoint_empty_right _) (by simpa using hp)
  have he : toEuclideanLin (1 : Matrix 𝓧 𝓧 ℂ) z = z := WithLp.ofLp_injective 2 (one_mulVec _)
  rw [biUnion_empty, pin_empty, he, card_empty, add_zero] at h
  have hu : 0 ≤ ρ := by linarith
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hε
    (sub_le_self _ (by positivity))) (by positivity))

end ManyBody.ThreeRegions

end
