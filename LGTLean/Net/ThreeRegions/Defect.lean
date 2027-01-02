/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Ordering

/-!
# The three-region inequality after earlier projections

Let `U₁`, `U₂` be unitaries and `Q` an orthogonal projection with `Q z = z`, `U₂ z = U₁ z` and
`Q U₁ z = 0` (`ManyBody.ThreeRegions.Paths`). Let them be within `2ε`, in operator norm, of
operators on regions `M`, `N`, `K` respectively, with `M ∩ N ∩ K = ∅`
(`ManyBody.ThreeRegions.Compatible`). If a further operator `T` is applied to `z`, the three
identities hold for `T z` up to the commutators of `T` with `U₁`, `U₂`, `Q` and `Q U₁` on `z`. When
these are at most `ε s` and `‖T z‖ ≤ s`, the three-region inequality gives

    ‖Π_K T z‖² ≤ (2/3 + 12ε) s²,

where `Π_K` is the projection onto the configurations agreeing with a fixed configuration `a` on
`K`.

For a family of regions `D i` and a finite set `R` of indices let `Π_R` be the projection onto
agreement with `a` on `D j` for all `j ∈ R`. Let `i ∉ R`, `K = D i` and `T = Π_R`, and suppose that
`0 ≤ ε`, `1/2 ≤ ρ`, `2/3 + 12ε ≤ ρ²`, that `‖Π_H z‖ ≤ ρ ^ |H|` for all `H ⊆ R`, and that each `A`
among `U₁`, `U₂`, `Q`, `Q U₁` satisfies `Remote D a i ε A`: every nonempty finite set `H` of indices
other than `i` contains a `j` with `‖[Π_j, A]‖ ≤ ε 4^(-|H|)`. Then
`ManyBody.ThreeRegions.Remote.bound` controls the commutators, and `‖Π_i Π_R z‖ ≤ ρ ^ (|R| + 1)`.

## Main results

* `ManyBody.ThreeRegions.conditioned`: the inequality for `T z`.
* `ManyBody.ThreeRegions.additional`: one more region costs one more factor `ρ`.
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

/-- `‖[A, B] z‖ = ‖A B z - B A z‖`. -/
theorem error_eq (A B : Matrix 𝓧 𝓧 ℂ) (z : ℋ) :
    error A B z = ‖toEuclideanLin A (toEuclideanLin B z) -
      toEuclideanLin B (toEuclideanLin A z)‖ := by
  rw [error, map_sub, LinearMap.sub_apply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]

/-- Let `p` be two unitaries and a projection with the three identities of `Paths.Valid` at `z`,
each within `2ε` of an operator on its region, the regions having no common site and `K` being the
region of the projection. Let `T` be any operator, the argument `Q` of the theorem, with `‖T z‖ ≤ s`
whose commutators with the four operators of `Paths.Controls`, applied to `z`, have norm at most
`ε s`. Then `‖Π_K T z‖² ≤ (2/3 + 12ε) s²`. -/
theorem conditioned (p : Paths 𝓧) (hv : p.Valid z)
    (hc : Compatible X p K (2 * ε)) (a : 𝓧) (Q : Matrix 𝓧 𝓧 ℂ)
    (hQ : p.Controls fun U ↦ error Q U z ≤ ε * s)
    (hs : ‖toEuclideanLin Q z‖ ≤ s) :
    ‖toEuclideanLin (pin a K) (toEuclideanLin Q z)‖ ^ 2 ≤
      (2 / 3 + 12 * ε) * s ^ 2 := by
  obtain ⟨M, N, hd, hM, hN⟩ := hc.separation
  obtain ⟨ha, hb, hk, hf⟩ := hQ
  rw [error_eq] at ha
  rw [error_eq, hv.routes, norm_sub_rev] at hb
  rw [error_eq, hv.accepts] at hk
  rw [error_eq, toEuclideanLin_mul_apply, hv.rejects, map_zero, zero_sub, norm_neg,
    toEuclideanLin_mul_apply] at hf
  have h : ε * s ≤ 2 * ε * s := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left ((norm_nonneg _).trans hk) (by norm_num)
  refine (triangle a hd p.left p.right p.measurement hM hN hc.local_check hs (hk.trans h)
    ?_ (hf.trans h)).trans_eq (by ring)
  rw [two_mul, add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hb ha)

/-- Let `i ∉ R` and `‖Π_H z‖ ≤ ρ ^ |H|` for all `H ⊆ R`, where `1/2 ≤ ρ` and `2/3 + 12ε ≤ ρ²`,
`0 ≤ ε`. If `p` satisfies the three identities at `z`, is compatible with the region `D i` up to
`2ε`, and its four operators satisfy `Remote D a i ε`, then `‖Π_i Π_R z‖ ≤ ρ ^ (|R| + 1)`. -/
theorem additional (p : Paths 𝓧) (hv : p.Valid z)
    (hc : Compatible X p (D i) (2 * ε)) (hr : p.Controls (Remote D a i ε))
    (hε : 0 ≤ ε) (hρ : 1 / 2 ≤ ρ) (hb : 2 / 3 + 12 * ε ≤ ρ ^ 2)
    (hi : i ∉ R) (hp : Passed D a z ρ R) :
    ‖toEuclideanLin (pin a (D i)) (toEuclideanLin (pin a (R.biUnion D)) z)‖ ≤
      ρ ^ (R.card + 1) := by
  have he (U : Matrix 𝓧 𝓧 ℂ) (hh : Remote D a i ε U) := hh.bound hε hρ hi hp
  obtain ⟨h1, h2, h3, h4⟩ := hr
  have hu : 0 ≤ ρ := by linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  have h := conditioned p hv hc a _ ⟨he _ h1, he _ h2, he _ h3, he _ h4⟩ (hp _ Subset.rfl)
  rw [pow_succ' ρ, mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))

end ManyBody.ThreeRegions

end
