/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Witness

/-!
# Operators nearly commuting with the projections on distant regions

Let `D i`, `i ∈ I`, be regions of a finite system, `a` a configuration, and `Π_i` the projection
onto the configurations agreeing with `a` on `D i`. An operator `A` localized near `D i` nearly
commutes with `Π_j` when `D j` is far away. The predicate `Remote D a i ε A` records this in the
form needed for an induction: for every nonempty finite set `H` of indices different from `i`
there is a `j ∈ H` with

    ‖[Π_j, A]‖ ≤ ε 4^(-|H|).

Only one region of `H` has to be far from `A`. For disjoint regions in the plane the farthest one
of `n` regions is at distance of order `√n`, so the condition asks for tails of `A` that are
Gaussian in the distance, or for strict locality.

The commutator with `Π_j` is at most twice the distance from `A` to the operators on a region
disjoint from `D j`; this gives two criteria for `Remote`.

## Main definitions

* `ManyBody.ThreeRegions.Remote`.

## Main results

* `ManyBody.ThreeRegions.Remote.of_support`: the condition holds with `ε = 0` if `A` acts on a
  region disjoint from every `D j`, `j ≠ i`.
* `ManyBody.ThreeRegions.pin_commutator`: `‖[Π_K, A]‖ ≤ 2 ‖A - C‖`.
* `ManyBody.ThreeRegions.Remote.of_near`: the condition follows from local approximations.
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

/-- Every nonempty finite set `H` of indices different from `i` contains a `j` with
`‖[Π_j, A]‖ ≤ ε 4^(-|H|)`, where `Π_j` is the projection onto the configurations agreeing with `a`
on `D j`. -/
def Remote (D : I → Finset V) (a : 𝓧) (i : I) (ε : ℝ) (A : Matrix 𝓧 𝓧 ℂ) :=
  ∀ H : Finset I, i ∉ H → H.Nonempty → ∃ j ∈ H,
    ‖pin a (D j) * A - A * pin a (D j)‖ ≤ ε * (1 / 4 : ℝ) ^ H.card

/-- If `A` acts on a region disjoint from `D j` for every `j ≠ i`, then `Remote D a i 0 A`. -/
theorem Remote.of_support (hA : A ∈ supportedOperators X S)
    (hd : ∀ j, i ≠ j → Disjoint S (D j)) (a : 𝓧) : Remote D a i 0 A := by
  rintro H hi ⟨j, hj⟩
  have he := commute_of_mem_supportedOperators_of_disjoint hA (pin_mem a (D j))
    (hd j (fun h ↦ hi (h.symm ▸ hj)))
  exact ⟨j, hj, by rw [he.eq, sub_self, norm_zero, zero_mul]⟩

/-- If `C` acts on a region disjoint from `K`, then `‖[Π_K, A]‖ ≤ 2 ‖A - C‖`, for `Π_K` the
projection onto the configurations agreeing with `a` on `K`. -/
theorem pin_commutator (a : 𝓧) (hC : C ∈ supportedOperators X S)
    (hd : Disjoint S K) : ‖pin a K * A - A * pin a K‖ ≤ 2 * ‖A - C‖ := by
  let P := pin a K
  have hh : P * A - A * P = P * (A - C) - (A - C) * P := by
    have he : Commute C P := commute_of_mem_supportedOperators_of_disjoint hC (pin_mem ..) hd
    rw [Matrix.mul_sub, Matrix.sub_mul, he.eq]
    abel
  have hp : ‖P‖ ≤ 1 := (projection ..).norm_le
  rw [hh, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hp))
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hp)))

/-- `Remote D a i ε A` holds if every nonempty finite set `H` of indices different from `i`
contains a `j` such that `A` is within `(ε / 2) 4^(-|H|)` of an operator on a region disjoint from
`D j`. -/
theorem Remote.of_near (a : 𝓧)
    (h : ∀ H : Finset I, i ∉ H → H.Nonempty → ∃ j ∈ H, ∃ S,
      Disjoint S (D j) ∧ Near X S A (ε / 2 * (1 / 4) ^ H.card)) :
    Remote D a i ε A := by
  intro H hi hn
  obtain ⟨j, hj, S, hd, C, hC, he⟩ := h H hi hn
  refine ⟨j, hj, (pin_commutator a hC hd).trans ?_⟩
  linarith only [he]

/-- `ε 4^(-n) ρ^m ≤ ε 2^(-n) ρ^(n + m)` for `0 ≤ ε` and `1/2 ≤ ρ`. -/
theorem scale_error {n m : ℕ} (hε : 0 ≤ ε) (hρ : 1 / 2 ≤ ρ) :
    ε * (1 / 4 : ℝ) ^ n * ρ ^ m ≤ ε * (1 / 2 : ℝ) ^ n * ρ ^ (n + m) := by
  rw [pow_add, ← mul_assoc _ (ρ ^ n), mul_assoc ε _ (ρ ^ n), ← mul_pow]
  have : 0 ≤ ρ := by linarith
  gcongr
  linarith

end ManyBody.ThreeRegions

end
