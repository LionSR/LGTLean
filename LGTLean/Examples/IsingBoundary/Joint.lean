/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Bonds

/-!
# Ising correlations with and without an auxiliary spin

Let `J` be a finite set and add to it one auxiliary vertex `∗`. In a finite zero-field ferromagnetic
Ising model that contains `J` and `∗`, let `h(u) = ⟨∏_{x ∈ u} σ_x⟩` and let `g(u)` be the multiple
of `⟨σ_∗ ∏_{x ∈ u} σ_x⟩` with `∑_u g(u) = 1`, for subsets `u` of `J`, written as functions
`J → ZMod 2`. Then `h` vanishes at sets with an odd number of elements and `g` at sets with an even
number; they are called the even and the odd column. `Joint h g` says that `h` and `g` arise in this
way, which requires the unnormalized `g` to be nonzero.

The purpose is to treat the states of the transverse-field Ising model that are odd under the flip
of all spins. The even column gives the ground state and the odd column the lowest odd state, and
the two are linked because they come from the same graph. `HasComparison h f` is the inequality
`∑_{u,v} h(u)² h(v)² dist(f u, f v)² ≤ 4 ∑_{x,y} ℓ_{xy} E_{xy}` with
`E_{xy} = ∑_u min (h(u)², h(u + δ_x + δ_y)²) dist(f u, f(u + δ_x + δ_y))²`,
`ℓ_{xy} = ∑_p (c_{xp} + c_{yp} + max (c_{xp}, c_{yp}))` and `c_{xy} = ∑_u h(u) h(u + δ_x + δ_y)`. In
the code the vertices are `Option J`, with `none` for `∗`, and `mark z u` is the set `u` together
with `∗` if `z = 1`.

## Main definitions

* `LGT.Ising.Boundary.mark`: a subset of `J` with or without the auxiliary vertex.
* `LGT.Ising.Boundary.Joint`: pairs of an even and an odd column of one graph.

## Main results

* `LGT.Ising.Boundary.Realized.singleton`: the expectation of a single spin vanishes.
* `LGT.Ising.Boundary.HasComparison.unscale`: the comparison inequality does not depend on the
  normalization.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {J : Type} [Fintype J] [DecidableEq J]
  {h g : (J → ZMod 2) → ℝ} {H : (Option J → ZMod 2) → ℝ}

local notation "𝕁" => J → ZMod 2

/-- The subset of `Option J` that consists of `u` and, if `z = 1`, of the auxiliary vertex `none`.
-/
def mark (z : ZMod 2) (u : 𝕁) (i : Option J) := i.elim z u

omit [Fintype J] [DecidableEq J] in
theorem mark_add (z t : ZMod 2) (u v : 𝕁) :
    mark z u + mark t v = mark (z + t) (u + v) := by
  funext i
  cases i <;> rfl

omit [Fintype J] [DecidableEq J] in
theorem mark_zero : mark 0 (0 : 𝕁) = 0 := by
  funext i
  cases i <;> rfl

omit [Fintype J] in
theorem mark_single : mark 1 (0 : 𝕁) = Pi.single none 1 := by
  ext i
  cases i <;> simp [mark]

omit [Fintype J] in
theorem mark_pair (x y : J) :
    mark 0 (pairCharge x y) = pairCharge (some x) (some y) := by
  ext i
  cases i <;> simp [mark, pairCharge, Pi.single_apply, Option.elim]

omit [Fintype J] in
theorem mark_source (x : J) :
    mark 1 (Pi.single x 1) = pairCharge none (some x) := by
  ext i
  cases i <;> simp [mark, pairCharge, Pi.single_apply, Option.elim]

/-- There is a finite zero-field ferromagnetic Ising model with observed spins at `J` and at an
auxiliary vertex whose correlations without the auxiliary spin are `h` and whose correlations with
it are a positive multiple of `g`, where `∑_u g u = 1`. -/
def Joint (h g : 𝕁 → ℝ) : Prop :=
  (∑ u, g u) = 1 ∧ ∃ (H : (Option J → ZMod 2) → ℝ) (c : ℝ), Realized H ∧ 0 < c ∧
    (∀ u, H (mark 0 u) = h u) ∧ (∀ u, H (mark 1 u) = c * g u)

omit [DecidableEq J] in
/-- In a zero-field Ising model the expectation of a single spin is zero. -/
theorem Realized.singleton (hr : Realized h) [DecidableEq J] (x : J) :
    h (Pi.single x 1) = 0 := by
  obtain ⟨_, V, E, fV, dV, fE, e, src, dst, t, c, hc, _, _, he⟩ := hr
  have hw (σ : V → ℤˣ) : weight src dst t (-σ) = weight src dst t σ := by
    simp [weight_apply, bond_apply]
  have hs := Equiv.sum_comp (Equiv.neg (V → ℤˣ))
    (fun σ ↦ chi (Pi.single x 1) (σ ∘ e) * weight src dst t σ)
  simp only [Equiv.neg_apply, hw, chi_single, Function.comp_apply, Pi.neg_apply, Units.val_neg,
    Int.cast_neg, neg_mul, sum_neg_distrib] at hs
  have he' := he (Pi.single x 1)
  simp only [chi_single, Function.comp_apply] at he'
  exact (mul_eq_zero.mp (show c * h (Pi.single x 1) = 0 by linarith only [he', hs])).resolve_left
    hc.ne'

/-- If the comparison inequality `HasComparison` between the variance of `f` and the energies of
pair moves holds for `c h` with `c > 0`, then it holds for `h`. -/
theorem HasComparison.unscale {X : Type} [PseudoMetricSpace X] {f : 𝕁 → X}
    {c : ℝ} (hc : 0 < c) (hs : HasComparison (fun u ↦ c * h u) f) : HasComparison h f := by
  let k := c ^ 2
  have hk : 0 < k := sq_pos_of_pos hc
  have ho (x y) : overlap (fun u ↦ c * h u) x y = k * overlap h x y := by
    simp only [overlap, mul_sum, k]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hl (x y) : pairLoad univ (fun u ↦ c * h u) x y = k * pairLoad univ h x y := by
    simp only [pairLoad, ho, ← mul_max_of_nonneg _ _ hk.le, ← mul_add, ← mul_sum]
  have he (x y) : edgeEnergy (fun u ↦ c * h u) f x y = k * edgeEnergy h f x y := by
    simp only [edgeEnergy, conductance, mul_pow, ← mul_min_of_nonneg _ _ (sq_nonneg c),
      k, mul_sum, mul_assoc]
  have hw : weightedPairs univ (fun u ↦ c * h u) f = k ^ 2 * weightedPairs univ h f := by
    simp only [weightedPairs, hl, he, mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have hd : spread (fun u ↦ c * h u) f = k ^ 2 * spread h f := by
    simp only [spread, mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by unfold k; ring
  unfold HasComparison at hs ⊢
  rw [hw, hd] at hs
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
  linarith only [hs]

end LGT.Ising.Boundary
