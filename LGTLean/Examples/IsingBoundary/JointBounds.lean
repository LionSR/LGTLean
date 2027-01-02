/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Joint

/-!
# Inequalities for the odd column of Ising correlations

Let `J` be a finite set and add to it one auxiliary vertex `∗`. In a finite zero-field ferromagnetic
Ising model that contains `J` and `∗`, let `h(u) = ⟨∏_{x ∈ u} σ_x⟩` and let `g(u)` be the multiple
of `⟨σ_∗ ∏_{x ∈ u} σ_x⟩` with `∑_u g(u) = 1`, for subsets `u` of `J`, written as functions
`J → ZMod 2`. Then `h` vanishes at sets with an odd number of elements and `g` at sets with an even
number; they are called the even and the odd column. `Joint h g` says that `h` and `g` arise in this
way, which requires the unnormalized `g` to be nonzero.

Griffiths' second inequality gives `g(u) h(v) ≤ g(u + v)` (`HasRatios g h`): the ratios of the odd
column are bounded below by the even column of the same graph. Moreover, for `f` with values in a
real inner product space, `g` satisfies the comparison inequality `HasComparison g f`,

    ∑_{u,v} g(u)² g(v)² ‖f(u) − f(v)‖² ≤ 4 ∑_{x,y} ℓ_{xy} E_{xy},
    E_{xy} = ∑_u min (g(u)², g(u + δ_x + δ_y)²) ‖f(u) − f(u + δ_x + δ_y)‖²,
    ℓ_{xy} = ∑_p (c_{xp} + c_{yp} + max (c_{xp}, c_{yp})),    c_{xy} = ∑_u g(u) g(u + δ_x + δ_y).

It bounds the variance of `f` under the probability proportional to `g²` by the energies of the
moves that add a pair of vertices. Both follow from the inequalities for the graph with the
auxiliary vertex as an extra source.

## Main results

* `LGT.Ising.Boundary.Joint.comparison`: the comparison inequality for the odd column.
* `LGT.Ising.Boundary.Joint.ratios`: the ratio inequality with the even column.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

variable {J : Type} [Fintype J] [DecidableEq J]
  {h g : (J → ZMod 2) → ℝ} {H : (Option J → ZMod 2) → ℝ}

local notation "𝕁" => J → ZMod 2

/-- The even column is the correlation function of the spins at `J` in a finite zero-field
ferromagnetic Ising model. -/
theorem Joint.realized (hj : Joint h g) : Realized h := by
  obtain ⟨_, H, _, hr, _, he, _⟩ := hj
  obtain ⟨h₀, V, E, fV, dV, fE, e, src, dst, t, c, hc, ht, ht', hw⟩ := hr
  let j : J ↪ V := ⟨e ∘ some, e.injective.comp (fun _ _ ↦ Option.some.inj)⟩
  refine ⟨by rw [← he, mark_zero, h₀], V, E, fV, dV, fE, j, src, dst, t, c, hc, ht, ht', fun u ↦ ?_⟩
  rw [← he, hw]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [chi, Fintype.prod_option, chi]
  simp only [mark, Option.elim, ite_true, one_mul]
  rfl

/-- The odd column vanishes at the empty set, since it is there the expectation of one spin. -/
theorem Joint.zero (hj : Joint h g) : g 0 = 0 := by
  obtain ⟨_, H, c, hr, hc, _, he⟩ := hj
  have hc' := (he 0).symm
  rw [mark_single, hr.singleton] at hc'
  exact (mul_eq_zero.mp hc').resolve_left hc.ne'

/-- The odd column satisfies the comparison inequality `HasComparison g f` for every function `f`
with values in a real inner product space. -/
theorem Joint.comparison (hj : Joint h g) {X : Type}
    [SeminormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f : 𝕁 → X) : HasComparison g f := by
  obtain ⟨_, H, c, hr, hc, _, he⟩ := hj
  obtain ⟨h₀, V, E, fV, dV, fE, e, src, dst, t, r, hp, ht, _, hw⟩ := hr
  let j : J ↪ V := ⟨e ∘ some, e.injective.comp (fun _ _ ↦ Option.some.inj)⟩
  have hr' : r = ∑ σ, weight src dst t σ := by simpa [h₀] using hw 0
  have hb (u : 𝕁) : H (mark 1 u) =
      mean src dst t (chi (push univ j u + Pi.single (e none) 1)) := by
    have hu : push univ e (mark 1 u) = push univ j u + Pi.single (e none) 1 := by
      rw [push, Fintype.sum_option, add_comm]
      rfl
    rw [← hu, mean_eq, ← hr', eq_div_iff hp.ne', mul_comm, hw]
    simp only [chi_push]
  apply HasComparison.unscale hc
  simp only [← he, hb]
  exact terminal_spin_poincare j ht (Pi.single (e none) 1) f

/-- The odd column `g` is nonnegative and `g(u) h(v) ≤ g(u + v)` for all `u` and `v`, where `h` is
the even column. -/
theorem Joint.ratios (hj : Joint h g) : HasRatios g h := by
  obtain ⟨_, H, c, hr, hc, he, hg⟩ := hj
  have hp := hr.bounds.1
  constructor
  · intro u
    have ht := hp.1 (mark 1 u)
    rw [hg] at ht
    exact nonneg_of_mul_nonneg_right ht hc
  intro u v
  have ht := hp.2 (mark 1 u) (mark 0 v)
  rw [mark_add, add_zero, he, hg, hg, mul_assoc] at ht
  exact le_of_mul_le_mul_left ht hc

end LGT.Ising.Boundary
