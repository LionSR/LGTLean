/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Transverse
import LGTLean.Net.SpectralFlow.TestSpacing

/-!
# Transported symmetries nearly commute with tests in distant balls

`g : Geometry V D m` is a pseudodistance `g.dist` with natural values on the finite set `V` of
sites, such that every closed ball of radius `r` has at most `D (1 + r) ^ m` points. Let `f i`, for
`i` in a finite type `ι`, be centres of balls of radius `r`, and let `A` be a contraction with the
two tails of `HasTwoTails` in a distance coordinate `ρ`, with the filter index
`p = adaptiveIndex x = ⌊log (1 + x)⌋ + 1`, where `p |ι| ≤ x`.

Suppose that for a given `i` every nonempty set `J` of indices other than `i` contains some `j` with

    ρ (f j) ≥ r + N p |J|,    N = ballStep s D m M r.

Then for this `j` every contraction `P` supported in the ball about `f j` satisfies
`‖[P, A]‖ ≤ 4 ^ (-|J|) / 64`. This is the property
`ManyBody.Crossing.Avoids X (fun j ↦ ball (f j) r) i A`. The number `N` does not depend on `x`, on
the number of balls or on the number of sites.

## Main definitions

* `ManyBody.SpectralFlow.ballStep`: the number `N`.

## Main results

* `ManyBody.SpectralFlow.HasTwoTails.avoids`: the statement above.
-/

open Finset Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

open Crossing

/-- The prefactor in the bound of the commutator of a contraction supported in a ball of radius `r`
with an operator that has the two tails of `HasTwoTails`. -/
def ballTestCost (s D : ℝ) (m : ℕ) (M : ℝ) (r : ℕ) : ℝ :=
  Real.exp (2 * generatorStrength s D m M) * 2 * volumeBound D m r

/-- The coefficient `N` of the required distance `r + N p k` of the `k`-th test. It depends on the
radius `r` of the balls, not on the filter index `p` or on the number of balls. -/
def ballStep (s D : ℝ) (m : ℕ) (M : ℝ) (r : ℕ) : ℕ :=
  testSpacing (rateBase s D m M) (ballTestCost s D m M r)

theorem ballStep_pos (s D : ℝ) (m : ℕ) (M : ℝ) (r : ℕ) : 0 < ballStep s D m M r :=
  testSpacing_pos ..

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {p m : ℕ} {D s M C a α : ℝ} {g : Geometry V D m} {S K : Finset V} {ρ : V → ℕ}
  {W : Finset V → Matrix (Config X) (Config X) ℂ} {A O : Matrix (Config X) (Config X) ℂ}
  {x : ℝ} {o : V} {r k : ℕ}

/-- Let `A` have the two tails in `ρ` with the index `p = adaptiveIndex x`, let `k ≥ 1`, `p k ≤ x`,
and let `ρ o ≥ r + ballStep s D m M r * (p k)`. Then every contraction `O` supported in the ball of
radius `r` about `o` satisfies `‖O A - A O‖ ≤ 4 ^ (-k) / 64`. -/
theorem HasTwoTails.ball_test (h : HasTwoTails X ρ (adaptiveIndex x) s D m M A)
    (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M) (hρ : g.IsDistance ρ)
    (hk : 1 ≤ k) (hx : (adaptiveIndex x : ℝ) * k ≤ x)
    (hsep : r + ballStep s D m M r * (adaptiveIndex x * k) ≤ ρ o)
    (hO : O ∈ supportedOperators X (g.ball o r)) (hn : ‖O‖ ≤ 1) :
    ‖O * A - A * O‖ ≤ (1 / 4 : ℝ) ^ k / 64 := by
  let d := ballStep s D m M r * (adaptiveIndex x * k)
  have hd : ∀ y ∈ g.ball o r, (d : ℝ) ≤ ρ y := by
    intro y hy
    have h1 := g.mem_ball.1 hy
    have h2 := hρ o y
    apply Nat.cast_le.2
    unfold d
    omega
  have hc : 0 ≤ ballTestCost s D m M r := by unfold ballTestCost volumeBound; positivity
  have he := h.test (adaptiveIndex_pos x) hs hM (Nat.cast_nonneg d) hd hO hn
  refine he.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (g.card_ball o r) (by positivity)) (Real.exp_pos _).le).trans ?_)
  unfold d ballStep rate
  push_cast
  exact testSpacing_spec (rateBase_pos hs D m hM) hc hk hx

/-- Let `A` have the two tails in `ρ` with the index `p = adaptiveIndex x`, `p |ι| ≤ x`. If every
nonempty set `J` of indices other than `i` contains a `j` with
`ρ (f j) ≥ r + ballStep s D m M r * (p |J|)`, then for every such `J` there is a `j ∈ J` such that
all contractions supported in the ball about `f j` commute with `A` up to `4 ^ (-|J|) / 64`. -/
theorem HasTwoTails.avoids {ι : Type*} [Fintype ι] {f : ι → V} {i : ι}
    (h : HasTwoTails X ρ (adaptiveIndex x) s D m M A)
    (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M) (hρ : g.IsDistance ρ)
    (hx : (adaptiveIndex x : ℝ) * Fintype.card ι ≤ x)
    (hsep : ∀ J : Finset ι, i ∉ J → J.Nonempty → ∃ j ∈ J,
      r + ballStep s D m M r * (adaptiveIndex x * J.card) ≤ ρ (f j)) :
    Avoids X (fun j ↦ g.ball (f j) r) i A := by
  intro J hi hj
  obtain ⟨j, hj', h'⟩ := hsep J hi hj
  have hc : (adaptiveIndex x : ℝ) * J.card ≤ x :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_univ J)) (by positivity)).trans hx
  exact ⟨j, hj', fun _ hO hn ↦
    h.ball_test hs hD hM hρ (card_pos.2 hj) hc h' hO hn⟩

end ManyBody.SpectralFlow

end
