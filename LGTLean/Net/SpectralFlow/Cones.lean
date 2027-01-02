/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.ForwardTail

/-!
# Localizing transported observables in cones

`g : Geometry V D m` is a pseudodistance `g.dist` with natural values on the finite set `V` of
sites, such that every closed ball of radius `r` has at most `D (1 + r) ^ m` points. Let `ρ : V → ℕ`
be a function, for instance the distance to the support of an operator, and `o ∈ V`. The cone at `o`
with radius `r` is

    cone o ρ r = {x | dist o x ≤ r} ∪ {x | 2 ρ x < dist o x}.

It contains a full ball at its tip, and far from `o` its width grows linearly in the distance to
`o`. If `dist o x ≤ ρ x + σ x` for all `x`, as for two lines crossing at `o`, then the cones of `ρ`
and `σ` intersect only in the ball of radius `r` about `o`.

Outside the cone `ρ x ≥ dist o x / 2`. Hence the sum of the weight `exp (-a ρ ^ α)` over the
complement of the cone is bounded independently of the number of sites and decays in `r`. It follows
that a contraction `A` with the two tails of `HasTwoTails` is approximated by a contraction
supported in the cone with an error at most `C exp (-(κ / 8) r ^ (1 / 2))`, where
`κ = rateBase s D m M` and `C = coneAmplitude s D m M`. Neither constant depends on the filter index
`p`, and no assumption is made on the size of the zero set of `ρ`.

## Main definitions

* `ManyBody.SpectralFlow.Geometry.cone`: the cone.
* `ManyBody.SpectralFlow.coneAmplitude`: the constant `C`.

## Main results

* `ManyBody.SpectralFlow.Geometry.cone_inter_subset`: the intersection of two cones.
* `ManyBody.SpectralFlow.HasTwoTails.cone`: approximation by operators supported in a cone.
-/

open Finset Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {p m : ℕ} {D s M C a α : ℝ} {g : Geometry V D m} {S K : Finset V} {ρ : V → ℕ}
  {W : Finset V → Matrix (Config X) (Config X) ℂ} {A O : Matrix (Config X) (Config X) ℂ}
  {r : ℕ}

namespace Geometry

/-- The set of the points at distance at most `r` from `o`, together with the points `x` such that
`2 ρ x < dist o x`. -/
def cone (g : Geometry V D m) (o : V) (ρ : V → ℕ) (r : ℕ) : Finset V :=
  g.ball o r ∪ univ.filter fun x ↦ 2 * ρ x < g.dist o x

/-- If `dist o x ≤ ρ x + σ x` for all `x`, the cones of `ρ` and `σ` at `o` intersect only in the
ball of radius `r` about `o`. -/
theorem cone_inter_subset (g : Geometry V D m) {o : V} {σ : V → ℕ}
    (h : ∀ x, g.dist o x ≤ ρ x + σ x) (r : ℕ) :
    g.cone o ρ r ∩ g.cone o σ r ⊆ g.ball o r := by
  intro x hx
  by_contra he
  have h1 := (mem_filter.1 ((mem_union.1 (mem_inter.1 hx).1).resolve_left he)).2
  have h2 := (mem_filter.1 ((mem_union.1 (mem_inter.1 hx).2).resolve_left he)).2
  have := h x
  omega

/-- For `a > 0` and `0 < α ≤ 1`, the sum of `exp (-a ρ ^ α)` over the points outside the cone is at
most `weightMass D m (a / 4) α * exp (-(a / 4) r ^ α)`, where `weightMass` is a convergent sum
independent of the number of points. -/
theorem sum_outside_cone (g : Geometry V D m) (hD : 0 ≤ D) (ha : 0 < a)
    (hα : 0 < α) (hα' : α ≤ 1) (o : V) (ρ : V → ℕ) (r : ℕ) :
    ∑ y ∈ (g.cone o ρ r)ᶜ, weight ρ a α y ≤
      weightMass D m (a / 2 / 2) α * Real.exp (-(a / 2 / 2 * (r : ℝ) ^ α)) := by
  have he (x : V) (hx : x ∈ (g.cone o ρ r)ᶜ) :
      r ≤ g.dist o x ∧ g.dist o x ≤ ρ x + ρ x := by
    have h := mem_compl.1 hx
    simp only [cone, mem_union, g.mem_ball, mem_filter, mem_univ, true_and, not_or] at h
    omega
  have ht := g.sum_weight_tail_le hD (half_pos ha) hα (Nat.cast_nonneg r)
    {o} (g.cone o ρ r)ᶜ (by
      intro x hx y hy
      rw [mem_singleton.1 hx]
      exact Nat.cast_le.2 (he y hy).1)
  simp only [card_singleton, Nat.cast_one, one_mul, sum_singleton] at ht
  refine le_trans (sum_le_sum fun y hy ↦ ?_) ht
  have h : (g.dist o y : ℝ) ^ α ≤ (ρ y : ℝ) ^ α + (ρ y : ℝ) ^ α :=
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (he y hy).2) hα.le).trans
      (Real.rpow_add_le_add_rpow (by positivity) (by positivity) hα.le hα')
  rw [weight, weight, g.symm y o, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left h ha.le]

end Geometry

/-- The prefactor in the error of the approximation on a cone. It depends only on the growth
constants `D`, `m`, the bandwidth `s` and the bound `M` on the terms. -/
def coneAmplitude (s D : ℝ) (m : ℕ) (M : ℝ) : ℝ :=
  Real.exp (2 * coarseStrength s D m M) * 2 *
    weightMass D m (rateBase s D m M / 8) (kernelExponent 1)

theorem coneAmplitude_nonneg (s : ℝ) (hD : 0 ≤ D) (m : ℕ) (M : ℝ) :
    0 ≤ coneAmplitude s D m M :=
  mul_nonneg (by positivity) (mul_nonneg hD (tsum_nonneg fun _ ↦ by positivity))

/-- Let `A` have the two tails of `HasTwoTails` in `ρ`. For every `o` and `r` there is a contraction
`Y` supported in the cone of `ρ` at `o` with radius `r` such that
`‖A - Y‖ ≤ coneAmplitude s D m M * exp (-(κ / 8) r ^ (1 / 2))`, `κ = rateBase s D m M`. -/
theorem HasTwoTails.cone (h : HasTwoTails X ρ p s D m M A)
    (g : Geometry V D m) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M) (o : V) (r : ℕ) :
    ∃ Y ∈ supportedOperators X (g.cone o ρ r), ‖Y‖ ≤ 1 ∧
      ‖A - Y‖ ≤ coneAmplitude s D m M *
        Real.exp (-(rateBase s D m M / 8 * (r : ℝ) ^ kernelExponent 1)) := by
  obtain ⟨Y, hY, hn, he⟩ := h.uniform.approximate (by positivity) (weight_nonneg _ _ _)
    (g.cone o ρ r)
  have ht := g.sum_outside_cone hD (half_pos (rateBase_pos hs D m hM))
    (kernelExponent_pos le_rfl) (kernelExponent_le_one _) o ρ r
  rw [show rateBase s D m M / 2 / 2 / 2 = rateBase s D m M / 8 by ring] at ht
  refine ⟨Y, hY, hn.trans h.contract, he.trans ?_⟩
  rw [coneAmplitude, mul_assoc (_ * 2)]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

end ManyBody.SpectralFlow

end
