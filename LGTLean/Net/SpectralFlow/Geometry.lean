/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Propagation
import QICLean.Analysis.Metric.ExponentialDistanceProfile
import QICLean.Analysis.Real.StretchedExponentialSummability

/-!
# Finite spaces of polynomial growth and stretched exponential weights

A `Geometry V D m` is a pseudodistance with natural values on a finite set `V` such that every
closed ball of radius `r` has at most `D (1 + r) ^ m` points. Different points may have distance
zero, as for several links with the same base point.

A distance coordinate (`Geometry.IsDistance`) is a function `ρ : V → ℕ` with `ρ x ≤ dist x y + ρ y`,
for instance the distance to a set. It defines the weight `weight ρ a α x = exp (-a (ρ x) ^ α)`. Let
`T x`, for `x ∈ V`, have norm at most `M`, and assign it to the ball of radius `r` about `x`. For
`D, M, a ≥ 0` and `0 ≤ α ≤ 1` the family has strength at most

    strength D m M a α r = (D (1 + r) ^ m) ^ 2 M exp (a (2 r) ^ α)

for this weight in the sense of `ManyBody.SpectralFlow.HasStrength`, which is the hypothesis of the
propagation bound `ManyBody.SpectralFlow.HasTail.flow`. The bound does not depend on the number of
sites: a site lies in at most `D (1 + r) ^ m` of the balls, each ball has at most that many points,
and the weight varies by at most the factor `exp (a (2 r) ^ α)` on a ball.

## Main definitions

* `ManyBody.SpectralFlow.Geometry`, `ManyBody.SpectralFlow.Geometry.ball`: the space and its balls.
* `ManyBody.SpectralFlow.Geometry.IsDistance`: 1-Lipschitz functions with natural values.
* `ManyBody.SpectralFlow.weight`: the stretched exponential weight of a distance coordinate.

## Main results

* `ManyBody.SpectralFlow.Geometry.IsDistance.hasStrength`: the strength of a family of terms on
  balls of one fixed radius.
-/

open Finset

noncomputable section

namespace ManyBody.SpectralFlow

/-- A pseudodistance with natural values on the finite set `V`, whose closed balls of radius `r`
have at most `D (1 + r) ^ m` points. -/
structure Geometry (V : Type*) [Fintype V] (D : ℝ) (m : ℕ) where
  /-- The pseudodistance. Distinct points may have distance zero. -/
  dist : V → V → ℕ
  /-- Every point has distance zero to itself. -/
  refl : ∀ x, dist x x = 0
  /-- The distance is symmetric. -/
  symm : ∀ x y, dist x y = dist y x
  /-- The triangle inequality. -/
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
  /-- A closed ball of radius `r` has at most `D (1 + r) ^ m` points. -/
  growth : ∀ x (r : ℕ), ((univ.filter (fun y ↦ dist x y ≤ r)).card : ℝ) ≤ D * (1 + r) ^ m

variable {V A : Type*} {m r : ℕ} {D a α M : ℝ}

/-- The bound `D (1 + r) ^ m` on the number of points of a ball of radius `r`. -/
def volumeBound (D : ℝ) (m r : ℕ) : ℝ := D * (1 + r) ^ m

theorem volumeBound_nonneg (hD : 0 ≤ D) (m r : ℕ) : 0 ≤ volumeBound D m r := by
  unfold volumeBound
  positivity

/-- The number `(D (1 + r) ^ m) ^ 2 M exp (a (2 r) ^ α)`. It bounds the strength of a family with
one term of norm at most `M` on each ball of radius `r`. -/
def strength (D : ℝ) (m : ℕ) (M a α : ℝ) (r : ℕ) : ℝ :=
  volumeBound D m r ^ 2 * M * Real.exp (a * (2 * (r : ℝ)) ^ α)

theorem strength_nonneg (D : ℝ) (m : ℕ) (hM : 0 ≤ M) (a α : ℝ) (r : ℕ) :
    0 ≤ strength D m M a α r := by
  unfold strength
  positivity

/-- The weight `exp (-a (ρ x) ^ α)` of the site `x`, for a function `ρ : V → ℕ`. -/
def weight (ρ : V → ℕ) (a α : ℝ) (x : V) : ℝ := Real.exp (-a * (ρ x : ℝ) ^ α)

theorem weight_nonneg (ρ : V → ℕ) (a α : ℝ) (x : V) : 0 ≤ weight ρ a α x :=
  (Real.exp_pos _).le

/-- If `|S| ≤ N`, `C ≥ 0` and `f ≤ C` on `S`, then `∑ x ∈ S, f x ≤ N C`. -/
theorem sum_le_of_card_le {S : Finset V} {N C : ℝ} (hS : (S.card : ℝ) ≤ N)
    (hC : 0 ≤ C) {f : V → ℝ} (h : ∀ x ∈ S, f x ≤ C) :
    ∑ x ∈ S, f x ≤ N * C := by
  refine (sum_le_sum h).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hS hC

namespace Geometry

variable [Fintype V] (g : Geometry V D m)

/-- The closed ball of radius `r` around `x`. -/
def ball (x : V) (r : ℕ) : Finset V := univ.filter fun y ↦ g.dist x y ≤ r

@[simp]
theorem mem_ball {x y : V} : y ∈ g.ball x r ↔ g.dist x y ≤ r := by simp [ball]

/-- A ball of radius `r` has at most `volumeBound D m r` points. -/
theorem card_ball (x : V) (r : ℕ) : ((g.ball x r).card : ℝ) ≤ volumeBound D m r :=
  g.growth x r

theorem ball_mono (x : V) {s : ℕ} (h : r ≤ s) : g.ball x r ⊆ g.ball x s :=
  fun _ hy ↦ (g.mem_ball).2 ((g.mem_ball.1 hy).trans h)

/-- If `y` lies in the ball of radius `r` about `x`, the ball of radius `s` about `y` lies in the
ball of radius `r + s` about `x`. -/
theorem ball_subset {x y : V} (hy : y ∈ g.ball x r) (s : ℕ) : g.ball y s ⊆ g.ball x (r + s) :=
  fun z hz ↦ g.mem_ball.2 ((g.triangle x y z).trans (Nat.add_le_add
    (g.mem_ball.1 hy) (g.mem_ball.1 hz)))

/-- `ρ` is a distance coordinate: `ρ x ≤ dist x y + ρ y` for all `x, y`. By symmetry this says that
`ρ` is 1-Lipschitz. -/
def IsDistance (ρ : V → ℕ) : Prop := ∀ x y, ρ x ≤ g.dist x y + ρ y

/-- The distance to the ball of radius `r` about `x`, in the form `y ↦ dist x y - r` cut off at
zero, is a distance coordinate. -/
theorem isDistance_sub (x : V) (r : ℕ) : g.IsDistance (fun y ↦ g.dist x y - r) := by
  intro y z
  dsimp only
  have h := g.triangle x z y
  rw [g.symm z y] at h
  omega

variable {g} {ρ : V → ℕ}

/-- For `a ≥ 0` and `0 ≤ α ≤ 1`, the weights of two points at distance at most `r` differ by at most
the factor `exp (a r ^ α)`. -/
theorem IsDistance.weight_le (h : g.IsDistance ρ) (ha : 0 ≤ a) (hα : 0 ≤ α)
    (hα' : α ≤ 1) {x y : V} (hxy : g.dist x y ≤ r) :
    weight ρ a α y ≤ Real.exp (a * (r : ℝ) ^ α) * weight ρ a α x :=
  Real.exp_neg_mul_rpow_le_of_le_add ha hα hα' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by exact_mod_cast (h x y).trans (Nat.add_le_add_right hxy _))

variable [DecidableEq V] [CStarAlgebra A]

/-- **Polynomial growth bounds the strength.** Let `ρ` be a distance coordinate, `D, a, M ≥ 0` and
`0 ≤ α ≤ 1`. If `‖T x‖ ≤ M` for every `x`, then the terms `T x` on the balls of radius `r` have
strength at most `strength D m M a α r` for the weight `exp (-a ρ ^ α)`. -/
theorem IsDistance.hasStrength (h : g.IsDistance ρ) (hD : 0 ≤ D) (ha : 0 ≤ a) (hα : 0 ≤ α)
    (hα' : α ≤ 1) (hM : 0 ≤ M) (r : ℕ) {T : V → A} (hT : ∀ x, ‖T x‖ ≤ M) :
    HasStrength (weight ρ a α) (strength D m M a α r) (fun x ↦ g.ball x r) T := by
  intro x
  have h1 : (univ.filter fun y ↦ x ∈ g.ball y r) = g.ball x r := by
    ext y
    simp [g.symm y x]
  rw [h1]
  let F := Real.exp (a * (2 * (r : ℝ)) ^ α) * weight ρ a α x
  have hF : 0 ≤ F := mul_nonneg (Real.exp_pos _).le (weight_nonneg ..)
  have hV := volumeBound_nonneg hD m r
  have h2 (y) (hy : y ∈ g.ball x r) :
      ∑ z ∈ g.ball y r, weight ρ a α z ≤ volumeBound D m r * F := by
    refine sum_le_of_card_le (g.card_ball y r) hF fun z hz ↦ ?_
    have h3 := h.weight_le ha hα hα' (g.mem_ball.1 (g.ball_subset hy r hz))
    simpa only [Nat.cast_add, two_mul, F] using h3
  refine (sum_le_of_card_le (g.card_ball x r)
    (mul_nonneg hM (mul_nonneg hV hF)) fun y hy ↦
      mul_le_mul (hT y) (h2 y hy) (sum_nonneg fun _ _ ↦ weight_nonneg ..) hM).trans_eq ?_
  unfold strength F
  ring

end Geometry

end ManyBody.SpectralFlow

end
