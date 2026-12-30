/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Propagation
import QICLean.Analysis.Metric.ExponentialDistanceProfile
import QICLean.Analysis.Real.StretchedExponentialSummability

/-!
# Polynomial growth and propagation

On a finite pseudometric space of polynomial growth, a sum of terms of fixed range has
bounded weighted strength. This applies in particular when there are several links with
the same base point. No embedding of the finite systems in a common infinite lattice is needed.

The geometry and propagation estimates belong in QICLean when the net interface settles.
-/

open Finset

noncomputable section

namespace ManyBody.SpectralFlow

/-- Natural-valued pseudodistance with uniform polynomial growth of closed balls. -/
structure Geometry (V : Type*) [Fintype V] (D : ℝ) (m : ℕ) where
  dist : V → V → ℕ
  refl : ∀ x, dist x x = 0
  symm : ∀ x y, dist x y = dist y x
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
  growth : ∀ x (r : ℕ), ((univ.filter (fun y ↦ dist x y ≤ r)).card : ℝ) ≤ D * (1 + r) ^ m

variable {V A : Type*} {m r : ℕ} {D a α M : ℝ}

/-- The volume bound, evaluated at the given radius. -/
def volumeBound (D : ℝ) (m r : ℕ) : ℝ := D * (1 + r) ^ m

theorem volumeBound_nonneg (hD : 0 ≤ D) (m r : ℕ) : 0 ≤ volumeBound D m r := by
  unfold volumeBound
  positivity

/-- The strength bound for one term of norm at most `M` per centre, at radius `r`. -/
def strength (D : ℝ) (m : ℕ) (M a α : ℝ) (r : ℕ) : ℝ :=
  volumeBound D m r ^ 2 * M * Real.exp (a * (2 * (r : ℝ)) ^ α)

theorem strength_nonneg (D : ℝ) (m : ℕ) (hM : 0 ≤ M) (a α : ℝ) (r : ℕ) :
    0 ≤ strength D m M a α r := by
  unfold strength
  positivity

/-- A weight given by decay in a nonnegative distance coordinate. -/
def weight (ρ : V → ℕ) (a α : ℝ) (x : V) : ℝ := Real.exp (-a * (ρ x : ℝ) ^ α)

theorem weight_nonneg (ρ : V → ℕ) (a α : ℝ) (x : V) : 0 ≤ weight ρ a α x :=
  (Real.exp_pos _).le

/-- Summing a pointwise bound over a set of controlled volume. -/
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

theorem card_ball (x : V) (r : ℕ) : ((g.ball x r).card : ℝ) ≤ volumeBound D m r :=
  g.growth x r

theorem ball_mono (x : V) {s : ℕ} (h : r ≤ s) : g.ball x r ⊆ g.ball x s :=
  fun _ hy ↦ (g.mem_ball).2 ((g.mem_ball.1 hy).trans h)

theorem ball_subset {x y : V} (hy : y ∈ g.ball x r) (s : ℕ) : g.ball y s ⊆ g.ball x (r + s) :=
  fun z hz ↦ g.mem_ball.2 ((g.triangle x y z).trans (Nat.add_le_add
    (g.mem_ball.1 hy) (g.mem_ball.1 hz)))

/-- A distance coordinate can be any nonnegative integer-valued 1-Lipschitz function. -/
def IsDistance (ρ : V → ℕ) : Prop := ∀ x y, ρ x ≤ g.dist x y + ρ y

theorem isDistance_sub (x : V) (r : ℕ) : g.IsDistance (fun y ↦ g.dist x y - r) := by
  intro y z
  dsimp only
  have h := g.triangle x z y
  rw [g.symm z y] at h
  omega

variable {g} {ρ : V → ℕ}

theorem IsDistance.weight_le (h : g.IsDistance ρ) (ha : 0 ≤ a) (hα : 0 ≤ α)
    (hα' : α ≤ 1) {x y : V} (hxy : g.dist x y ≤ r) :
    weight ρ a α y ≤ Real.exp (a * (r : ℝ) ^ α) * weight ρ a α x :=
  Real.exp_neg_mul_rpow_le_of_le_add ha hα hα' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by exact_mod_cast (h x y).trans (Nat.add_le_add_right hxy _))

variable [DecidableEq V] [CStarAlgebra A]

/-- **From volume growth to bounded strength** for a single scale. There are at most
`volumeBound D m r` centres whose supports contain a given site, and the same number of
sites per support. -/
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
