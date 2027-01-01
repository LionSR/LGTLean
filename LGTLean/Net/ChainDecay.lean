/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import LGTLean.Net.ClusterChains

/-!
# Exponential decay for chains of clusters

The chains of `LGTLean/Net/ClusterChains.lean`, with a distance `d` of the blocks and bounds for the
single steps that decay exponentially.

* `LGT.Clusters.sum_exists_isChain_le_exp` — **let a step of the first kind from `x` to `y` have a
  probability of at most `C e^{-κ d(x, y)}`, and a step of the second kind from `y` to `z` by the
  cluster of `ℓ` in the block `ρ ℓ` one of at most `c ℓ e^{-κ (d(y, ρ ℓ) + d(ρ ℓ, z))}`, with
  `∑ c ℓ ≤ ε` for the elements `ℓ` of a block. Let `∑_y e^{-(κ - θ) d(x, y)} ≤ M`. If
  `C ε M³ ≤ 1/2`, a chain from `x` reaches the distance `R` with a probability of at most
  `2 e^{-θ R}`.** So the clusters of the first kind have to decay only, and those of the second
  kind have to be rare.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT.Clusters

variable {ι V₁ E₁ V₂ E₂ : Type*} [DecidableEq E₁] [DecidableEq E₂] {S₁ : E₁ → Finset V₁}
  {S₂ : E₂ → Finset V₂} {b : ι → Finset V₁} {T : Finset E₁ → Set ι} {L : Set E₂}
  {H : Finset E₂ → Set ι}

omit [DecidableEq E₂] in
/-- The sum over the steps with a weight that grows exponentially with the distance from `x₀`. -/
theorem sum_steps_le [Fintype ι] [DecidableEq ι] [Fintype E₂] {d : ι → ι → ℝ}
    (htri : ∀ x y z, d x z ≤ d x y + d y z) {ρ : E₂ → ι} {c : E₂ → ℝ} (hc : ∀ ℓ, 0 ≤ c ℓ)
    {C κ θ ε M : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hε : ∀ u, ∑ ℓ with ρ ℓ = u, c ℓ ≤ ε) (hε0 : 0 ≤ ε)
    (hM : ∀ x, ∑ y, Real.exp (-((κ - θ) * d x y)) ≤ M) (hM0 : 0 ≤ M)
    (hsmall : C * ε * M ^ 3 ≤ 1 / 2) (x₀ : ι) (R : ℝ) (x : ι) :
    ∑ t : ι × E₂ × ι, C * Real.exp (-(κ * d x t.1)) *
      (c t.2.1 * Real.exp (-(κ * (d t.1 (ρ t.2.1) + d (ρ t.2.1) t.2.2)))) *
        Real.exp (θ * (d x₀ t.2.2 - R)) ≤ Real.exp (θ * (d x₀ x - R)) / 2 := by
  set e : ι → ι → ℝ := fun x y ↦ Real.exp (-((κ - θ) * d x y)) with he
  have he0 : ∀ x y, 0 ≤ e x y := fun x y ↦ (Real.exp_pos _).le
  set f : ℝ := Real.exp (θ * (d x₀ x - R)) with hf
  have hf0 : 0 ≤ f := (Real.exp_pos _).le
  have hterm : ∀ y ℓ z, C * Real.exp (-(κ * d x y)) *
      (c ℓ * Real.exp (-(κ * (d y (ρ ℓ) + d (ρ ℓ) z)))) * Real.exp (θ * (d x₀ z - R)) ≤
        f * C * (e x y * (c ℓ * e y (ρ ℓ) * e (ρ ℓ) z)) := fun y ℓ z ↦ by
    have h1 : Real.exp (-(κ * d x y)) * Real.exp (-(κ * (d y (ρ ℓ) + d (ρ ℓ) z))) *
        Real.exp (θ * (d x₀ z - R)) ≤ f * (e x y * e y (ρ ℓ) * e (ρ ℓ) z) := by
      simp only [hf, he, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h2 : d x₀ z ≤ d x₀ x + d x y + d y (ρ ℓ) + d (ρ ℓ) z := by
        linarith [htri x₀ x z, htri x y z, htri y (ρ ℓ) z]
      have := mul_le_mul_of_nonneg_left h2 hθ
      linarith
    calc _ = C * c ℓ * (Real.exp (-(κ * d x y)) * Real.exp (-(κ * (d y (ρ ℓ) + d (ρ ℓ) z))) *
          Real.exp (θ * (d x₀ z - R))) := by ring
      _ ≤ C * c ℓ * (f * (e x y * e y (ρ ℓ) * e (ρ ℓ) z)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hC (hc ℓ))
      _ = _ := by ring
  have hsumℓ : ∀ y, ∑ ℓ, c ℓ * e y (ρ ℓ) ≤ ε * M := fun y ↦ by
    calc ∑ ℓ, c ℓ * e y (ρ ℓ) = ∑ u, ∑ ℓ with ρ ℓ = u, c ℓ * e y (ρ ℓ) :=
          (sum_fiberwise univ ρ _).symm
      _ = ∑ u, (∑ ℓ with ρ ℓ = u, c ℓ) * e y u := by
          refine sum_congr rfl fun u _ ↦ ?_
          rw [sum_mul]
          exact sum_congr rfl fun ℓ hℓ ↦ by rw [(mem_filter.1 hℓ).2]
      _ ≤ ∑ u, ε * e y u := sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right (hε u) (he0 _ _)
      _ ≤ ε * M := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hM y) hε0
  have hrest : ∀ y, ∑ q : E₂ × ι, c q.1 * e y (ρ q.1) * e (ρ q.1) q.2 ≤ ε * M * M := fun y ↦ by
    rw [Fintype.sum_prod_type]
    calc _ ≤ ∑ ℓ, c ℓ * e y (ρ ℓ) * M := sum_le_sum fun ℓ _ ↦ by
          dsimp only
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hM _) (mul_nonneg (hc ℓ) (he0 _ _))
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hsumℓ y) hM0
  calc _ ≤ ∑ t : ι × E₂ × ι, f * C * (e x t.1 * (c t.2.1 * e t.1 (ρ t.2.1) *
        e (ρ t.2.1) t.2.2)) := sum_le_sum fun t _ ↦ hterm t.1 t.2.1 t.2.2
    _ = f * C * ∑ y, e x y * ∑ q : E₂ × ι, c q.1 * e y (ρ q.1) * e (ρ q.1) q.2 := by
        rw [← mul_sum, Fintype.sum_prod_type]
        congr 1
        exact sum_congr rfl fun y _ ↦ by dsimp only; rw [← mul_sum]
    _ ≤ f * C * ∑ y, e x y * (ε * M * M) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (hrest y) (he0 _ _)) (mul_nonneg hf0 hC)
    _ ≤ f * C * (M * (ε * M * M)) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM x) (by positivity))
          (mul_nonneg hf0 hC)
    _ = f * (C * ε * M ^ 3) := by ring
    _ ≤ f * (1 / 2) := mul_le_mul_of_nonneg_left hsmall hf0
    _ = f / 2 := by ring

open scoped Classical in
/-- **Exponential decay for chains of clusters.** See the module docstring. -/
theorem sum_exists_isChain_le_exp [Fintype ι] [Fintype E₂] {w₁ : Finset E₁ → ℝ}
    {w₂ : Finset E₂ → ℝ} (hw₁ : ∀ O, 0 ≤ w₁ O) (hw₂ : ∀ O, 0 ≤ w₂ O)
    (hm₁ : IsMultiplicative S₁ w₁) (hm₂ : IsMultiplicative S₂ w₂) (hT : T ∅ = ∅)
    {D₀ D₁ : Finset E₁} {D₂ : Finset E₂} {r : Finset V₁} (hr : ∀ C ⊆ D₁, away S₁ D₁ C r ⊆ D₀)
    {d : ι → ι → ℝ} (htri : ∀ x y z, d x z ≤ d x y + d y z) (hd0 : ∀ x, d x x = 0)
    {ρ : E₂ → ι} {c : E₂ → ℝ} (hc : ∀ ℓ, 0 ≤ c ℓ) {C κ θ ε M : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hg₁ : ∀ x y, ∀ D ⊆ D₀, ∑ O ∈ D.powerset with
      Meets S₁ (b x) (fun K ↦ y ∈ T K) (cluster S₁ O (b x)), w₁ O ≤
        C * Real.exp (-(κ * d x y)) * ∑ O ∈ D.powerset, w₁ O)
    (hg₂ : ∀ y ℓ z, ∀ D ⊆ D₂, ∑ O ∈ D.powerset with
      Meets S₂ (S₂ ℓ) (fun K ↦ ℓ ∈ K ∧ ℓ ∈ L ∧ y ∈ H K ∧ z ∈ H K) (cluster S₂ O (S₂ ℓ)), w₂ O ≤
        c ℓ * Real.exp (-(κ * (d y (ρ ℓ) + d (ρ ℓ) z))) * ∑ O ∈ D.powerset, w₂ O)
    (hε : ∀ u, ∑ ℓ with ρ ℓ = u, c ℓ ≤ ε) (hε0 : 0 ≤ ε)
    (hM : ∀ x, ∑ y, Real.exp (-((κ - θ) * d x y)) ≤ M) (hM0 : 0 ≤ M)
    (hsmall : C * ε * M ^ 3 ≤ 1 / 2) (x : ι) (R : ℝ) :
    ∑ O₁ ∈ D₁.powerset, ∑ O₂ ∈ D₂.powerset with
      ∃ l, IsChain S₁ S₂ b T L H (O₁ \ cluster S₁ O₁ r) O₂ x l ∧ R ≤ d x (lastBlock x l),
        w₁ O₁ * w₂ O₂ ≤
      2 * Real.exp (-(θ * R)) *
        ((∑ O ∈ D₁.powerset, w₁ O) * ∑ O ∈ D₂.powerset, w₂ O) := by
  have h1 := sum_exists_isChain_le (S₁ := S₁) (S₂ := S₂) (b := b) (T := T) (L := L) (H := H)
    hw₁ hw₂ hm₁ hm₂ hT hr (g₁ := fun x y ↦ C * Real.exp (-(κ * d x y)))
    (g₂ := fun y ℓ z ↦ c ℓ * Real.exp (-(κ * (d y (ρ ℓ) + d (ρ ℓ) z))))
    (fun x y ↦ mul_nonneg hC (Real.exp_pos _).le)
    (fun y ℓ z ↦ mul_nonneg (hc ℓ) (Real.exp_pos _).le) hg₁ hg₂
    (f := fun z ↦ Real.exp (θ * (d x z - R))) (fun _ ↦ (Real.exp_pos _).le)
    (fun x' ↦ sum_steps_le htri hc hC hθ hε hε0 hM hM0 hsmall x R x') (Z := {z | R ≤ d x z})
    (fun z hz ↦ Real.one_le_exp (mul_nonneg hθ (sub_nonneg.2 hz))) x
  simp only [hd0, zero_sub, mul_neg] at h1
  exact h1

end LGT.Clusters

end
