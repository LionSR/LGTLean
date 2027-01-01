/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.CoherentFlow
import LGTLean.Net.SpectralFlow.Localization

/-!
# Two decay estimates for a common observable

Use a distance function that vanishes on the entire initial support.
The rapid tail gives high precision far away. A second tail, uniform
in the filter index, lets us control the same observable near a crossing.
The estimates do not depend on the size of the initial support.

This belongs with spectral flow in QICLean once the local net interface settles.
-/

open Finset Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {p m : ℕ} {D s M C a α : ℝ} {g : Geometry V D m} {S K : Finset V} {ρ : V → ℕ}
  {W : Finset V → Matrix (Config X) (Config X) ℂ} {A O : Matrix (Config X) (Config X) ℂ}

/-- The two tails of a transported contraction. -/
structure HasTwoTails (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (ρ : V → ℕ) (p : ℕ) (s D : ℝ) (m : ℕ) (M : ℝ)
    (A : Matrix (Config X) (Config X) ℂ) : Prop where
  contract : ‖A‖ ≤ 1
  rapid : HasTail (matrixNet X) (weight ρ (rate p s D m M) (kernelExponent p))
    (Real.exp (2 * generatorStrength s D m M) * 2) A
  uniform : HasTail (matrixNet X) (weight ρ (rateBase s D m M / 2) (kernelExponent 1))
    (Real.exp (2 * coarseStrength s D m M) * 2) A

private theorem forward_tail {J : ℝ}
    (h : IsRegionalFlow g p s M W)
    (hw : IsShellWeight (Matrix (Config X) (Config X) ℂ) g p s M (weight ρ a α) J)
    (hα : 0 < α) (hρ : ∀ x ∈ S, ρ x = 0) (hO : O ∈ supportedOperators X S)
    (hn : ‖O‖ ≤ 1) :
    HasTail (matrixNet X) (weight ρ a α) (Real.exp (2 * J) * 2)
      (W univ * O * star (W univ)) := by
  have ht := hasTail_of_mem hw.nonneg (S := S) (fun x hx ↦
    by simp [weight, hρ x hx, Real.zero_rpow hα.ne']) (mem_matrixNet_region.2 hO)
  have ht' : HasTail (matrixNet X) (weight ρ a α) 2 O := by
    intro Z B hB
    refine (ht Z B hB).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) hn) (norm_nonneg _)) (sum_nonneg ?_))
    exact fun i _ ↦ hw.nonneg i
  exact (h.transfer hw univ univ (by norm_num) ht').1

theorem IsRegionalFlow.twoTails (h : IsRegionalFlow g p s M W)
    (hp : 1 ≤ p) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M) (hρ : g.IsDistance ρ)
    (hρS : ∀ x ∈ S, ρ x = 0) (hO : O ∈ supportedOperators X S) (hn : ‖O‖ ≤ 1) :
    HasTwoTails X ρ p s D m M (W univ * O * star (W univ)) := by
  refine ⟨?_, forward_tail h (hρ.isShellWeight _ hp hs hD hM) (kernelExponent_pos hp) hρS hO hn,
    forward_tail h (hρ.isShellWeight_coarse _ hp hs hD hM) (kernelExponent_pos le_rfl) hρS hO hn⟩
  rwa [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (h.isUnitary _)),
    CStarRing.norm_mem_unitary_mul _ (h.isUnitary _)]

/-- Approximate by a contraction supported in `K`. We pay for the tail on
the omitted sites only. -/
theorem HasTail.approximate {ω : V → ℝ} (h : HasTail (matrixNet X) ω C A)
    (hC : 0 ≤ C) (hw : ∀ y, 0 ≤ ω y) (K : Finset V) :
    ∃ Y ∈ supportedOperators X K, ‖Y‖ ≤ ‖A‖ ∧ ‖A - Y‖ ≤ C * ∑ y ∈ Kᶜ, ω y := by
  refine ⟨regionExpectation K A, regionExpectation_mem_supportedOperators _ _,
    norm_regionExpectation_le A, ?_⟩
  rw [mul_sum]
  refine norm_sub_regionExpectation_le K A (fun y ↦ C * ω y) fun y _ B hB hu ↦ ?_
  have h1 := h {y} B (mem_matrixNet_region.2 hB)
  rw [Ring.lie_def, norm_sub_rev, sum_singleton] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hC (CStarRing.norm_le_one_of_mem_unitary hu)) (hw y))

theorem HasTwoTails.test (h : HasTwoTails X ρ p s D m M A)
    (hp : 1 ≤ p) (hs : 0 < s) (hM : 0 ≤ M) {d : ℝ} (hd : 0 ≤ d)
    (hk : ∀ x ∈ K, d ≤ ρ x) (hO : O ∈ supportedOperators X K) (hn : ‖O‖ ≤ 1) :
    ‖O * A - A * O‖ ≤ Real.exp (2 * generatorStrength s D m M) * 2 * K.card *
      Real.exp (-(rate p s D m M * d ^ kernelExponent p)) := by
  have h1 := h.rapid K O (mem_matrixNet_region.2 hO)
  rw [Ring.lie_def] at h1
  refine h1.trans ?_
  rw [mul_assoc _ (K.card : ℝ)]
  apply mul_le_mul (mul_le_of_le_one_right (by positivity) hn) _
    (sum_nonneg fun _ _ ↦ weight_nonneg ..) (by positivity)
  apply sum_le_of_card_le le_rfl (Real.exp_pos _).le
  intro x hx
  rw [weight, neg_mul]
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd
    (hk x hx) (kernelExponent_pos hp).le) (rate_pos hp hs D m hM).le))

end ManyBody.SpectralFlow

end
