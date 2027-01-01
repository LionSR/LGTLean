/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Correctability

/-!
# Localizing a transported operator

Conjugation by the spectral flow transports observables in either direction. For the forward
direction test the inverse flow on individual sites, then exchange the site sums. Polynomial
growth bounds the tail per site of the original support. This gives a local approximation
of a transported logical operator, with a prefactor proportional to the length of the original
string and independent of the ambient volume.

This belongs with the spectral flow estimates in QICLean when the net interface settles.
-/

open Finset Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

variable {V : Type*} [Fintype V] {D a α d : ℝ} {m : ℕ}

/-- Total weight per original site. -/
def weightMass (D : ℝ) (m : ℕ) (a α : ℝ) : ℝ :=
  D * ∑' k : ℕ, (1 + (k : ℝ)) ^ m * Real.exp (-a * (k : ℝ) ^ α)

theorem weightMass_pos (hD : 0 < D) (m : ℕ) (ha : 0 < a) (hα : 0 < α) :
    0 < weightMass D m a α :=
  mul_pos hD ((Real.summable_nat_pow_mul_exp_neg_mul_rpow m ha hα).tsum_pos
    (fun _ ↦ by positivity) 0 (by positivity))

theorem Geometry.sum_weight_le (g : Geometry V D m) (hD : 0 ≤ D)
    (ha : 0 < a) (hα : 0 < α) (x : V) :
    ∑ y, weight (g.dist x) a α y ≤ weightMass D m a α := by
  obtain ⟨N, hN⟩ := g.exists_radius
  let f := fun k : ℕ ↦ Real.exp (-a * (k : ℝ) ^ α)
  have h1 (y : V) : weight (g.dist x) a α y ≤
      ∑ k ∈ range (N + 1), if g.dist x y = k then f k else 0 := by
    have hxy : g.dist x y ≤ N := g.mem_ball.1 (by rw [hN]; exact mem_univ y)
    simp [mem_range, Nat.lt_succ_of_le hxy, weight, f]
  refine (sum_le_sum fun y _ ↦ h1 y).trans ?_
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((Real.summable_nat_pow_mul_exp_neg_mul_rpow m ha hα).sum_le_tsum (range (N + 1))
      (fun _ _ ↦ by positivity)) hD)
  rw [mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
  have h2 : (univ.filter fun y ↦ g.dist x y = k) ⊆ g.ball x k :=
    fun y hy ↦ g.mem_ball.2 (mem_filter.1 hy).2.le
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card h2)).trans (g.card_ball x k))
    (Real.exp_pos _).le

theorem Geometry.sum_weight_tail_le (g : Geometry V D m) (hD : 0 ≤ D)
    (ha : 0 < a) (hα : 0 < α) (hd : 0 ≤ d) (S K : Finset V)
    (hsep : ∀ x ∈ S, ∀ y ∈ K, d ≤ g.dist x y) :
    ∑ y ∈ K, ∑ x ∈ S, weight (g.dist y) a α x ≤
      S.card * (weightMass D m (a / 2) α * Real.exp (-(a / 2 * d ^ α))) := by
  rw [sum_comm]
  have hn : 0 ≤ weightMass D m (a / 2) α := mul_nonneg hD (tsum_nonneg fun _ ↦ by positivity)
  refine sum_le_of_card_le le_rfl (mul_nonneg hn (Real.exp_pos _).le) fun x hx ↦ ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (g.sum_weight_le hD (half_pos ha) hα x) (Real.exp_pos _).le)
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ K)
    (fun _ _ _ ↦ mul_nonneg (weight_nonneg ..) (Real.exp_pos _).le))
  refine sum_le_sum fun y hy ↦ ?_
  rw [weight, weight, g.symm y x, ← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd (hsep x hx y hy) hα.le) ha.le]

/-- Move a unitary conjugation from the observable to the test. -/
theorem norm_lie_conjugate {A : Type*} [CStarAlgebra A] {U : A} (hU : U ∈ unitary A)
    (O X : A) : ‖⁅U * O * star U, X⁆‖ = ‖⁅O, star U * X * U⁆‖ := by
  have he : star U * ⁅U * O * star U, X⁆ * U = ⁅O, star U * X * U⁆ := by
    have h1 : star U * (U * O * star U) = O * star U := by
      rw [← mul_assoc, ← mul_assoc, Unitary.star_mul_self_of_mem hU, one_mul]
    have h2 : U * O * star U * U = U * O := by
      rw [mul_assoc, Unitary.star_mul_self_of_mem hU, mul_one]
    rw [Ring.lie_def, Ring.lie_def, mul_sub, sub_mul, ← mul_assoc (star U), h1,
      mul_assoc _ (X * _), mul_assoc X, h2]
    simp only [mul_assoc]
  rw [← he, CStarRing.norm_mul_mem_unitary _ hU,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hU)]

/-- Size-independent prefactor for a local approximation in the forward direction. -/
def localizationCost (p : ℕ) (s D : ℝ) (m : ℕ) (M : ℝ) : ℝ :=
  2 * Real.exp (2 * generatorStrength s D m M) *
    weightMass D m (rate p s D m M / 2) (kernelExponent p)

variable [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {p : ℕ} {s M : ℝ} {g : Geometry V D m} {S K : Finset V}
  {H : ℝ → Matrix (Config X) (Config X) ℂ} {F U O : Matrix (Config X) (Config X) ℂ}

/-- **Local approximation of the forward image.** For a test on `S`, keep any `K` containing
a buffer of radius `d` around `S`. The approximant does not increase the norm. -/
theorem IsTransport.localize (hU : IsTransport p s H F U)
    (hp : 1 ≤ p) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hH : ∀ t, (H t).IsHermitian)
    (hT : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasTerms (matrixNet X) g M (H t))
    (hF : HasTerms (matrixNet X) g M F) (hd : 0 ≤ d)
    (hsep : ∀ x ∈ S, ∀ y ∉ K, d ≤ g.dist x y)
    (hO : O ∈ supportedOperators X S) :
    ∃ Y ∈ supportedOperators X K, ‖Y‖ ≤ ‖O‖ ∧ ‖U * O * star U - Y‖ ≤
      localizationCost p s D m M * S.card *
        Real.exp (-(rate p s D m M / 2 * d ^ kernelExponent p)) * ‖O‖ := by
  let c := rate p s D m M
  let α := kernelExponent p
  let C := Real.exp (2 * generatorStrength s D m M) * 2 * ‖O‖
  let ε := fun y ↦ C * ∑ x ∈ S, weight (g.dist y) c α x
  let T := U * O * star U
  refine ⟨regionExpectation K T, regionExpectation_mem_supportedOperators _ _, ?_, ?_⟩
  · exact (norm_regionExpectation_le T).trans_eq (by
      unfold T
      rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hU.1),
        CStarRing.norm_mem_unitary_mul _ hU.1])
  have h1 : ‖T - regionExpectation K T‖ ≤ ∑ y ∈ Kᶜ, ε y := by
    refine norm_sub_regionExpectation_le K T ε fun y _ B hB hu ↦ ?_
    have hρ : g.IsDistance (g.dist y) := by
      intro x z
      have h := g.triangle y z x
      rwa [g.symm z x, add_comm] at h
    have h2 := hU.hasTail_of_local hp hs hD hM hH hT hF hρ
      (R := {y}) (by simp [g.refl]) (mem_matrixNet_region.2 hB) S O hO
    have h3 := CStarRing.norm_le_one_of_mem_unitary hu
    change ‖⁅U * O * star U, B⁆‖ ≤ _
    rw [norm_lie_conjugate hU.1]
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ weight_nonneg ..))
    unfold C
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by norm_num) h3) (Real.exp_pos _).le) (norm_nonneg _)
  refine h1.trans ?_
  unfold ε
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (g.sum_weight_tail_le hD (rate_pos hp hs D m hM)
    (kernelExponent_pos hp) hd S Kᶜ (fun x hx y hy ↦ hsep x hx y (mem_compl.1 hy)))
    (show 0 ≤ C by unfold C; positivity)).trans_eq ?_
  unfold C localizationCost
  ring

end ManyBody.SpectralFlow

end
