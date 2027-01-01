/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Norm.MatrixToEuclidean
import LGTLean.Net.SpectralFlow.Amplification
import LGTLean.Net.SpectralFlow.Localization
import QICLean.Analysis.FunctionalCalculus.ModularExpectation

/-!
# Correlation bounds under inverse transport

Connected correlations between contractions in two separated regions are controlled by
the correlations in their enlargements and the two localization errors. In particular an
exact finite range of correlations becomes a rapidly decaying tail under inverse transport.
We include an initial error so that the result applies also to approximate preparation.

This belongs with the spectral flow estimates in QICLean once their interface settles.
-/

open Finset Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.SpectralFlow

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {x : EuclideanSpace ℂ n}
  {A B F G U : Matrix n n ℂ} {ε δ η : ℝ}

theorem norm_expect_le (hx : ‖x‖ = 1) (A : Matrix n n ℂ) : ‖expect x A‖ ≤ ‖A‖ := by
  refine (norm_inner_le_norm ..).trans ?_
  rw [hx, one_mul]
  simpa only [hx, mul_one] using Matrix.norm_toEuclideanLin_apply_le A x

theorem norm_expect_sub_le (hx : ‖x‖ = 1) (A B : Matrix n n ℂ) :
    ‖expect x A - expect x B‖ ≤ ‖A - B‖ := by
  simpa only [expect, map_sub, LinearMap.sub_apply, inner_sub_right] using norm_expect_le hx (A - B)

private theorem norm_mul_sub_mul_le {E : Type*} [NormedRing E] {a b f g : E}
    (hb : ‖b‖ ≤ 1) (hf : ‖f‖ ≤ 1) (ha : ‖a - f‖ ≤ ε) (hg : ‖b - g‖ ≤ δ) :
    ‖a * b - f * g‖ ≤ ε + δ := by
  rw [show a * b - f * g = (a - f) * b + f * (b - g) by noncomm_ring]
  have h1 := (norm_mul_le (a - f) b).trans (mul_le_of_le_one_right (norm_nonneg _) hb)
  have h2 := (norm_mul_le f (b - g)).trans (mul_le_of_le_one_left (norm_nonneg _) hf)
  exact (norm_add_le ..).trans (add_le_add (h1.trans ha) (h2.trans hg))

private theorem correlation_approx (hx : ‖x‖ = 1)
    (hb : ‖B‖ ≤ 1) (hf : ‖F‖ ≤ 1) (ha : ‖A - F‖ ≤ ε) (hg : ‖B - G‖ ≤ δ)
    (hc : ‖expect x (F * G) - expect x F * expect x G‖ ≤ η) :
    ‖expect x (A * B) - expect x A * expect x B‖ ≤ η + 2 * (ε + δ) := by
  have h1 := (norm_expect_sub_le hx _ _).trans (norm_mul_sub_mul_le hb hf ha hg)
  have h2 := norm_mul_sub_mul_le ((norm_expect_le hx B).trans hb)
    ((norm_expect_le hx F).trans hf) ((norm_expect_sub_le hx _ _).trans ha)
    ((norm_expect_sub_le hx _ _).trans hg)
  have h3 := (norm_sub_le (expect x (A * B) - expect x (F * G) +
    (expect x (F * G) - expect x F * expect x G))
    (expect x A * expect x B - expect x F * expect x G)).trans
    (add_le_add ((norm_add_le ..).trans (add_le_add h1 hc)) h2)
  simp only [sub_add_sub_cancel, sub_sub_sub_cancel_right] at h3
  exact h3.trans_eq (by ring)

theorem expect_pull (U A : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    expect (toEuclideanLin (star U) x) A = expect x (U * A * star U) := by
  simpa only [star_star, expect] using (inner_conjugate (star U) A x x).symm

end Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {p m d r : ℕ} {D s M η : ℝ} {g : Geometry V D m}
  {H : ℝ → Matrix (Config X) (Config X) ℂ} {F U : Matrix (Config X) (Config X) ℂ}
  {x : EuclideanSpace ℂ (Config X)}

/-- Correlation error beyond distance `d`, uniform in the regions. -/
def ClustersAt (g : Geometry V D m) (x : EuclideanSpace ℂ (Config X)) (d : ℕ) (η : ℝ) : Prop :=
  ∀ R S : Finset V, (∀ u ∈ R, ∀ v ∈ S, d < g.dist u v) → CorrelationBound x R S η

/-- **Stability of clustering.** The price of enlarging the two regions by `r` is at
most a constant times the volume times a stretched exponential in `r`. -/
theorem IsTransport.clustersAt (hU : IsTransport p s H F U)
    (hp : 1 ≤ p) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hH : ∀ t, (H t).IsHermitian)
    (hT : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasTerms (matrixNet X) g M (H t))
    (hF : HasTerms (matrixNet X) g M F) (hx : ‖x‖ = 1) (hc : ClustersAt g x d η) (r : ℕ) :
    ClustersAt g (toEuclideanLin (star U) x) (d + 2 * r)
      (η + 4 * localizationCost p s D m M * Fintype.card V *
        Real.exp (-(rate p s D m M / 2 * (r : ℝ) ^ kernelExponent p))) := by
  let K (R : Finset V) := R.biUnion fun u ↦ g.ball u r
  let ε := localizationCost p s D m M * Fintype.card V *
    Real.exp (-(rate p s D m M / 2 * (r : ℝ) ^ kernelExponent p))
  have hl : 0 ≤ localizationCost p s D m M := by
    unfold localizationCost weightMass
    exact mul_nonneg (by positivity) (mul_nonneg hD (tsum_nonneg fun _ ↦ by positivity))
  have hloc (R) (A : Matrix (Config X) (Config X) ℂ) (hA : A ∈ supportedOperators X R)
      (ha : ‖A‖ ≤ 1) :
      ∃ B ∈ supportedOperators X (K R), ‖B‖ ≤ 1 ∧ ‖U * A * star U - B‖ ≤ ε := by
    have hsep : ∀ u ∈ R, ∀ v ∉ K R, (r : ℝ) ≤ g.dist u v := by
      intro u hu v hv
      exact Nat.cast_le.2 (le_of_not_gt fun hlt ↦
        hv (mem_biUnion.2 ⟨u, hu, g.mem_ball.2 hlt.le⟩))
    obtain ⟨B, hB, hb, he⟩ := hU.localize hp hs hD hM hH hT hF (Nat.cast_nonneg r) hsep hA
    refine ⟨B, hB, hb.trans ha, he.trans ((mul_le_of_le_one_right (by positivity) ha).trans ?_)⟩
    unfold ε
    gcongr
    exact card_le_univ _
  intro R S hsep A hA B hB ha hb
  obtain ⟨A', hA', ha', he⟩ := hloc R A hA ha
  obtain ⟨B', hB', hb', hf⟩ := hloc S B hB hb
  have hdis : ∀ u ∈ K R, ∀ v ∈ K S, d < g.dist u v := by
    intro u hu v hv
    obtain ⟨u', hu', hu⟩ := mem_biUnion.1 hu
    obtain ⟨v', hv', hv⟩ := mem_biUnion.1 hv
    have := hsep u' hu' v' hv'
    have := g.mem_ball.1 hu
    have := g.mem_ball.1 hv
    have := g.triangle u' u v'
    have := g.triangle u v v'
    have := g.symm v' v
    omega
  have hbU : ‖U * B * star U‖ ≤ 1 := by
    rw [CStarRing.norm_mul_mem_unitary (U * B) (Unitary.star_mem hU.1),
      CStarRing.norm_mem_unitary_mul B hU.1]
    exact hb
  have hprod : U * (A * B) * star U = U * A * star U * (U * B * star U) := by
    simp only [mul_assoc]
    rw [← mul_assoc (star U), Unitary.star_mul_self_of_mem hU.1, one_mul]
  rw [expect_pull, expect_pull, expect_pull, hprod]
  exact (correlation_approx hx hbU ha' he hf (hc _ _ hdis _ hA' _ hB' ha' hb')).trans_eq
    (by unfold ε; ring)

end ManyBody.SpectralFlow

end
