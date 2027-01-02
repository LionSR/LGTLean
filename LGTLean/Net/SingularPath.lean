/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Order.Compact

/-!
# A path of Hermitian matrices that loses its positive direction

Let `M(s)`, `0 ≤ s ≤ 1`, be a continuous path of Hermitian matrices. If `⟨v, M(0) v⟩ > 0` for some
`v`, and `⟨v, M(1) v⟩ ≤ 0` for all `v`, then the largest eigenvalue is zero for some `s`, and `M(s)`
is singular there (`Matrix.exists_mulVec_eq_zero_of_path`).
-/

open Filter Topology
open scoped ComplexOrder Matrix

noncomputable section

namespace Matrix

variable {Q : Type*} [Fintype Q]

/-- **A path of Hermitian matrices from one with a positive direction to one without a positive
direction passes a singular matrix.** -/
theorem exists_mulVec_eq_zero_of_path {M : ℝ → Matrix Q Q ℂ} (hM : Continuous M)
    (hH : ∀ s, (M s).IsHermitian) {v₀ : Q → ℂ} (h0 : 0 < (star v₀ ⬝ᵥ M 0 *ᵥ v₀).re)
    (h1 : ∀ v, (star v ⬝ᵥ M 1 *ᵥ v).re ≤ 0) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ v, v ≠ 0 ∧ M s *ᵥ v = 0 := by
  classical
  have hv₀ : v₀ ≠ 0 := fun h ↦ by simp [h] at h0
  set K : Set (Q → ℂ) := Metric.sphere 0 1 with hK
  have hKc : IsCompact K := isCompact_sphere 0 1
  set f : ℝ → (Q → ℂ) → ℝ := fun s v ↦ (star v ⬝ᵥ M s *ᵥ v).re with hf
  have hfc : Continuous fun p : ℝ × (Q → ℂ) ↦ f p.1 p.2 := by
    have h2 : Continuous fun p : ℝ × (Q → ℂ) ↦ M p.1 := hM.comp continuous_fst
    exact Complex.continuous_re.comp
      ((continuous_star.comp continuous_snd).dotProduct (h2.matrix_mulVec continuous_snd))
  have hscale : ∀ (s : ℝ) (r : ℝ) (v : Q → ℂ), f s ((r : ℂ) • v) = r ^ 2 * f s v := fun s r v ↦ by
    simp only [hf, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, sq]
  have hunit : ∀ v : Q → ℂ, v ≠ 0 → ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈ K := fun v hv ↦ by
    rw [hK, mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  have hKne : K.Nonempty := ⟨_, hunit v₀ hv₀⟩
  set g : ℝ → ℝ := fun s ↦ sSup (f s '' K) with hg
  have hgc : Continuous g := hKc.continuous_sSup hfc
  have hle : ∀ s, ∀ v ∈ K, f s v ≤ g s := fun s v hv ↦
    le_csSup (hKc.image (hfc.comp (Continuous.prodMk_right s))).bddAbove ⟨v, hv, rfl⟩
  have hg0 : 0 ≤ g 0 := by
    refine le_trans ?_ (hle 0 _ (hunit v₀ hv₀))
    rw [hscale]
    exact mul_nonneg (by positivity) h0.le
  have hg1 : g 1 ≤ 0 := csSup_le (hKne.image _) (by rintro _ ⟨v, -, rfl⟩; exact h1 v)
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hgc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (g 1) (g 0) from ⟨hg1, hg0⟩)
  obtain ⟨v, hv, hmax⟩ := hKc.exists_sSup_image_eq hKne
    (hfc.comp (Continuous.prodMk_right s)).continuousOn
  have hneg : ∀ u, f s u ≤ 0 := fun u ↦ by
    rcases eq_or_ne u 0 with rfl | hu
    · simp [hf]
    · have h2 := hle s _ (hunit u hu)
      rw [hs0, hscale] at h2
      exact nonpos_of_mul_nonpos_right h2 (by have := norm_pos_iff.2 hu; positivity)
  have hpos : (-(M s)).PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg (hH s).neg fun u ↦ ?_
    have h2 := (hH s).im_star_dotProduct_mulVec_self u
    rw [neg_mulVec, dotProduct_neg, Complex.nonneg_iff, Complex.neg_re, Complex.neg_im]
    exact ⟨neg_nonneg.2 (hneg u), by rw [show (star u ⬝ᵥ M s *ᵥ u).im = 0 from h2, neg_zero]⟩
  refine ⟨s, hs, v, fun h2 ↦ ?_, ?_⟩
  · rw [h2, hK, mem_sphere_zero_iff_norm, norm_zero] at hv
    exact zero_ne_one hv
  · have h2 : star v ⬝ᵥ (-(M s)) *ᵥ v = 0 := by
      rw [neg_mulVec, dotProduct_neg, neg_eq_zero]
      refine Complex.ext ?_ ((hH s).im_star_dotProduct_mulVec_self v)
      exact (hmax.symm.trans hs0 : f s v = 0)
    have h3 := hpos.dotProduct_mulVec_zero_iff.1 h2
    rwa [neg_mulVec, neg_eq_zero] at h3

end Matrix

end
