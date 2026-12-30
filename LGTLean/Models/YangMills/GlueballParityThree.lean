/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FourierThree
import LGTLean.Models.YangMills.GlueballMatrixThree

/-!
# Even and odd link contractions of the local SU(3) matrix

With a uniform real coupling, the even channel involves the unsigned
incidence matrix and the odd channel the oriented boundary. The
opposite signs are important for locating the bottom of each band.
-/

open Matrix ManyBody Finset

noncomputable section

namespace LGT.YangMills

variable {L D : ℕ}

variable [NeZero L]

omit [NeZero L] in
theorem sharedCorrection_parity [Fact (1 < L)] (p q : PlaquetteIndex L D) (s t : Bool) :
    (sharedCorrection (p, s) (q, t) : ℂ) = parityMix s t
      (11 / 612 * (faceLinks q ∩ faceLinks p).card) (-5 / 1224 * boundaryGram p q) := by
  rw [sharedCorrection_eq_sum, Complex.ofReal_sum, parityMix, boundaryGram,
    inter_comm (faceLinks q)]
  have hs (e) (he : e ∈ faceLinks p ∩ faceLinks q) :
      ((if squareDirection (p, s) e = squareDirection (q, t) e then
        1 / 144 else 3 / 272 : ℝ) : ℂ) =
        parityMix s t (11 / 612) (-5 / 1224 * (boundaryEntry p e * boundaryEntry q e)) := by
    obtain ⟨hp, hq⟩ := mem_inter.mp he
    have hv (r : PlaquetteIndex L D) (h : e ∈ faceLinks r) :
        squareDirection (r, true) e = !(squareDirection (r, false) e) :=
      squareDirection_flipLoop (i := (r, false)) h
    cases h₁ : squareDirection (p, false) e <;> cases h₂ : squareDirection (q, false) e <;>
      cases s <;> cases t <;>
      norm_num [hv p hp, hv q hq, boundaryEntry, parityMix, h₁, h₂]
  rw [Finset.sum_congr rfl hs]
  by_cases h : s = t <;>
    simp only [parityMix, h, ite_true, ite_false, ← Finset.sum_div, Finset.sum_add_distrib,
      sum_const, nsmul_eq_mul, sum_neg_distrib, ← Finset.mul_sum] <;> ring

omit [NeZero L] in
theorem boundaryGram_self [Fact (1 < L)] (p : PlaquetteIndex L D) :
    boundaryGram p p = 4 := by
  have h (e) : boundaryEntry p e * boundaryEntry p e = 1 := by
    unfold boundaryEntry
    split <;> norm_num
  simp [boundaryGram, h, faceLinks, card_links_hypercubicSquares]

/-- Each real-space matrix entry is the half-sum or half-difference
of two link Gram matrices with their diagonal terms. -/
theorem glueballMatrixThree_parity (hL : 3 ≤ L) (a β : ℝ)
    (p q : PlaquetteIndex L D) (s t : Bool) :
    (if p = q ∧ s = t then ((16 / 3 * a : ℝ) : ℂ) else 0) +
      glueballMatrixThree a (fun _ ↦ (β : ℂ)) (p, s) (q, t) =
    parityMix s t
      ((if p = q then (evenCenter D a β : ℂ) else 0) -
        (11 / 612 * scaleThree a β : ℂ) * (faceLinks q ∩ faceLinks p).card)
      ((if p = q then (oddCenter D a β : ℂ) else 0) +
        (5 / 1224 * scaleThree a β : ℂ) * boundaryGram p q) := by
  have : Fact (1 < L) := ⟨by omega⟩
  rw [show (fun _ : PlaquetteIndex L D ↦ (β : ℂ)) = (fun _ ↦ -((-β : ℝ) : ℂ)) by simp,
    glueballMatrixThree_const_neg hL, neg_neg, neg_sq]
  by_cases h : p = q
  · subst q
    have hc : (faceLinks p).card = 4 := card_links_hypercubicSquares p
    rw [inter_self, boundaryGram_self, hc]
    simp only [Prod.mk.injEq, true_and, ite_true, evenCenter, oddCenter, scaleThree, parityMix]
    split_ifs <;> push_cast <;> ring
  · simp only [Prod.mk.injEq, h, false_and, ite_false, zero_add,
      Complex.ofReal_mul, Complex.ofReal_neg, sharedCorrection_parity, parityMix]
    split_ifs <;> simp [scaleThree] <;> ring

private theorem sum_phase_mix {Z : Type*} [Fintype Z] (s t : Bool) (χ u v : Z → ℂ) :
    ∑ z, χ z * parityMix s t (u z) (v z) =
      parityMix s t (∑ z, χ z * u z) (∑ z, χ z * v z) := by
  by_cases h : s = t <;>
    simp only [parityMix, h, ite_true, ite_false, ← mul_div_assoc, mul_add, mul_neg,
      ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_neg_distrib]

variable [Fact (1 < L)]

omit [Fact (1 < L)] in
private theorem phase_diagonal (χ : AddChar (Fin D → ZMod L) ℂ) (q q' : Directions D)
    (b : ℂ) :
    ∑ z, χ (-z) * (if ((z, q) : PlaquetteIndex L D) = (0, q') then b else 0) =
      if q = q' then b else 0 := by
  by_cases h : q = q' <;> simp [h, AddChar.map_zero_eq_one]

theorem fourier_glueballMatrixThree (hL : 3 ≤ L) (a β : ℝ)
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℂ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (q q' : Directions D) (s t : Bool) :
    ∑ z, χ (-z) *
      ((if ((z, q) : PlaquetteIndex L D) = (0, q') ∧ s = t then ((16 / 3 * a : ℝ) : ℂ) else 0) +
        glueballMatrixThree a (fun _ ↦ (β : ℂ)) ((z, q), s) ((0, q'), t)) =
      blochThree a β k (q, s) (q', t) := by
  simp_rw [glueballMatrixThree_parity hL]
  rw [sum_phase_mix (χ := fun z ↦ χ (-z))]
  simp only [blochThree, parityLift, evenThree, oddThree, Matrix.of_apply]
  congr 1
  · simp_rw [mul_sub, mul_left_comm (χ _) ((11 : ℂ) / 612 * _)]
    rw [sum_sub_distrib, phase_diagonal, ← mul_sum,
      sum_addChar_mul_card_inter_links hk, evenHopping]
    push_cast
    ring
  · simp_rw [mul_add, mul_left_comm (χ _) ((5 : ℂ) / 1224 * _)]
    rw [sum_add_distrib, phase_diagonal, ← mul_sum, sum_boundaryGram hk, oddHopping]
    push_cast
    rfl

end LGT.YangMills

end
