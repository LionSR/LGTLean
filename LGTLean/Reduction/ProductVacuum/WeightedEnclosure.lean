/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Reduction.ProductVacuum.Symmetry

/-!
# Spectral enclosure with a weighted block norm

A positive weight on each excitation set can favor transitions in one direction.
The diagonal energy is unchanged by this similarity transformation. The bound on
the residual is needed only for the separate input blocks of the given vector.
-/

open ManyBody Finset
open scoped ENNReal

noncomputable section

namespace LGT.ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] (o : Config X) (p : ℝ≥0∞) [Fact (1 ≤ p)]

omit [DecidableEq E] [∀ e, Fintype (X e)] in
theorem weigh_sum {ι : Type*} (w : Finset E → ℝ) (s : Finset ι) (f : ι → Config X → ℂ) :
    weigh o w (∑ i ∈ s, f i) = ∑ i ∈ s, weigh o w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [show weigh o w 0 = 0 by ext; simp [weigh]]
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, weigh_add, ih]

theorem blockNorm_weigh_le_of_support {W : Finset E → ℝ} (hW : ∀ I, 0 ≤ W I)
    {c : ℝ} (hc : 0 ≤ c) {f : Config X → ℂ} (h : ∀ x, f x ≠ 0 → W (excited o x) ≤ c) :
    blockNorm p o (weigh o W f) ≤ c * blockNorm p o f := by
  rw [← Real.norm_of_nonneg hc, ← Complex.norm_real, ← blockNorm_smul]
  refine blockNorm_mono p o fun x ↦ ?_
  rw [weigh, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (hW _), Real.norm_of_nonneg hc]
  by_cases hx : f x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg _)

/-- Every block can have a different allowance `r`. The weights must be positive,
but no lower bound on them occurs in the conclusion. -/
theorem exists_norm_le_of_weighted_blocks {W r : Finset E → ℝ} (hW : ∀ I, 0 < W I)
    (hr : ∀ I, 0 ≤ r I) {f D : Config X → ℂ} (hf : f ≠ 0) (g : Finset E → Config X → ℂ)
    (heq : (fun x ↦ D x * f x) = ∑ I, g I)
    (hg : ∀ I, blockNorm p o (weigh o W (g I)) ≤
      r I * W I * blockNorm p o (part o I f)) :
    ∃ x, f x ≠ 0 ∧ ‖D x‖ ≤ r (excited o x) := by
  have hf' : weigh o W f ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
    exact Function.ne_iff.mpr ⟨x, mul_ne_zero (Complex.ofReal_ne_zero.mpr (hW _).ne') hx⟩
  have h : (fun x ↦ D x * weigh o W f x) = ∑ I, weigh o W (g I) := by
    rw [← weigh_sum, ← heq]
    funext x
    exact mul_left_comm _ _ _
  have hb : blockNorm p o (fun x ↦ D x * weigh o W f x) ≤
      blockNorm p o (weigh o r (weigh o W f)) := by
    rw [h, weigh_weigh, blockNorm_weigh p o (fun I ↦ mul_nonneg (hr I) (hW I).le)]
    refine (blockNorm_sum_le p o _ _).trans (sum_le_sum fun I _ ↦ ?_)
    refine (hg I).trans_eq ?_
    have hp : ∀ x, part o I f x ≠ 0 → excited o x = I :=
      fun _ hx ↦ (ite_ne_right_iff.mp hx).1
    rw [blockNorm_eq_norm p o hp]
    rfl
  obtain ⟨x, hx, hx'⟩ := exists_norm_le_of_blockNorm_le_weigh hf' hr hb
  exact ⟨x, right_ne_zero_of_mul hx, hx'⟩

/-- A block-dependent reference ratio can be applied to the leading part and
to the remainder separately. -/
theorem blockNorm_weigh_le_of_split {W : Finset E → ℝ} (hW : ∀ I, 0 ≤ W I)
    {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (f g : Config X → ℂ)
    (hf : ∀ x, f x ≠ 0 → W (excited o x) ≤ a)
    (hg : ∀ x, f x - g x ≠ 0 → W (excited o x) ≤ b) :
    blockNorm p o (weigh o W f) ≤
      b * blockNorm p o (f - g) + a * blockNorm p o g := by
  have hg' (x : Config X) (h : g x ≠ 0) : W (excited o x) ≤ a := by
    by_cases hx : f x = 0
    · exact (hg _ (by simp [hx, h])).trans hba
    exact hf x hx
  have h' : weigh o W f = weigh o W (f - g) + weigh o W g := by
    rw [← weigh_add, sub_add_cancel]
  rw [h']
  exact (blockNorm_add_le p o _ _).trans
    (add_le_add (blockNorm_weigh_le_of_support o p hW hb hg)
      (blockNorm_weigh_le_of_support o p hW (hb.trans hba) hg'))

end LGT.ProductVacuum
