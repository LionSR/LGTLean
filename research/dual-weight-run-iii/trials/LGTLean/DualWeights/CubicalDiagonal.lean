/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.DualWeights.CubicalSmooth
import LGTLean.DualWeights.CubicalLowerBound

/-!
# Restricting the Haar projector to a set of links

Keep the complete two-channel projector at the selected links and just
the first summand elsewhere. In the positive representation this is a
partial sum. We remove the common power of the rank once and for all.
-/

open Finset
open scoped ComplexOrder

noncomputable section

namespace LGT.DualWeights.Cubical

variable {L N : ℕ}

/-- Haar projector multiplied by `N^pairs`, with an option to drop the
traceless summand. -/
def projector (p : Pattern) (s : Bool) (x y : Fin 4 → Fin N) : ℂ :=
  endsValue p x y (false, false) +
    if s then endsValue p x y (true, true) / ((N : ℂ) ^ 2 - 1) else 0

private theorem projector_eq (hN : 2 ≤ N) (p : Pattern) (x y : Fin 4 → Fin N) :
    projector p true x y = (N : ℂ) ^ pairs p * linkTensor p x y := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hd : (N : ℂ) ^ 2 - 1 ≠ 0 := (sub_pos.mpr
    (by exact_mod_cast (show 1 < N ^ 2 by nlinarith) : (1 : ℂ) < N ^ 2)).ne'
  cases p <;> simp [projector, linkTensor, coefficient, pairs, endsValue, channel,
    singular] <;> field_simp
  ring

private theorem projector_choices (N : ℕ) (p : Pattern) (s : Bool) (x y : Fin 4 → Fin N) :
    projector p s x y = ∑ b : Bool,
      if b ≤ s then endsValue p x y (b, b) / ((N : ℂ) ^ 2 - 1) ^ b.toNat else 0 := by
  have h : ¬true ≤ false := by decide
  cases s <;> simp [projector, h, add_comm]

variable [NeZero L]

/-- Number of marks in a selection, including any invalid marks. -/
def marks (s : Link 3 L → Bool) := ∑ e, (s e).toNat

/-- Restrict the projector at every link according to `s`. -/
def restricted (N : ℕ) (h : Region L) (s : Link 3 L → Bool) : ℂ :=
  ∑ c : Colors L N, ∏ e,
    projector (linkPattern h e) (s e) (endColors c e false) (endColors c e true)

theorem restricted_eq (N : ℕ) (h : Region L) (s : Link 3 L → Bool) :
    restricted N h s =
      ∑ b with b ≤ s, endSum N h (both b) / ((N : ℂ) ^ 2 - 1) ^ marks b := by
  simp only [restricted, projector_choices, prod_univ_sum, Fintype.piFinset_univ,
    prod_ite_zero, mem_univ, forall_true_left, prod_div_distrib, prod_pow_eq_pow_sum,
    marks, endSum, sum_div, both]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun _ _ ↦ ?_
  simp only [sum_filter, Pi.le_def]

theorem restricted_full (hN : 2 ≤ N) (h : Region L) :
    restricted N h (fun _ ↦ true) =
      (N : ℂ) ^ normalPower h * weight N (boundary h true) (boundary h false) := by
  unfold restricted
  simp only [projector_eq hN, prod_mul_distrib, linkPattern, prod_pow_eq_pow_sum, sum_pairs,
    ← mul_sum, ← integrate_links hN, prod_padding, normalPower, pow_add]
  ring

theorem restricted_le (hN : 2 ≤ N) (h : Region L) (s : Link 3 L → Bool) :
    restricted N h s ≤
      (N : ℂ) ^ normalPower h * weight N (boundary h true) (boundary h false) := by
  have hd : 0 < (N : ℂ) ^ 2 - 1 := sub_pos.mpr
    (by exact_mod_cast (show 1 < N ^ 2 by nlinarith))
  rw [← restricted_full hN, restricted_eq, restricted_eq]
  refine sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ (fun _ ↦ ?_)) fun b _ _ ↦
    div_nonneg (endSum_nonneg hN h _) (pow_nonneg hd.le _)
  exact fun _ _ _ ↦ Bool.le_true _

/-- The weight with the common normalization removed. -/
def scaledWeight (N : ℕ) (h : Region L) :=
  (N : ℝ) ^ normalPower h * (weight N (boundary h true) (boundary h false)).re

theorem scaledWeight_eq (hN : 2 ≤ N) (h : Region L) :
    scaledWeight N h =
      ∑ b, (endSum N h (both b)).re / ((N : ℝ) ^ 2 - 1) ^ marks b := by
  have hr := Complex.conj_eq_iff_re.mp
    (Complex.conj_eq_iff_im.mpr (Complex.pos_iff.mp (weight_boundary_pos hN h)).2.symm)
  have he (b : Ends L) : ((endSum N h b).re : ℂ) = endSum N h b :=
    Complex.conj_eq_iff_re.mp
      (Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp (endSum_nonneg hN h b)).2.symm)
  apply Complex.ofReal_injective
  simp only [scaledWeight, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, hr, he,
    ← restricted_full hN, restricted_eq]
  rw [sum_filter_of_ne (fun _ _ _ _ ↦ Bool.le_true _)]

end LGT.DualWeights.Cubical
