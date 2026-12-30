/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.DualWeights.CubicalDiagonal

/-!
# A lower bound for every smoothing

Freeze the original matching `X` off a set `s`. On `s` the complete Haar
projector can equally be written with `Y` first. In this second basis
`X = (Y + (N X - Y))/N` is a **positive** linear combination. Thus the
frozen projectors have nonnegative coefficients too. Drop the traceless
summand on `s`, using positivity for arbitrary states of the ends in the
complementary cube coloring. What remains is the selected smoothing.
-/

open Finset
open scoped ComplexOrder

noncomputable section

namespace LGT.DualWeights.Cubical

variable {L N : ℕ}

/-- Coefficients in the basis with the two cube colors interchanged.
At frozen links both states at each end receive the same coefficient. -/
private def dual (N : ℕ) (p : Pattern) (s full : Bool) (b : Bool × Bool) : ℂ :=
  if s then
    if b = (false, false) then 1
    else if full && b == (true, true) then ((N : ℂ) ^ 2 - 1)⁻¹ else 0
  else ((N : ℂ) ^ (2 * singular p))⁻¹

private theorem dual_bounds (hN : 2 ≤ N) (p : Pattern) (s : Bool) (b : Bool × Bool) :
    0 ≤ dual N p s false b ∧ dual N p s false b ≤ dual N p s true b := by
  have hd : 0 < (N : ℂ) ^ 2 - 1 := sub_pos.mpr
    (by exact_mod_cast (show 1 < N ^ 2 by nlinarith))
  rcases b with ⟨a,b⟩
  cases s <;> cases a <;> cases b <;> simp [dual] <;> positivity

private theorem dual_eq (hN : 2 ≤ N) (p : Pattern) (s full : Bool) (x y : Fin 4 → Fin N) :
    (∑ b, dual N p s full b * endsValue (reverse p) x y b) =
      if full then projector p s x y else
        endTensor (smooth p s) false x * endTensor (smooth p s) false y := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hd : (N : ℂ) ^ 2 - 1 ≠ 0 := (sub_pos.mpr
    (by exact_mod_cast (show 1 < N ^ 2 by nlinarith) : (1 : ℂ) < N ^ 2)).ne'
  cases p with
  | four i =>
    cases s <;> cases full <;> cases i <;>
      simp [Fintype.sum_prod_type, dual, projector, endsValue, channel, smooth, reverse,
        singular, pairs, endTensor, choices, LoopPolynomial.Choices.choose,
        LoopPolynomial.value] <;> field_simp <;> ring
  | _ =>
    cases s <;> cases full <;>
      simp [Fintype.sum_prod_type, dual, projector, endsValue, channel, smooth, reverse,
        singular, pairs]

private theorem link_opposite (h : Region L) (e : Link 3 L) :
    linkPattern (opposite h) e = reverse (linkPattern h e) := by
  have hr : ringColors (opposite h) e = fun i ↦ !ringColors h e i := by
    rw [ringColors, atSite_opposite]
    rfl
  unfold linkPattern
  rw [hr]
  generalize ringColors h e = r
  simp only [pattern]
  cases r 0 <;> cases r 1 <;> cases r 2 <;> cases r 3 <;> rfl

variable [NeZero L]

private theorem dual_sum (hN : 2 ≤ N) (h : Region L) (s : Link 3 L → Bool) (full : Bool) :
    (∑ q : Ends L, (∏ e, dual N (linkPattern h e) (s e) full (q e)) *
      endSum N (opposite h) q) =
      if full then restricted N h s else (N : ℂ) ^ loopPower h (both s) := by
  unfold endSum
  simp_rw [mul_sum]
  rw [sum_comm]
  have he (c : Colors L N) :
      (∑ q : Ends L, (∏ e, dual N (linkPattern h e) (s e) full (q e)) *
        ∏ e, endsValue (linkPattern (opposite h) e) (endColors c e false)
          (endColors c e true) (q e)) =
        ∏ e, if full then projector (linkPattern h e) (s e) (endColors c e false)
            (endColors c e true) else
          endTensor (smooth (linkPattern h e) (s e)) false (endColors c e false) *
          endTensor (smooth (linkPattern h e) (s e)) false (endColors c e true) := by
    simp_rw [link_opposite, ← dual_eq hN]
    simp only [prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib]
  simp_rw [he]
  cases full
  · exact sum_smooth hN h (both s)
  · rfl

/-- Any smoothing bounds the restricted state sum from below. -/
theorem smoothing_le_restricted (hN : 2 ≤ N) (h : Region L) (s : Link 3 L → Bool) :
    (N : ℂ) ^ loopPower h (both s) ≤ restricted N h s := by
  have h₀ := dual_sum hN h s false
  have h₁ := dual_sum hN h s true
  simp only [Bool.false_eq_true, ite_false, ite_true] at h₀ h₁
  rw [← h₀, ← h₁]
  exact sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right
    (prod_le_prod₀ (fun _ _ ↦ (dual_bounds hN _ _ _).1) fun _ _ ↦ (dual_bounds hN _ _ _).2)
    (endSum_nonneg hN _ _)

/-- **Every choice of a pairing at each singular link gives a lower bound.**
The power is the number of remaining color loops, including the dummy corners. -/
theorem smoothing_le (hN : 2 ≤ N) (h : Region L) (s : Link 3 L → Bool) :
    (N : ℝ) ^ loopPower h (both s) ≤ scaledWeight N h := by
  have hr := Complex.conj_eq_iff_re.mp
    (Complex.conj_eq_iff_im.mpr (Complex.pos_iff.mp (weight_boundary_pos hN h)).2.symm)
  rw [scaledWeight, ← Complex.real_le_real, Complex.ofReal_mul, hr, Complex.ofReal_pow,
    Complex.ofReal_pow, Complex.ofReal_natCast]
  exact (smoothing_le_restricted hN h s).trans (restricted_le hN h s)

end LGT.DualWeights.Cubical
