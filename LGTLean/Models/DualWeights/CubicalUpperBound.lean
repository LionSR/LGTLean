/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.CubicalNorm
import LGTLean.Models.DualWeights.CubicalLowerBound
import LGTLean.Net.GraphCauchySchwarz

/-!
# An upper bound in terms of area

Apply graph Cauchy–Schwarz to the weighted vertex tensors and use the
local norm bound. Every face is seen at four corners and every singular
link at two sites, giving `W³ N^(2A) ≤ 2^S` for an interface of area `A`
with `S` four-strand links.
-/

open Finset
open scoped ComplexOrder

noncomputable section

namespace LGT.DualWeights.Cubical

variable {L N : ℕ}

private def port (v : TorusSite 3 L) (a : Arm) : Link 3 L :=
  (if a.2 then v - torusUnit a.1 else v, a.1)

private theorem twoEnds (hL : 2 ≤ L) : GraphCauchySchwarz.TwoEnds
    (P := fun _ ↦ Arm) (port (L := L)) := by
  have : Fact (1 < L) := ⟨hL⟩
  rintro ⟨v, a⟩
  refine ⟨v, (a, false), v + torusUnit a, (a, true), ?_, ?_⟩
  · intro h
    have := congrFun h a
    simp [torusUnit] at this
  · rintro w ⟨b, t⟩
    by_cases hb : b = a
    · subst b
      cases t <;> simp [port, sub_eq_iff_eq_add, Sigma.mk.injEq]
    · cases t <;> simp [port, hb, Sigma.mk.injEq]

private theorem scale_coefficient (hN : 2 ≤ N) (p : Pattern) (s : Bool) :
    (N : ℂ) ^ pairs p * ((N : ℂ) ^ 2 - 1) * coefficient N p s = legWeight N p s := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hd : (N : ℂ) ^ 2 - 1 ≠ 0 := (sub_pos.mpr
    (by exact_mod_cast (show 1 < N ^ 2 by nlinarith) : (1 : ℂ) < N ^ 2)).ne'
  cases s <;> cases p <;> simp [coefficient, pairs, legWeight] <;> field_simp

variable [NeZero L]

private theorem prod_legs (hN : 2 ≤ N) (h : Region L) (s : Link 3 L → Bool) :
    (∏ v, Real.sqrt (∏ a, legWeight N (pattern (sectors (atSite h v) a)) (localLabels s v a))) =
      ∏ e, legWeight N (pattern (ringColors h e)) (s e) := by
  rw [← Real.sqrt_prod _ (fun v _ ↦ prod_nonneg fun a _ ↦ legWeight_nonneg hN _ _), ← prod_ends]
  have he (e : Link 3 L) :
      sectors (atSite h (e.1 + torusUnit e.2)) (e.2, true) = ringColors h e := by
    rw [← ringColors_column, add_sub_cancel_right]
  simp only [he, show ∀ e : Link 3 L, sectors (atSite h e.1) (e.2, false) = ringColors h e
    from fun _ ↦ rfl, localLabels, ite_true, Bool.false_eq_true, ite_false,
    add_sub_cancel_right, Prod.mk.eta, ← sq, prod_pow]
  exact Real.sqrt_sq (prod_nonneg fun _ _ ↦ legWeight_nonneg hN _ _)

private theorem prod_scaled (hN : 2 ≤ N) (h : Region L) (s : Link 3 L → Bool) :
    (N : ℂ) ^ (2 * area h) * ((N : ℂ) ^ 2 - 1) ^ (3 * Fintype.card (TorusSite 3 L)) *
      (∏ e, coefficient N (pattern (ringColors h e)) (s e)) =
      ∏ e, (legWeight N (pattern (ringColors h e)) (s e) : ℂ) := by
  have he : 3 * Fintype.card (TorusSite 3 L) = Fintype.card (Link 3 L) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
  rw [← sum_pairs, ← prod_pow_eq_pow_sum, he, ← card_univ, ← prod_const,
    ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun _ _ ↦ scale_coefficient hN _ _

theorem weighted_sum (hN : 2 ≤ N) (h : Region L) :
    ((N : ℝ) ^ 2 - 1) ^ (3 * Fintype.card (TorusSite 3 L)) *
      ((N : ℝ) ^ normalPower h * (weight N (boundary h true) (boundary h false)).re) =
      ∑ s : Link 3 L → Bool, ∏ v, weightedVertex N (atSite h v) (localLabels s v) := by
  have hr := Complex.conj_eq_iff_re.mp
    (Complex.conj_eq_iff_im.mpr (Complex.pos_iff.mp (weight_boundary_pos hN h)).2.symm)
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  apply Complex.ofReal_injective
  simp only [weightedVertex, prod_mul_distrib, prod_legs hN, Complex.ofReal_sum,
    Complex.ofReal_prod, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_one, hr, vertex_real hN]
  rw [boundary_formula hN, mul_sum, mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← prod_scaled hN h s, normalPower, pow_add, channelWeight, prod_padding]
  field_simp

private theorem product_bound (hN : 2 ≤ N) (hL : 2 ≤ L) (h : Region L) :
    ((N : ℝ) ^ normalPower h * (weight N (boundary h true) (boundary h false)).re) ^ 2 ≤
      2 ^ (∑ v, binaryPower (atSite h v)) * (N : ℝ) ^ (∑ v, colorPower (atSite h v)) := by
  have hw : |∑ s : Link 3 L → Bool, ∏ v, weightedVertex N (atSite h v) (localLabels s v)| ≤
      ∏ v, Real.sqrt (∑ z, weightedVertex N (atSite h v) z ^ 2) :=
    GraphCauchySchwarz.abs_sum_prod_le _ (twoEnds hL) (fun v ↦ weightedVertex N (atSite h v))
  have hs := pow_le_pow_left₀ (abs_nonneg _) hw 2
  rw [sq_abs, ← weighted_sum hN, mul_pow, ← prod_pow] at hs
  have hd : 0 < (N : ℝ) ^ 2 - 1 := sub_pos.mpr
    (by exact_mod_cast (show 1 < N ^ 2 by nlinarith))
  apply (mul_le_mul_iff_right₀ (pow_pos (pow_pos hd (3 * Fintype.card (TorusSite 3 L))) 2)).mp
  refine hs.trans ?_
  have he : (((N : ℝ) ^ 2 - 1) ^ (3 * Fintype.card (TorusSite 3 L))) ^ 2 =
      ∏ _v : TorusSite 3 L, ((N : ℝ) ^ 2 - 1) ^ 6 := by
    rw [prod_const, card_univ, ← pow_mul, ← pow_mul]
    ring
  rw [he, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun v _ ↦ ?_
  rw [Real.sq_sqrt (sum_nonneg fun _ _ ↦ by positivity)]
  exact vertex_norm_le hN _

private theorem power_bounds (h : Region L) :
    3 * (∑ v, binaryPower (atSite h v)) ≤ 2 * singularLinks h ∧
    3 * (∑ v, colorPower (atSite h v)) + 4 * area h ≤ 6 * normalPower h := by
  have hb (x : Star) : 3 * binaryPower x ≤ ∑ a, singular (pattern (sectors x a)) := by
    have hsg (p : Pattern) : pairs p ≤ 1 + singular p := by
      cases p <;> simp [singular, pairs]
    have hi := sum_le_sum (s := univ) fun a _ ↦ hsg (pattern (sectors x a))
    rw [← incidence_eq_sum, sum_add_distrib, sum_const, card_univ,
      show Fintype.card Arm = 6 by decide, smul_eq_mul] at hi
    unfold binaryPower
    omega
  have hc (x : Star) : 3 * colorPower x + 4 * incidence x ≤ 72 := by
    unfold colorPower
    have := incidence_le x
    omega
  have h₁ := sum_le_sum (s := univ) fun v _ ↦ hb (atSite h v)
  have h₂ := sum_le_sum (s := univ) fun v _ ↦ hc (atSite h v)
  rw [← mul_sum, sum_patterns] at h₁
  simp only [sum_const, card_univ, smul_eq_mul, sum_add_distrib, ← mul_sum, sum_incidence] at h₂
  unfold singularLinks
  have := normalPower_add h
  omega

/-- **Upper bound with an intersection correction.** A factor of two in
the cubed weight per link where four faces meet. -/
theorem weight_upper_singular (hN : 2 ≤ N) (hL : 2 ≤ L) (h : Region L) :
    (N : ℝ) ^ (2 * area h) * (weight N (boundary h true) (boundary h false)).re ^ 3 ≤
      2 ^ singularLinks h := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : 0 < (N : ℝ) := by linarith
  have hw := (Complex.pos_iff.mp (weight_boundary_pos hN h)).1
  obtain ⟨hb, hc⟩ := power_bounds h
  have hs := pow_le_pow_left₀ (by positivity) (product_bound hN hL h) 3
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  apply (mul_le_mul_iff_right₀ (pow_pos hp (6 * normalPower h))).mp
  refine le_trans (le_of_eq ?_) (le_trans
    (mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ N ^ (4 * area h))) ?_)
  · ring
  rw [mul_pow, mul_left_comm, ← pow_mul, ← pow_mul, ← pow_add, mul_comm _ ((_ : ℝ) ^ 2),
    ← pow_mul]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) (pow_le_pow_right₀ hn
    (by omega)) (by positivity) (by positivity)

/-- **Area upper bound.** The weight of any outward cubical boundary is at
most `(2/N²)^(A/3)`, uniformly in the shape and number of components. -/
theorem weight_upper_area (hN : 2 ≤ N) (hL : 2 ≤ L) (h : Region L) :
    (N : ℝ) ^ (2 * area h) * (weight N (boundary h true) (boundary h false)).re ^ 3 ≤
      2 ^ area h :=
  (weight_upper_singular hN hL h).trans (pow_le_pow_right₀ (by norm_num) (singularLinks_le h))

end LGT.DualWeights.Cubical
