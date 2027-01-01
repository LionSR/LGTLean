/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Pentadiagonal.Rates

/-!
# Elimination at a zero of a first difference

Suppose two consecutive values of the first sequence agree. Eliminate the next
two differences using the equations and use the preceding rows to estimate the
same combination in the opposite direction. These elementary inequalities will
be used in the matrix criterion for the question in arXiv:2407.19181v2, lines 883–885.
-/

namespace ManyBody.Pentadiagonal

open Test

variable {n : ℕ} {k i : ℤ} {X Y : Rows} {μ x y f : ℝ}

/-- The two inequalities from the rows at and immediately after a zero difference.
Here `x,y` are the values at the given row and `f` is the next difference of the
second sequence. -/
structure AtZero (X Y : Rows) (i : ℤ) (μ x y f : ℝ) : Prop where
  /-- Eliminate the second forward step in the first equation. -/
  first : N X i * x + h X i * μ * y ≤ (X i).b * μ * f
  /-- Discard the second forward step in the second equation. -/
  second : (Y i).a * f ≤ u Y i * y + μ * x

/-- The combination of the companion sequence from the previous row. -/
def previous (Y : Rows) (i : ℤ) (y f : ℝ) := (Y (i - 1)).a * y + (Y (i - 1)).b * f

namespace AtZero

variable (p : AtZero X Y i μ x y f) (xreg : IsRegular n X) (yreg : IsRegular n Y)
  (b : Bounds n μ k X Y) (hp : 0 < μ) (hi : 0 ≤ i) (hin : i + 2 ≤ n)

include p xreg yreg hp hi hin

theorem value :
    K X Y i * μ * y ≤ ((X i).b * μ ^ 2 - (Y i).a * N X i) * x := by
  have ha := yreg.a i (by omega) (by omega)
  have hb := xreg.b i (by omega) (by omega)
  unfold Test.K
  linarith only [mul_le_mul_of_nonneg_left p.first ha,
    mul_le_mul_of_nonneg_left p.second (mul_nonneg hb hp.le)]

include b

theorem not_start (hx : 0 < x) (hxy : x = y) : False := by
  have h₁ := p.value xreg yreg hp hi hin
  rw [← hxy] at h₁
  have h₂ := mul_lt_mul_of_pos_right (b.K i hi hin) (mul_pos hp hx)
  have h₃ := mul_nonneg (mul_nonneg (yreg.a i (by omega) (by omega))
    (b.N i hi hin)) hx.le
  linarith only [h₁, h₂, h₃]

theorem previous_le :
    K X Y i * μ * previous Y i y f ≤ (T X Y i * μ ^ 2 - U X Y i) * x := by
  have hy : 0 ≤ u Y i :=
    add_nonneg (yreg.s i hi (by omega)).le (mul_nonneg (by norm_num) (yreg.c hi (by omega)))
  have h₁ := p.value xreg yreg hp hi hin
  have h₂ : K X Y i * μ * f ≤ (h X i * μ ^ 2 - u Y i * N X i) * x := by
    unfold Test.K
    linarith only [mul_le_mul_of_nonneg_left p.first hy,
      mul_le_mul_of_nonneg_left p.second (mul_pos (b.h i hi hin) hp).le]
  unfold previous T U
  linarith only [mul_le_mul_of_nonneg_left h₁ (yreg.a (i - 1) (by omega) (by omega)),
    mul_le_mul_of_nonneg_left h₂ (yreg.b (i - 1) (by omega) (by omega))]

theorem previous_weak (hx : 0 < x) :
    K X Y i * previous Y i y f ≤ T X Y i * μ * x := by
  have hy : 0 ≤ u Y i :=
    add_nonneg (yreg.s i hi (by omega)).le (mul_nonneg (by norm_num) (yreg.c hi (by omega)))
  have hU : 0 ≤ U X Y i := mul_nonneg (add_nonneg
    (mul_nonneg (yreg.a (i - 1) (by omega) (by omega)) (yreg.a i (by omega) (by omega)))
    (mul_nonneg (yreg.b (i - 1) (by omega) (by omega)) hy)) (b.N i hi hin)
  apply le_of_mul_le_mul_left _ hp
  linarith only [p.previous_le xreg yreg b hp hi hin, mul_nonneg hU hx.le]

theorem not_next (hi' : 1 ≤ i) (hx : 0 < x)
    (hprev : (X (i - 1)).a * x ≤ 2 * previous Y i y f) : False := by
  have hK := (mul_nonneg hp.le (xreg.b i (by omega) (by omega))).trans (b.K i hi hin).le
  linarith only [mul_le_mul_of_nonneg_left hprev hK, p.previous_weak xreg yreg b hp hi hin hx,
    mul_lt_mul_of_pos_right (b.one i hi' hin) hx]

/-- At later positions, `z` is the coupling times the preceding value of the first
sequence, and `g` is the preceding difference of the second one. -/
theorem not_later (hi' : 1 ≤ i) (hk : k < i) (hx : 0 < x)
    {z g : ℝ} (hz : 0 ≤ z) (hg : 0 ≤ g)
    (hxprev : W X i * μ * x ≤ m X i * z + μ ^ 2 * g)
    (hyprev : z + (Y (i - 1)).diag * g ≤ previous Y i y f) : False := by
  have hK := lt_of_le_of_lt (mul_nonneg hp.le (xreg.b i (by omega) (by omega))) (b.K i hi hin)
  have hd := yreg.diag (i := i - 1) (by omega) (by omega)
  have hm : 0 < m X i := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (xreg.diag (by omega) (by omega))
      (xreg.d _ (by omega) (by omega))) (xreg.a _ (by omega) (by omega))
  rcases le_total (μ ^ 2) (m X i * (Y (i - 1)).diag) with h | h
  · have h₁ : W X i * μ * x ≤ m X i * previous Y i y f := by
      linarith only [hxprev, mul_le_mul_of_nonneg_right h hg,
        mul_le_mul_of_nonneg_left hyprev hm.le]
    linarith only [mul_le_mul_of_nonneg_left h₁ hK.le,
      mul_le_mul_of_nonneg_left (p.previous_weak xreg yreg b hp hi hin hx) hm.le,
      mul_lt_mul_of_pos_right (b.first i hi' hin) (mul_pos hp hx)]
  · have h₁ : (Y (i - 1)).diag * (W X i * μ * x) ≤ μ ^ 2 * previous Y i y f := by
      linarith only [mul_le_mul_of_nonneg_left hxprev hd.le, mul_le_mul_of_nonneg_right h hz,
        mul_le_mul_of_nonneg_left hyprev (sq_nonneg μ)]
    have h₂ := b.after i hk hin
    unfold Test.S at h₂
    linarith only [mul_le_mul_of_nonneg_left h₁ hK.le,
      mul_le_mul_of_nonneg_left (p.previous_le xreg yreg b hp hi hin) hp.le,
      mul_lt_mul_of_pos_right h₂ (mul_pos hp hx)]

end AtZero

end ManyBody.Pentadiagonal
