/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Pentadiagonal.Elimination
import LGTLean.Net.Pentadiagonal.Increasing

/-!
# Increasing solutions are strictly increasing

Let `x`, `y` satisfy the coupled five-diagonal equations with coefficients `X`, `Y`, coupling
`μ > 0` and deformation parameter `θ ∈ [0, 1]` in the rows `0, …, n - 1` (`PartialSolution`).
Suppose that both are increasing in the weak sense of `Rising n k` (`2 |x i| ≤ x k` for `i < k`, and
`x` does not decrease from `k` to `n`), with the same value `x k = y k > 0` at the position `k ≥ 0`.
Suppose also that the coefficients satisfy the inequalities `Bounds n μ k X Y` and, if `k ≠ 0`, that
the diagonal entry of `X` in row `k` is smaller than `μ / 12`. Then `x (i+1) > x i` for `k ≤ i < n`
(`strict_step`).

If `x (i+1) = x i`, then rows `i` and `i + 1` give an upper bound for the combination
`previous Y i (y i) (y (i+1) - y i)`, and the equations in the rows `i - 1` and `i - 2` give a lower
bound for it, which are contradictory by the elimination results for `AtZero`. The positions `i = k`
and `i = k + 1` are treated separately, since the values before `k` may have either sign.

## Main definitions

* `ManyBody.Pentadiagonal.PartialSolution`.

## Main results

* `ManyBody.Pentadiagonal.PartialSolution.strict_step`.
-/

namespace ManyBody.Pentadiagonal

open Test

variable {n : ℕ} {k i : ℤ} {X Y : Rows} {μ θ : ℝ} {x y : ℤ → ℝ}

/-- The sequence `x` vanishes at negative indices and satisfies the difference equation with the
other sequence `y` in the rows `0, …, n - 1`. The last row `n` is omitted. -/
structure PartialSolution (n : ℕ) (μ θ : ℝ) (X : Rows) (x y : ℤ → ℝ) : Prop where
  /-- Entries strictly to the left of the interval are zero. -/
  left : ∀ i, i < 0 → x i = 0
  /-- Equations on the retained rows. -/
  row : ∀ i : ℤ, 0 ≤ i → i < n → Holds X μ θ x y i

namespace PartialSolution

variable (hX : IsRegular n X) (p : PartialSolution n μ θ X x y) (r : Rising n k x)
  (ht : 0 ≤ θ) (ht' : θ ≤ 1) (hi₀ : 0 ≤ i) (hi : k ≤ i) (hin : i + 2 ≤ n)

include hX p r ht ht' hi₀ hi hin

/-- If `x (i+1) = x i` for an increasing solution, then `N x i + h μ y i ≤ b μ (y (i+1) - y i)`. -/
theorem at_zero_first (b : Bounds n μ k X Y) (hz : diff x (i + 1) = 0) :
    N X i * x i + h X i * μ * y i ≤ (X i).b * μ * diff y (i + 1) := by
  have he := p.row i hi₀ (by omega)
  have he' := p.row (i + 1) (by omega) (by omega)
  have h₁ := r.far_nonneg hX ht (show k ≤ i + 1 by omega) (by omega) (by omega)
  have hx : x (i + 1) = x i := sub_eq_zero.mp (by simpa using hz)
  have hc := r.back_lower hX hi hi₀ (by omega)
  have hb := hX.b i (by omega) (by omega)
  have ha := hX.a_pos (i := i + 1) (by omega) (by omega)
  have hs : (X i).b * (X (i + 1)).d ≤ (X (i + 1)).a * ((X i).c - 2 * (X i).d) := by
    rcases hi₀.eq_or_lt with h | h
    · subst i
      simp [hX.start, hX.d_zero, hX.second]
    exact b.side i (by omega) hin
  have h₂ : θ * (X i).b * diff x (i + 2) ≤ (X i).b * diff x (i + 2) :=
    (mul_assoc _ _ _).le.trans (mul_le_of_le_one_left (mul_nonneg hb
      (r.step _ (by omega) hin)) ht')
  unfold Holds at he he'
  rw [hz, mul_zero, zero_add] at he
  have hx' : (X (i + 1)).a * diff x (i + 2) ≤ (X (i + 1)).d * diff x i +
      (X (i + 1)).s * x i + μ * y (i + 1) := by
    rw [show i + 1 + 1 = i + 2 by omega, hz, hx, add_sub_cancel_right] at he'
    linarith only [he', h₁]
  unfold N h
  rw [diff_next]
  linarith only [mul_le_mul_of_nonneg_left hc ha.le,
    mul_le_mul_of_nonneg_left he.ge ha.le, mul_le_mul_of_nonneg_left h₂ ha.le,
    mul_le_mul_of_nonneg_right hs (r.diff_nonneg hi (by omega)),
    mul_le_mul_of_nonneg_left hx' hb]

omit ht ht' hi₀ hi in
/-- If `x (i+1) = x i`, row `i - 1` bounds `a (i-1) x i` by the values of `x` and `y` at `i - 1`. -/
theorem previous_value (h : 1 ≤ i) (him : k ≤ i - 1) (hz : diff x (i + 1) = 0)
    (hx : 0 ≤ x (i - 2)) :
    (X (i - 1)).a * x i ≤ ((X (i - 1)).diag + (X (i - 1)).d) * x (i - 1) +
      μ * y (i - 1) := by
  have he := (p.row (i - 1) (by omega) (by omega)).values
  have heq : x (i + 1) = x i := sub_eq_zero.mp (by simpa using hz)
  rw [sub_add_cancel, show i - 1 + 2 = i + 1 by omega, heq,
    show i - 1 - 1 = i - 2 by omega] at he
  have hd := hX.d (i - 1) (by omega) (by omega)
  have hc : 0 ≤ (X (i - 1)).c - (X (i - 1)).d := by
    linarith only [hd, hX.backward (i - 1) (by omega) (by omega)]
  have hearly := r.earlier_lower him (by omega) (j := i - 1 - 2) (by omega)
  linarith only [he, mul_nonneg hc hx, mul_le_mul_of_nonneg_left hearly hd]

omit ht hi₀ hi in
/-- Row `i - 1` of the equation gives
`μ y (i-1) + diag (i-1) (x (i-1) - x (i-2)) ≤ previous X i (x i) (x (i+1) - x i)`. -/
theorem previous_diff (h : 1 ≤ i) (him : k ≤ i - 1) (hx : 0 ≤ x (i - 2))
    (hf : 0 ≤ diff x (i - 2)) :
    μ * y (i - 1) + (X (i - 1)).diag * diff x (i - 1) ≤ previous X i (x i) (diff x (i + 1)) := by
  have he := p.row (i - 1) (by omega) (by omega)
  unfold Holds at he
  rw [sub_add_cancel, show i - 1 + 2 = i + 1 by omega,
    show i - 1 - 1 = i - 2 by omega] at he
  have hfar := mul_le_of_le_one_left (mul_nonneg (hX.b (i - 1) (by omega) (by omega))
    (r.step (i + 1) (by omega) (by omega))) ht'
  have heq : diff x (i - 1) = x (i - 1) - x (i - 2) := by
    unfold diff
    rw [show i - 1 - 1 = i - 2 by omega]
  rw [heq] at he ⊢
  unfold previous Row.diag
  rw [show diff x i = x i - x (i - 1) from rfl] at he
  have hd := mul_nonneg (hX.d (i - 1) (by omega) (by omega)) hf
  have hs := mul_nonneg (add_nonneg (hX.a (i - 1) (by omega) (by omega))
    (hX.s (i - 1) (by omega) (by omega)).le) hx
  linarith only [he, hfar, hd, hs]

omit ht hi hi₀ in
/-- Row `i - 2` of the equation bounds `μ y (i-2)` by `a (i-2) x (i-1) + b (i-2) x i`. -/
theorem two_back (hk : 0 ≤ k) (h : 1 ≤ i) (hprev : k ≤ i - 2 ∨ (k = 0 ∧ i = 1))
    (hy : y (-1) = 0) :
    μ * y (i - 2) ≤ (X (i - 2)).a * x (i - 1) + (X (i - 2)).b * x i := by
  have ha := hX.a (i - 2) (by omega) (by omega)
  have hb := hX.b (i - 2) (by omega) (by omega)
  have hx₀ := r.nonneg.trans (r.le (i := i - 1) (by omega) (by omega))
  have hx₁ := r.nonneg.trans (r.le (i := i) (by omega) (by omega))
  rcases hprev with hprev | ⟨_, e⟩
  · have hi₂ : 0 ≤ i - 2 := by omega
    have he := p.row (i - 2) hi₂ (by omega)
    unfold Holds at he
    rw [show i - 2 + 1 = i - 1 by omega, sub_add_cancel] at he
    have hback := r.back_nonneg hX hprev hi₂ (by omega)
    have hs := mul_nonneg (hX.s (i - 2) hi₂ (by omega)).le
      (r.nonneg.trans (r.le hprev (by omega)))
    have hfar := mul_le_of_le_one_left
      (mul_nonneg hb (r.step i (by omega) (by omega))) ht'
    have hlow : diff x (i - 1) ≤ x (i - 1) := by
      unfold diff
      rw [show i - 1 - 1 = i - 2 by omega]
      exact sub_le_self _ (r.nonneg.trans (r.le hprev (by omega)))
    linarith only [he, hback, hs, hfar, mul_le_mul_of_nonneg_left hlow ha,
      mul_le_mul_of_nonneg_left (show diff x i ≤ x i from sub_le_self _ hx₀) hb]
  · rw [show i - 2 = -1 by omega, hy, mul_zero]
    rw [show (-1 : ℤ) = i - 2 by omega]
    exact add_nonneg (mul_nonneg ha hx₀) (mul_nonneg hb hx₁)

omit ht hi hi₀ in
/-- If `x (i+1) = x i`, the rows `i - 1` and `i - 2` give
`W μ x i ≤ m (μ x (i-1)) + μ² (y (i-1) - y (i-2))`. -/
theorem earlier_rows (hk : 0 ≤ k) (h : 1 ≤ i) (hprev : k ≤ i - 2 ∨ (k = 0 ∧ i = 1))
    (hy : y (-1) = 0) (hp : 0 < μ) (hz : diff x (i + 1) = 0) :
    W X i * μ * x i ≤ m X i * (μ * x (i - 1)) + μ ^ 2 * diff y (i - 1) := by
  have hx : 0 ≤ x (i - 2) := by
    rcases hprev with hprev | ⟨_, e⟩
    · exact r.nonneg.trans (r.le hprev (by omega))
    · exact (p.left _ (by omega)).ge
  have he := p.previous_value hX r hin h (by omega) hz hx
  have hf := p.two_back hX r ht' hin hk h hprev hy
  unfold diff W m
  rw [show i - 1 - 1 = i - 2 by omega]
  linarith only [mul_le_mul_of_nonneg_left he hp.le, mul_le_mul_of_nonneg_left hf hp.le]

omit ht' hi₀ hi hin in
/-- If `x k = y k`, then `a k * x (k+1) ≤ (2 diag k + μ) x k`. -/
theorem next_bound (hk : 0 ≤ k) (hkn : k < n) (hxy : x k = y k) :
    (X k).a * x (k + 1) ≤ (2 * (X k).diag + μ) * x k := by
  have he := r.step_upper hX ht le_rfl hk hkn (p.row k hk hkn)
  rw [diff_next, ← hxy] at he
  unfold u at he
  unfold Row.diag
  linarith only [he, mul_nonneg (hX.a k (by omega) hkn.le) r.nonneg,
    mul_nonneg (hX.s k hk hkn.le).le r.nonneg]

omit ht hi₀ hi hin in
/-- Row `k` gives `μ y k ≤ previous X (k+1) (x (k+1)) (x (k+2) - x (k+1))`. -/
theorem starts_below (hk : 0 ≤ k) (hkn : k + 1 < n) :
    μ * y k ≤ previous X (k + 1) (x (k + 1)) (diff x (k + 1 + 1)) := by
  have he := p.row k hk (by omega)
  have he' := r.back_nonneg hX le_rfl hk (by omega)
  have hf := mul_le_of_le_one_left (mul_nonneg (hX.b k (by omega) (by omega))
    (r.step (k + 2) (by omega) (by omega))) ht'
  unfold Holds at he
  rw [diff_next] at he
  unfold previous
  rw [add_sub_cancel_right, show k + 1 + 1 = k + 2 by omega]
  linarith only [he, he', hf, mul_nonneg (hX.a k (by omega) (by omega)) r.nonneg,
    mul_nonneg (hX.s k hk (by omega)).le r.nonneg]

omit hin in
/-- For `θ ∈ [0, 1]`, if both sequences are increasing in the sense of `Rising`, with a common value
`x k = y k > 0`, and the coefficients satisfy the inequalities `Bounds`, then `x (i+1) > x i` for
`k ≤ i < n`. If `k ≠ 0`, the inequality `12 diag k < μ` is assumed. -/
theorem strict_step (hY : IsRegular n Y) (q : PartialSolution n μ θ Y y x)
    (ry : Rising n k y) (b : Bounds n μ k X Y) (hp : 0 < μ) (hk : 0 ≤ k)
    (hearly : k ≠ 0 → 12 * (X k).diag < μ) (hxy : x k = y k)
    (hpos : 0 < x k) (hin' : i < n) : 0 < diff x (i + 1) := by
  by_contra! h
  have hz := le_antisymm h (r.step _ (by omega) (by omega))
  have hx := lt_of_lt_of_le hpos (r.le hi hin'.le)
  by_cases hl : i = n - 1
  · have hb : (X i).b = 0 := hl ▸ hX.penult
    have he := p.row i hi₀ hin'
    unfold Holds at he
    rw [hb, hz] at he
    linarith only [he, r.back_nonneg hX hi hi₀ hin'.le, mul_pos (hX.s i hi₀ hin'.le) hx,
      mul_nonneg hp.le (ry.nonneg.trans (ry.le hi hin'.le))]
  have hin : i + 2 ≤ n := by omega
  have az : AtZero X Y i μ (x i) (y i) (diff y (i + 1)) :=
    ⟨p.at_zero_first hX r ht ht' hi₀ hi hin b hz,
      ry.step_upper hY ht hi hi₀ hin' (q.row i hi₀ hin')⟩
  rcases hi.eq_or_lt with rfl | hi'
  · exact az.not_start hX hY b hp hi₀ hin hx hxy
  have h₁ : 1 ≤ i := by omega
  by_cases hnext : k ≠ 0 ∧ i = k + 1
  · obtain ⟨hk', rfl⟩ := hnext
    apply az.not_next hX hY b hp hi₀ hin h₁ hx
    rw [add_sub_cancel_right]
    linarith only [p.next_bound hX r ht hk (by omega) hxy,
      q.starts_below hY ry ht' hk (by omega), mul_le_mul_of_nonneg_right (hearly hk').le
        hpos.le, mul_nonneg (hX.diag hk (by omega)).le hpos.le]
  have hprev : k ≤ i - 2 ∨ (k = 0 ∧ i = 1) := by omega
  have hval : 0 ≤ y (i - 2) := by
    rcases hprev with hprev | ⟨_, e⟩
    · exact ry.nonneg.trans (ry.le hprev (by omega))
    · exact (q.left _ (by omega)).ge
  have hd : 0 ≤ diff y (i - 2) := by
    rcases hprev with hprev | ⟨_, e⟩
    · exact ry.diff_nonneg hprev (by omega)
    · unfold diff
      rw [q.left _ (by omega), q.left _ (by omega)]
      exact sub_nonneg.mpr le_rfl
  exact az.not_later hX hY b hp hi₀ hin h₁ hi' hx
    (mul_nonneg hp.le (r.nonneg.trans (r.le (i := i - 1) (by omega) (by omega))))
    (ry.diff_nonneg (i := i - 1) (by omega) (by omega))
    (p.earlier_rows hX r ht' hin hk h₁ hprev (q.left _ (by omega)) hp hz)
    (q.previous_diff hY ry ht' hin h₁ (by omega) hval hd)

end PartialSolution

end ManyBody.Pentadiagonal
