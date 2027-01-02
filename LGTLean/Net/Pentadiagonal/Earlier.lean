/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Pentadiagonal.ZeroDifference
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max

/-!
# Solutions before the position of comparison

Let `x`, `y` satisfy the coupled five-diagonal equations with coefficients `X`, `Y` and coupling
`μ > 0` in the rows `0, …, n - 1`, and let `0 ≤ k < n` be a position. Suppose, if `k ≠ 0`, that
`12 diag i < μ` for the diagonal entries of both matrices in the rows `0 ≤ i ≤ k`. In row `i < k`
the equation then expresses `y i` by values of `x` at indices at most `i + 2`, with small
coefficients. This gives two statements with `x k = y k`.

* At the deformation parameter `θ = 0`, where the value `x (i+2)` does not occur, `2 |x i| ≤ x k`
  for all `i < k` if `x k ≥ 0` (`left_of_zero`). This follows from a maximum principle for the two
  sequences.
* For every `θ ∈ [0, 1]`, if `x` is increasing in the weak sense of `Rising n k` and `x k > 0`, then
  `2 |y i| < x k` for `0 ≤ i < k` (`before_strict`). Here the value `x (k+1)` occurs in row `k - 1`
  and has to be estimated.

## Main results

* `ManyBody.Pentadiagonal.PartialSolution.left_of_zero`,
  `ManyBody.Pentadiagonal.PartialSolution.before_strict`.
-/

namespace ManyBody.Pentadiagonal

variable {n : ℕ} {k i : ℤ} {X Y : Rows} {μ θ M B : ℝ} {x y : ℤ → ℝ}

private theorem abs_mul_bound {r z : ℝ} (hr : 0 ≤ r) (hz : |z| ≤ M) :
    -(r * M) ≤ r * z ∧ r * z ≤ r * M := by
  rw [← abs_le, abs_mul, abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left hz hr

/-- If `|x j| ≤ M` for `j ≤ i + 1` and the term with `x (i+2)` is at most `θ b M + B`, then
`μ |y i| ≤ 2 diag i * M + B`. -/
theorem Holds.bound (e : Holds X μ θ x y i) (hX : IsRegular n X) (hi : 0 ≤ i) (hin : i < n)
    (hp : 0 < μ) (ht : 0 ≤ θ) (ht' : θ ≤ 1) (hm : 0 ≤ M)
    (hb : ∀ j, j ≤ i + 1 → |x j| ≤ M)
    (hfar : θ * (X i).b * |x (i + 2)| ≤ θ * (X i).b * M + B) :
    μ * |y i| ≤ 2 * (X i).diag * M + B := by
  have hd := hX.d i hi hin.le
  have hc : 0 ≤ (X i).c - (X i).d := by linarith only [hd, hX.backward i hi hin.le]
  have hb₀ := hX.b i (by omega) hin.le
  have ha : 0 ≤ (X i).a - θ * (X i).b := by
    linarith only [hX.forward i hi hin, mul_le_of_le_one_left hb₀ ht']
  obtain ⟨hl, hu⟩ := abs_mul_bound (hX.diag hi hin.le).le (hb i (by omega))
  obtain ⟨hl₁, hu₁⟩ := abs_mul_bound ha (hb (i + 1) le_rfl)
  obtain ⟨hl₂, hu₂⟩ := abs_mul_bound hc (hb (i - 1) (by omega))
  obtain ⟨hl₃, hu₃⟩ := abs_mul_bound hd (hb (i - 2) (by omega))
  rw [← abs_of_nonneg (mul_nonneg ht hb₀), ← abs_mul, abs_le,
    abs_of_nonneg (mul_nonneg ht hb₀)] at hfar
  rw [← abs_of_pos hp, ← abs_mul, abs_le]
  have hv := e.values
  have hs := mul_nonneg (hX.s i hi hin.le).le hm
  unfold Row.diag at hv hl hu ⊢
  constructor <;> linarith only [hv, hs, hl, hu, hl₁, hu₁, hl₂, hu₂, hl₃, hu₃, hfar.1, hfar.2]

namespace PartialSolution

variable (hX : IsRegular n X) (p : PartialSolution n μ θ X x y) (hk : 0 ≤ k) (hkn : k < n)
  (hp : 0 < μ) (early : k ≠ 0 → ∀ i, 0 ≤ i → i ≤ k → 12 * (X i).diag < μ)

include hX p hk hkn hp early

omit hk in
/-- At `θ = 0`, if `|x j| ≤ M` for all `j ≤ k`, then `2 |y i| ≤ M` for `0 ≤ i < k`. -/
theorem before_zero (ht : θ = 0) (hm : 0 ≤ M) (hb : ∀ j, j ≤ k → |x j| ≤ M)
    (hi : 0 ≤ i) (hi' : i < k) : 2 * |y i| ≤ M := by
  have hv := (p.row i hi (by omega)).bound hX hi (by omega) hp
    (by rw [ht]) (by rw [ht]; norm_num) hm (fun j hj ↦ hb j (by omega)) (B := 0) (by simp [ht])
  apply le_of_mul_le_mul_left _ hp
  linarith only [hv, mul_le_mul_of_nonneg_right (early (by omega) i hi hi'.le).le hm,
    mul_nonneg (hX.diag hi (by omega)).le hm]

/-- For `θ ∈ [0, 1]`, if `x` is increasing in the sense of `Rising n k` and `x k = y k > 0`, then
`2 |y i| < x k` for `0 ≤ i < k`. -/
theorem before_strict (ht : 0 ≤ θ) (ht' : θ ≤ 1) (r : Rising n k x)
    (hxy : x k = y k) (hpos : 0 < x k) (hi₀ : 0 ≤ i) (hi : i < k) : 2 * |y i| < x k := by
  have hb (j : ℤ) (hj : j ≤ k) : |x j| ≤ x k := by
    rcases hj.eq_or_lt with rfl | h
    · exact (abs_of_pos hpos).le
    linarith only [r.before j h, hpos]
  have hk' : k ≠ 0 := by omega
  have hf : θ * (X i).b * |x (i + 2)| ≤ θ * (X i).b * x k + (2 * (X k).diag + μ) * x k / 4 := by
    have hc := mul_nonneg ht (hX.b i (by omega) (by omega))
    by_cases h : i = k - 1
    · subst i
      rw [show k - 1 + 2 = k + 1 by omega, abs_of_nonneg
        (r.nonneg.trans (r.le (by omega) (by omega)))]
      have hs : 4 * (θ * (X (k - 1)).b) ≤ (X k).a := by
        linarith only [hX.small k (by omega) hkn, hX.b k (by omega) hkn.le,
          mul_le_of_le_one_left (hX.b (k - 1) (by omega) (by omega)) ht']
      linarith only [p.next_bound hX r ht hk hkn hxy,
        mul_le_mul_of_nonneg_right hs (r.nonneg.trans (r.le (i := k + 1) (by omega) (by omega))),
        mul_nonneg hc hpos.le]
    have hd := hX.diag hk hkn.le
    exact (mul_le_mul_of_nonneg_left (hb _ (by omega)) hc).trans
      (le_add_of_nonneg_right (by positivity))
  have hv := (p.row i hi₀ (by omega)).bound hX hi₀ (by omega) hp ht ht' hpos.le
    (fun j hj ↦ hb j (by omega)) hf
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hv, mul_lt_mul_of_pos_right (early hk' i hi₀ hi.le) hpos,
    mul_lt_mul_of_pos_right (early hk' k hk le_rfl) hpos, mul_pos hp hpos]

/-- At `θ = 0`, two coupled solutions with `x k = y k ≥ 0` satisfy `2 |x i| ≤ x k` for all
`i < k`. -/
theorem left_of_zero (hY : IsRegular n Y) (q : PartialSolution n μ θ Y y x)
    (early' : k ≠ 0 → ∀ i, 0 ≤ i → i ≤ k → 12 * (Y i).diag < μ)
    (ht : θ = 0) (hxy : x k = y k) (hpos : 0 ≤ x k) :
    ∀ i, i < k → 2 * |x i| ≤ x k := by
  let f (i : ℤ) := max |x i| |y i|
  obtain ⟨j, hj, hj'⟩ := Finset.exists_max_image (Finset.Icc 0 k) f
    ⟨k, Finset.mem_Icc.mpr ⟨hk, le_rfl⟩⟩
  have hm : 0 ≤ f j := (abs_nonneg (x j)).trans (le_max_left _ _)
  have he (l : ℤ) (hl : l ≤ k) : f l ≤ f j := by
    rcases lt_or_ge l 0 with h | h
    · simp [f, p.left l h, q.left l h]
    exact hj' l (Finset.mem_Icc.mpr ⟨h, hl⟩)
  have hx (l : ℤ) (hl : l ≤ k) : |x l| ≤ f j := (le_max_left _ _).trans (he l hl)
  have hy (l : ℤ) (hl : l ≤ k) : |y l| ≤ f j := (le_max_right _ _).trans (he l hl)
  have hmax : f j ≤ x k := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hj
    rcases h₂.eq_or_lt with rfl | h
    · simp [f, ← hxy, abs_of_nonneg hpos]
    have h₃ := p.before_zero hX hkn hp early ht hm hx h₁ h
    have h₄ := q.before_zero hY hkn hp early' ht hm hy h₁ h
    rcases max_choice |x j| |y j| with heq | heq <;>
      unfold f at h₃ h₄ ⊢ <;> linarith only [heq, h₃, h₄, hpos]
  intro i hi
  rcases lt_or_ge i 0 with h | h
  · simpa [p.left _ h] using hpos
  exact (q.before_zero hY hkn hp early' ht hm hy h hi).trans hmax

end PartialSolution

end ManyBody.Pentadiagonal
