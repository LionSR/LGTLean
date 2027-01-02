/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Pentadiagonal.Earlier

/-!
# Solutions with equal values at one position

`Coupled n μ θ k P z` says that two sequences `z false`, `z true` satisfy the coupled five-diagonal
equations with coefficients `P`, coupling `μ` and deformation parameter `θ` in the rows
`0, …, n - 1`, and that their values at the position `k` agree. Under the inequalities
`Certificate n μ k P` on the coefficients the following holds.

* For `θ = 0`, if the common value is nonnegative, both sequences are increasing in the sense of
  `Rising n k`: `2 |x i| ≤ x k` for `i < k`, and `x` does not decrease from `k` to `n`
  (`Coupled.initial`).
* For `θ ≥ 0`, if both sequences are increasing in this sense and the common value is zero, they
  vanish on `0, …, n` (`Coupled.zero`).
* An increasing sequence `x` with `x k > 0` does not satisfy the equation in the last row `n` if
  `y n ≥ 0`: there the forward terms vanish, and the remaining ones are nonnegative with `s x n > 0`
  (`Rising.not_last`).

## Main definitions

* `ManyBody.Pentadiagonal.Coupled`.

## Main results

* `ManyBody.Pentadiagonal.Coupled.initial`, `ManyBody.Pentadiagonal.Coupled.zero`,
  `ManyBody.Pentadiagonal.Rising.not_last`.
-/

namespace ManyBody.Pentadiagonal

variable {n : ℕ} {k i : ℤ} {X Y : Rows} {μ θ : ℝ} {x y : ℤ → ℝ}

/-- At `θ = 0`, if both sequences are increasing up to `i`, the first one is increasing up to
`i + 1`. -/
theorem PartialSolution.extend (p : PartialSolution n μ 0 X x y) (hX : IsRegular n X)
    (hp : 0 < μ) (r : Rising i.toNat k x) (ry : Rising i.toNat k y)
    (hi : k ≤ i) (hi₀ : 0 ≤ i) (hin : i < n) :
    Rising (i + 1).toNat k x := by
  refine ⟨r.nonneg, r.before, ?_⟩
  intro j hj hj'
  by_cases he : j ≤ i
  · exact r.step j hj (by omega)
  have heq : j = i + 1 := by omega
  rw [heq]
  have h := p.row i hi₀ hin
  have hd := mul_nonneg (hX.d i hi₀ hin.le) (r.prev_diff hi (by omega))
  have hc := mul_nonneg (sub_nonneg.mpr (hX.backward i hi₀ hin.le)) (r.diff_nonneg hi (by omega))
  have hs := mul_nonneg (hX.s i hi₀ hin.le).le (r.nonneg.trans (r.le hi (by omega)))
  have hy := mul_nonneg hp.le (ry.nonneg.trans (ry.le hi (by omega)))
  apply nonneg_of_mul_nonneg_right _ (hX.a_pos hi₀ hin)
  unfold Holds at h
  linarith only [h, hd, hc, hs, hy]

/-- If an increasing solution vanishes up to `i`, and the other sequence vanishes at `i`, the
solution vanishes at `i + 1`. -/
theorem PartialSolution.extend_zero (p : PartialSolution n μ θ X x y) (hX : IsRegular n X)
    (ht : 0 ≤ θ) (r : Rising n k x) (hi : k ≤ i) (hi₀ : 0 ≤ i) (hin : i < n)
    (hx : ∀ j, j ≤ i → x j = 0) (hy : y i = 0) :
    ∀ j, j ≤ i + 1 → x j = 0 := by
  intro j hj
  by_cases he : j ≤ i
  · exact hx _ he
  have h := p.row i hi₀ hin
  have hf := r.far_nonneg hX ht hi hi₀ hin
  have hd : diff x i = 0 := by simp [diff, hx i le_rfl, hx (i - 1) (by omega)]
  have hd' : diff x (i - 1) = 0 := by
    simp [diff, hx (i - 1) (by omega), hx (i - 1 - 1) (by omega)]
  unfold Holds at h
  rw [hd, hd', hx i le_rfl, hy] at h
  have hz : diff x (i + 1) = 0 := by
    refine le_antisymm ?_ (r.step _ (by omega) (by omega))
    apply le_of_mul_le_mul_left _ (hX.a_pos hi₀ hin)
    linarith only [hf, h]
  rw [diff_next, hx i le_rfl, sub_zero] at hz
  exact (show j = i + 1 by omega).symm ▸ hz

/-- An increasing sequence `x` with `x k > 0` does not satisfy the equation in the last row if
`y n ≥ 0`. -/
theorem Rising.not_last (r : Rising n k x) (hX : IsRegular n X)
    (hp : 0 < μ) (hkn : k ≤ n) (hx : 0 < x k) (hy : 0 ≤ y n) :
    ¬Holds X μ θ x y n := by
  intro h
  have hs := mul_pos (hX.s n (by omega) le_rfl) (lt_of_lt_of_le hx (r.le hkn le_rfl))
  unfold Holds at h
  rw [hX.last.1, hX.last.2] at h
  linarith only [h, r.back_nonneg hX hkn (by omega) le_rfl, hs, mul_nonneg hp.le hy]

variable {P : Bool → Rows} {z : Bool → ℤ → ℝ}

/-- Two sequences satisfying the coupled equations in all rows but the last one, with equal values
at `k`. -/
structure Coupled (n : ℕ) (μ θ : ℝ) (k : ℤ) (P : Bool → Rows) (z : Bool → ℤ → ℝ) : Prop where
  /-- All but the last row in each sequence. -/
  partialRows : ∀ b, PartialSolution n μ θ (P b) (z b) (z (!b))
  /-- Common value at the prescribed position. -/
  eq : z false k = z true k

namespace Coupled

variable (s : Coupled n μ θ k P z)
include s

/-- The values of the two sequences at `k` agree, in either order. -/
theorem same (b : Bool) : z b k = z (!b) k := by
  cases b
  · exact s.eq
  · exact s.eq.symm

/-- The equations of the other sequence. -/
theorem other (b : Bool) : PartialSolution n μ θ (P (!b)) (z (!b)) (z b) := by
  simpa using s.partialRows (!b)

/-- If the value of one sequence at `k` is nonnegative, so is that of the other. -/
theorem nonneg (hs : 0 ≤ z false k) (b : Bool) : 0 ≤ z b k := by
  cases b
  · exact hs
  · exact s.eq ▸ hs

/-- At `θ = 0`, two coupled solutions with a common nonnegative value at `k` are increasing in the
sense of `Rising n k`. -/
theorem initial (c : Certificate n μ k P) (ht : θ = 0) (hs : 0 ≤ z false k) :
    ∀ b, Rising n k (z b) := by
  subst θ
  obtain ⟨hk, hkn⟩ := c.range
  have H (i : ℤ) (hi : k ≤ i) (hin : i ≤ n) : ∀ b, Rising i.toNat k (z b) := by
    induction i using Int.inductionOn' (b := k) with
    | zero =>
      intro b
      exact ⟨s.nonneg hs b, (s.partialRows b).left_of_zero (c.regular b) hk hkn c.pos
        (fun h ↦ c.early h b) (c.regular _) (s.other b) (fun h ↦ c.early h (!b)) rfl
        (s.same b) (s.nonneg hs b), fun _ _ _ ↦ by omega⟩
    | succ i hi' ih =>
      have h := ih hi' (by omega)
      exact fun b ↦ (s.partialRows b).extend (c.regular b) c.pos (h b) (h (!b))
        hi' (by omega) (by omega)
    | pred => omega
  simpa using H n hkn.le le_rfl

/-- If both sequences are increasing in the sense of `Rising n k` and their common value at `k` is
zero, they vanish at all `j ≤ n`. -/
theorem zero (c : Certificate n μ k P) (ht : 0 ≤ θ) (r : ∀ b, Rising n k (z b))
    (hs : z false k = 0) : ∀ b, ∀ j : ℤ, j ≤ n → z b j = 0 := by
  obtain ⟨hk, hkn⟩ := c.range
  have H (i : ℤ) (hi : k ≤ i) (hin : i ≤ n) : ∀ b, ∀ j, j ≤ i → z b j = 0 := by
    induction i using Int.inductionOn' (b := k) with
    | zero =>
      intro b j hj
      have hb : z b k = 0 := by
        cases b
        · exact hs
        · exact s.eq.symm.trans hs
      rcases hj.eq_or_lt with rfl | h
      · exact hb
      exact abs_eq_zero.mp (le_antisymm
        (by linarith only [hb, (r b).before j h]) (abs_nonneg _))
    | succ i hi' ih =>
      have h := ih hi' (by omega)
      exact fun b ↦ (s.partialRows b).extend_zero (c.regular b) ht (r b)
        hi' (by omega) (by omega) (h b) (h (!b) i le_rfl)
    | pred => omega
  exact H n hkn.le le_rfl

end Coupled

end ManyBody.Pentadiagonal
