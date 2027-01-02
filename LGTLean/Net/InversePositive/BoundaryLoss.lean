/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.TailBudget

/-!
# Decay of a solution with zero boundary values

Let `x`, `y` solve two coupled five-diagonal equations `A x + σ y = 0`, `B y + σ x = 0` at the sites
before `k`, with `x 0 = y 0 = 0`. Cut both vectors after the site `k`. In the equations at the sites
before `k` only one term is lost: the entry at distance two from `k - 1` to `j = k + 1`. If this
entry is `-T a w (k-1) / w k` for both matrices, with `a ≥ 0`, the estimate `transmission` for the
last values of a solution on an interval gives

  `2 T (|x k| + |y k|) ≤ 5 a (|x j| + |y j|)`.

Here `0 ≤ σ ≤ T²`, `T > 0`, and `w > 0` is a vector such that the blocks `M` of the rescaled
matrices `(A i j w j / w i)`, `(B i j w j / w i)` without the last row and the first column satisfy
`2 (T² + M i i) + ∑ j ≠ i, |M i j + M j i| < 0` for every `i` (`NegativeEnergy M (T ^ 2)`). So the
solution decays from `k + 1` to `k` by the factor `5 a / (2 T)`. A factor `1/3` from `k + 1` to `k`
and from `k` to `k - 1`, and no growth from `k - 1` to `k - 2`, give the decay condition
`Fades k x y`: the values of `|x| + |y|` at `k`, `k - 1`, `k - 2` are at most `1/3`, `1/9`, `1/9` of
its sum over the sites after `k`.

## Main results

* `ManyBody.InversePositive.section_decay`, `ManyBody.InversePositive.Fades.of_steps`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}
variable {k : Fin (n + 1)}
variable {u v : Fin (n + 1) → ℝ}

private theorem strip (ha : FiveZ A) {j i : Fin (n + 1)} (hi : i < k)
    (hj : k.val + 1 = j.val) :
    (A *ᵥ truncate k x) i = (A *ᵥ x) i - A i j * x j := by
  rw [eq_sub_iff_add_eq]
  have he (l) : A i l * truncate k x l + (if l = j then A i j * x j else 0) = A i l * x l := by
    by_cases hl : l ≤ k
    · rw [truncate_at hl, ite_eq_right (by omega : l ≠ j), add_zero]
    rw [truncate_after (lt_of_not_ge hl), mul_zero, zero_add]
    split_ifs with h
    · rw [h]
    · rw [ha.far i l (Or.inl (by omega)), zero_mul]
  simpa only [mulVec, dotProduct, sum_add_distrib, sum_ite_eq', mem_univ, ite_true] using
    (sum_congr (s₁ := univ) rfl fun l _ ↦ he l)

private theorem strip_force (ha : FiveZ A)
    {j : Fin (n + 1)} (hj : k.val + 1 = j.val) {a : ℝ}
    (ha' : ∀ i : Fin (n + 1), i.val + 1 = k.val → -A i j * w k = a * w i)
    (he : ∀ i, i < k → (A *ᵥ x) i + σ * y i = 0)
    (i : Fin (n + 1)) (hi : i < k) :
    ((A *ᵥ truncate k x) i + σ * truncate k y i) * w k =
      if i.val + 1 = k.val then a * x j * w i else 0 := by
  rw [strip ha hi hj, truncate_at hi.le]
  split_ifs with h
  · linear_combination w k * he i hi + x j * ha' i h
  · rw [ha.far i j (Or.inl (by omega)), zero_mul, sub_zero, he i hi, zero_mul]

/-- Suppose that the shifted blocks of the rescaled matrices satisfy `NegativeEnergy` with the
constant `T²` and that `0 ≤ σ ≤ T²`. For a solution with zero boundary values of the equations at
the sites before `k`, and entries of both matrices at distance two across `k` equal to
`-T a w (k-1) / w k` with `a ≥ 0`, the values at `k` and `j = k + 1` satisfy
`2 T (|x k| + |y k|) ≤ 5 a (|x j| + |y j|)`. -/
theorem section_decay {T a : ℝ} (hw : ∀ i, 0 < w i) (hT : 0 < T)
    (hA : NegativeEnergy (shifted (scaled A w)) (T ^ 2))
    (hB : NegativeEnergy (shifted (scaled B w)) (T ^ 2))
    (h₁ : FiveZ A) (h₂ : FiveZ B)
    (hs : 0 ≤ σ) (hr : σ ≤ T ^ 2) (ha : 0 ≤ a)
    (hx : x 0 = 0) (hy : y 0 = 0)
    (he : ∀ i, i < k → (A *ᵥ x) i + σ * y i = 0)
    (he' : ∀ i, i < k → (B *ᵥ y) i + σ * x i = 0)
    {j : Fin (n + 1)} (hj : k.val + 1 = j.val)
    (hc : ∀ i : Fin (n + 1), i.val + 1 = k.val → -A i j * w k = T * a * w i)
    (hc' : ∀ i : Fin (n + 1), i.val + 1 = k.val → -B i j * w k = T * a * w i) :
    2 * T * pairSize x y k ≤ 5 * a * pairSize x y j := by
  have hm := transmission (x := truncate k x) (y := truncate k y)
    hw hT hA hB hs hr ha k ((truncate_at (Fin.zero_le _)).trans hx)
    ((truncate_at (Fin.zero_le _)).trans hy) (fun _ h ↦ truncate_after h)
    (fun _ h ↦ truncate_after h) (strip_force h₁ hj hc he) (strip_force h₂ hj hc' he')
  rwa [truncate_at le_rfl, truncate_at le_rfl] at hm

/-- If `|x| + |y|` grows at least by the factor three from `k - 1` to `k` and from `k` to `k + 1`,
and does not decrease from `k - 2` to `k - 1`, then `Fades k x y` holds. -/
theorem Fades.of_steps {j : Fin (n + 1)} (hj : k.val + 1 = j.val)
    (h₀ : 3 * pairSize x y k ≤ pairSize x y j)
    (h₁ : 3 * pairSize x y (earlier k 1) ≤ pairSize x y k)
    (h₂ : pairSize x y (earlier k 2) ≤ pairSize x y (earlier k 1)) :
    Fades k x y := by
  have h : k < j := by omega
  have hm : pairSize x y j ≤ tail k x + tail k y := add_le_add (le_tail h) (le_tail h)
  exact ⟨h₀.trans hm, by linarith, by linarith⟩

end ManyBody.InversePositive

end
