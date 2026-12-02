/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ColourSinglet.Flux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exactness of the flux truncation in the sector `j_0 = 0 = j_N`

In the colour-singlet basis without gauge links the flux changes by at most `½` across a site.
Starting from `j_0 = 0` this gives `j_k ≤ k/2`, and ending at `j_N = 0` it gives
`j_k ≤ (N - k)/2`; so in the sector `j_0 = 0 = j_N` every flux satisfies
`j_k ≤ min(k, N - k)/2 ≤ N/4`. Truncating the flux at `j_max ≥ N/4`, that is keeping only the
words with every `j_k ≤ j_max`, therefore removes no physical word of that sector.

The truncated link of the colour-singlet basis keeps the `2 j_max + 1` values
`j = 0, ½, …, j_max`, against `Σ_{j ≤ j_max} (2j+1)² = 5, 14, 30, 55` states of the full link
for `j_max = ½, 1, 3/2, 2` (source, line 157); the latter sum is
`LGT.SU2Half.six_mul_sum_sq`.

Source: Sala, Shi, Kühn, Bañuls, Demler and Cirac, arXiv:1707.06434v2, line 199 ("In the sector
`j_0 = 0 = j_N` […] `j_max` is upper bounded by `N/2 × 1/2`") and line 157.

## Main results

* `LGT.ColourSinglet.twiceFlux_le_min` — in the sector `j_0 = 0 = j_N`,
  `j_k ≤ min(k, N - k)/2`.
* `LGT.ColourSinglet.two_mul_twiceFlux_le` — in that sector, `j_k ≤ N/4`.
* `LGT.ColourSinglet.truncation_eq` — for `j_max ≥ N/4`, the truncation keeps every physical
  word of that sector.
-/

namespace LGT

namespace ColourSinglet

open LocalState

variable {N : ℕ} (twiceJ₀ : ℤ) (α : Configuration N)

/-- The flux grows by at most `½` per site: `j_k ≤ j_0 + k/2`. -/
theorem twiceFlux_le_add (k : ℕ) : twiceFlux twiceJ₀ α k ≤ twiceJ₀ + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.lt_or_ge k N with hk | hk
    · rw [twiceFlux_succ _ _ hk]
      have := twiceCharge_le_one (α ⟨k, hk⟩)
      push_cast
      linarith
    · rw [twiceFlux_of_le _ _ (by omega : N ≤ k + 1), ← twiceFlux_of_le _ _ hk]
      push_cast
      linarith

/-- The flux falls by at most `½` per site: `j_k - m/2 ≤ j_{k+m}`. -/
theorem twiceFlux_sub_le (k m : ℕ) : twiceFlux twiceJ₀ α k - m ≤ twiceFlux twiceJ₀ α (k + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases Nat.lt_or_ge (k + m) N with hk | hk
    · rw [← add_assoc, twiceFlux_succ _ _ hk]
      have := neg_one_le_twiceCharge (α ⟨k + m, hk⟩)
      push_cast
      linarith
    · rw [← add_assoc, twiceFlux_of_le _ _ (by omega : N ≤ k + m + 1),
        ← twiceFlux_of_le _ _ hk]
      push_cast
      linarith

variable {α}

/-- In the sector `j_0 = 0 = j_N`, every flux satisfies `j_k ≤ min(k, N - k)/2`.
Source: arXiv:1707.06434v2, line 199. -/
theorem twiceFlux_le_min (hN : twiceFlux 0 α N = 0) {k : ℕ} (hk : k ≤ N) :
    twiceFlux 0 α k ≤ min (k : ℤ) (N - k) := by
  have h1 := twiceFlux_le_add 0 α k
  have h2 := twiceFlux_sub_le 0 α k (N - k)
  rw [Nat.add_sub_cancel' hk, hN] at h2
  push_cast [hk] at h2
  exact le_min (by linarith) (by linarith)

/-- In the sector `j_0 = 0 = j_N`, every flux satisfies `j_k ≤ N/4`.
Source: arXiv:1707.06434v2, line 199. -/
theorem two_mul_twiceFlux_le (hN : twiceFlux 0 α N = 0) (k : ℕ) :
    2 * twiceFlux 0 α k ≤ N := by
  rcases Nat.lt_or_ge N k with hk | hk
  · rw [twiceFlux_of_le _ _ hk.le, hN]
    positivity
  · have h := twiceFlux_le_min hN hk
    have h1 := min_le_left (k : ℤ) (N - k)
    have h2 := min_le_right (k : ℤ) (N - k)
    linarith

/-- **Exactness of the truncation**: for `j_max ≥ N/4`, that is `N ≤ 2 (2 j_max)`, the physical
words of the sector `j_0 = 0 = j_N` are exactly those that in addition have every flux
`j_k ≤ j_max`. Source: arXiv:1707.06434v2, line 199. -/
theorem truncation_eq {twiceJmax : ℕ} (hJ : N ≤ 2 * twiceJmax) :
    {α : Configuration N | twiceFlux 0 α N = 0 ∧ IsPhysical 0 α} =
      {α : Configuration N | twiceFlux 0 α N = 0 ∧ IsPhysical 0 α ∧
        ∀ k ≤ N, twiceFlux 0 α k ≤ twiceJmax} := by
  ext α
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hN, hα⟩ ↦ ⟨hN, hα, fun k _ ↦ ?_⟩, fun ⟨hN, hα, _⟩ ↦ ⟨hN, hα⟩⟩
  have := two_mul_twiceFlux_le hN k
  have hJ' : (N : ℤ) ≤ 2 * twiceJmax := by exact_mod_cast hJ
  linarith

end ColourSinglet

end LGT
