/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LogConcavity.Curvature

/-!
# The sum of a strongly log-concave sequence away from its maximum

Let `w 0, …, w N` be positive with `exp (2c) w i w (i+2) ≤ w (i+1)²` and maximal at `m`
(`Curvature N c w`, `Mode N w m`). For the indices within distance `k` of `m` (`window N m k`),

  `∑ i ∉ window, w i ≤ exp (-c k (k+1)) * ∑ i, w i`.

There is no factor depending on `N`. The proof moves each index outside the window by `k` towards
`m`. This map is injective, since the images of the two sides lie on different sides of `m`, and
each term grows by at least the factor `exp (c k (k+1))`.

## Main results

* `ManyBody.LogConcavity.window_card`: the window has at most `2k + 1` elements.
* `ManyBody.LogConcavity.Curvature.tail`: the bound above.
-/

open Finset

noncomputable section

namespace ManyBody.LogConcavity

/-- The indices of `0, …, N` within distance `k` of `m`. -/
def window (N m k : ℕ) :=
  univ.filter (fun i : Fin (N + 1) ↦ i.val ≤ m + k ∧ m ≤ i.val + k)

variable {N m k : ℕ} {c : ℝ} {w : ℕ → ℝ}

@[simp] theorem mem_window {i : Fin (N + 1)} :
    i ∈ window N m k ↔ i.val ≤ m + k ∧ m ≤ i.val + k := by simp [window]

/-- The window of radius `k` has at most `min (N + 1) (2k + 1)` elements. -/
theorem window_card (N m k : ℕ) : (window N m k).card ≤ min (N + 1) (2 * k + 1) := by
  refine le_min (by simpa using card_le_univ (window N m k)) ?_
  rw [← card_range (2 * k + 1)]
  apply card_le_card_of_injOn (fun i ↦ i.val + k - m)
  · intro i hi
    have hh := mem_window.mp hi
    exact mem_range.mpr (by dsimp; omega)
  · intro i hi j hj he
    have hi' := mem_window.mp hi
    have hj' := mem_window.mp hj
    exact Fin.ext (by dsimp at he; omega)

private def inward (N m k : ℕ) (i : Fin (N + 1)) : Fin (N + 1) :=
  ⟨min N (if i.val < m then i.val + k else i.val - k), by omega⟩

private theorem inward_cases (hm : m ≤ N) {i : Fin (N + 1)} (hi : i ∈ (window N m k)ᶜ) :
    ((inward N m k i).val = i.val + k ∧ i.val + k < m) ∨
      ((inward N m k i).val = i.val - k ∧ m + k < i.val) := by
  have hi' := mem_compl.mp hi
  rw [mem_window] at hi'
  dsimp [inward]
  split <;> omega

private theorem inward_inj (hm : m ≤ N) :
    Set.InjOn (inward N m k) ↑(window N m k)ᶜ := by
  intro i hi j hj he
  have he' := congrArg Fin.val he
  have hi' := inward_cases hm hi
  have hj' := inward_cases hm hj
  exact Fin.ext (by omega)

namespace Curvature

variable (h : Curvature N c w) (hm : Mode N w m)

include h hm

private theorem inward_le {i : Fin (N + 1)} (hi : i ∈ (window N m k)ᶜ) :
    w i ≤ Real.exp (-c * k * (k + 1)) * w (inward N m k i) := by
  rcases inward_cases hm.le hi with ⟨he, hl⟩ | ⟨he, hr⟩
  · have hn := hm.le
    have hh := h.reflect.shift (k := k) (j := N - (i.val + k)) hm.reflect (by omega) (by omega)
    rw [he]
    rwa [show N - (N - (i.val + k) + k) = i.val by omega,
      Nat.sub_sub_self (show i.val + k ≤ N by omega)] at hh
  · have hh := h.shift (k := k) (j := i.val - k) hm (by omega) (by omega)
    rw [he]
    rwa [Nat.sub_add_cancel (show k ≤ i.val by omega)] at hh

/-- The sum of `w` over the indices at distance greater than `k` from a mode is at most
`exp (-c k (k+1))` times the sum over all indices. -/
theorem tail (k : ℕ) :
    ∑ i ∈ (window N m k)ᶜ, w i.val ≤
      Real.exp (-c * k * (k + 1)) * ∑ i : Fin (N + 1), w i.val := by
  calc
    _ ≤ ∑ i ∈ (window N m k)ᶜ, Real.exp (-c * k * (k + 1)) * w (inward N m k i) :=
      sum_le_sum fun _ hi ↦ h.inward_le hm hi
    _ = Real.exp (-c * k * (k + 1)) * ∑ i ∈ (window N m k)ᶜ.image (inward N m k), w i.val := by
      rw [sum_image (inward_inj hm.le), mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_univ_sum_of_nonneg fun i ↦ (h.pos i.val (by omega)).le) (Real.exp_pos _).le

end Curvature

end ManyBody.LogConcavity

end
