/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The staggered density

For a number `k ∈ {0, …, N}` at a site `v` with the colour `s v` the staggered density is
`± (2 k / N - 1)`, with the sign `+` for `s v = true`. It is `1` for the configuration that is full
on the sites with `s v` and empty on the others, and `-1` for the opposite one.
-/

namespace LGT

variable {V : Type*} {N : ℕ} {s : V → Bool}

/-- **The staggered density**: `2 k / N - 1` at the sites with `s v` and `1 - 2 k / N` at the
others. -/
noncomputable def staggeredDensity (N : ℕ) (s : V → Bool) (v : V) (k : ℕ) : ℝ :=
  if s v then 2 * k / N - 1 else 1 - 2 * k / N

theorem staggeredDensity_not (v : V) (k : ℕ) :
    staggeredDensity N (fun v ↦ !s v) v k = -staggeredDensity N s v k := by
  rw [staggeredDensity, staggeredDensity]
  cases s v <;> simp

theorem abs_staggeredDensity_le (hN : 1 ≤ N) (v : V) {k : ℕ} (hk : k ≤ N) :
    |staggeredDensity N s v k| ≤ 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : 2 * k / (N : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hN]
    have : (k : ℝ) ≤ N := by exact_mod_cast hk
    linarith
  have h2 : 0 ≤ 2 * k / (N : ℝ) := by positivity
  rw [staggeredDensity, abs_le]
  split_ifs <;> constructor <;> linarith

/-- The exchange of particles and holes changes the sign. -/
theorem staggeredDensity_of_add_eq (hN : 1 ≤ N) (v : V) {k k' : ℕ} (h : k + k' = N) :
    staggeredDensity N s v k = -staggeredDensity N s v k' := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h1 : (k : ℝ) = N - k' := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h
  rw [staggeredDensity, staggeredDensity, h1]
  split_ifs <;> field_simp <;> ring

/-- The difference of two staggered densities at one site. -/
theorem staggeredDensity_sub (v : V) (k k' : ℕ) :
    staggeredDensity N s v k - staggeredDensity N s v k' =
      (if s v then 1 else -1) * (2 / N * ((k : ℝ) - k')) := by
  rw [staggeredDensity, staggeredDensity]
  split_ifs <;> ring

end LGT
