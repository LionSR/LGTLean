/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.SlabBound
import LGTLean.Examples.IsingBoundary.Criterion

/-!
# Free face correlations for small time steps when the finite criterion fails

Discretize imaginary time with step `1/(m+1)`. This gives a classical Ising model on a box
`(ℤ/L)² × ℤ/N`, with bond parameter `τ = tanh (a/(m+1))` on spatial bonds and `w = exp (−2b/(m+1))`
(`stepTime b m`) on temporal bonds, where `b = −2β` and `β < 0` is the magnetic coupling of the dual
gauge theory. For a set `S` of vertices and `x ∈ S`, the exit weight `exitWeight _ _ S x` is the
sum, over the bonds `e` leaving `S`, of the parameter of `e` times the correlation of the spins at
`x` and at the end of `e` in `S`, in the model restricted to `S`. The finite criterion
`HasFiniteCriterion a β` says that for some fixed box sizes and infinitely many `m` there are a set
`S`, disjoint from the coordinate planes through the origin (`walls`), and `x ∈ S` with exit weight
at most `1/2`. `CriterionAt L R a β` is this condition for a box of spatial width `L` and temporal
length `R`.

The slab is the classical Ising model on `(ℤ/L)² × {0, …, N−1}`, periodic in space and free at the
two ends of the time direction, with bond parameter `τ` on spatial bonds and `w` on temporal bonds
(`slabCoupling L N w τ`). `pt L N p s` is the vertex at position `p` and time `s`. The correlation
with the spin at the origin of the free face is `faceResponse L N w τ s p = ⟨σ_{(0,0)} σ_{(p,s)}⟩`.

For `a > 0` and `b > 0` let `T` be an integer with `1024 L⁵ ≤ T a ≤ 1024 L⁵ + a`. If the criterion
fails for the width `L` and the length `8T`, then for all sufficiently large `m` the correlation on
the free face of the spins at `0` and `2r e_i`, for one of the two directions `i`, is at least
`1/(65536 (8 (1024 + A))² L¹⁶)`, in the slab with `8T (m+1)` slices and for all `r ≥ 1` with
`4r + 1 ≤ L`. Here `A` is any number with `a ≤ A L⁵`. The length `T` is fixed before the limit
`m → ∞`, and the constant is uniform for `a` in bounded intervals.

## Main results

* `LGT.Ising.Boundary.mesh_face_at`: the bound when the criterion fails at given dimensions.
* `LGT.Ising.Boundary.mesh_face`: the bound when the finite criterion fails.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement

variable {L : ℕ} [NeZero L] {a b β A : ℝ}

/-- For `a > 0` there is an integer `T ≥ 1` with `1024 L⁵ ≤ T a ≤ 1024 L⁵ + a`. -/
theorem choose_length (L : ℕ) [NeZero L] (ha : 0 < a) :
    ∃ T : ℕ, 0 < T ∧ 1024 * (L : ℝ) ^ 5 ≤ T * a ∧
      T * a ≤ 1024 * (L : ℝ) ^ 5 + a := by
  have hL := NeZero.pos L
  let T := ⌈1024 * (L : ℝ) ^ 5 / a⌉₊
  have he : 1024 * (L : ℝ) ^ 5 ≤ T * a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have he' : (T : ℝ) < 1024 * (L : ℝ) ^ 5 / a + 1 := Nat.ceil_lt_add_one (by positivity)
  have ht : 0 < T := by
    exact Nat.cast_pos.mp (pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) he) ha.le)
  refine ⟨T, ht, he, ?_⟩
  have h := (lt_div_iff₀ ha).mp ((sub_lt_iff_lt_add).mpr he')
  linarith only [h]

private theorem mesh_constants (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop, 1 / 2 ≤ stepTime b m ∧
      let τ := Real.tanh (a / (m + 1))
      128 * ((1 + τ) ^ 2 / τ) ≤ 1024 * (m + 1 : ℝ) / a := by
  obtain ⟨k, hk⟩ := exists_nat_gt (a + 4 * b)
  filter_upwards [eventually_ge_atTop k] with m hm
  let n : ℝ := m + 1
  have hn : 0 < n := by unfold n; positivity
  have hk' : a + 4 * b < n := by
    unfold n
    exact lt_trans (hk.trans_le (Nat.cast_le.mpr hm)) (lt_add_one _)
  constructor
  · have hu : b / n ≤ 1 / 4 := (div_le_div_iff₀ hn (by norm_num)).mpr (by linarith)
    unfold stepTime
    refine le_trans ?_ (Real.add_one_le_exp _)
    change 1 / 2 ≤ -(2 * (b / n)) + 1
    linarith only [hu]
  let τ := Real.tanh (a / n)
  have hp : 0 < τ := tanh_pos (by positivity)
  have hp' : τ < 1 := Real.tanh_lt_one _
  have hx : a / n ≤ 1 := (div_le_one hn).mpr (by linarith)
  have hy : a / n ≤ 2 * τ := by
    have hu := (div_le_iff₀ (by positivity)).mp (CubicCells.div_le_tanh
      (by positivity : 0 ≤ a / n))
    change a / n ≤ τ * (1 + a / n) at hu
    linarith only [hu, mul_le_mul_of_nonneg_left hx hp.le]
  change 128 * ((1 + τ) ^ 2 / τ) ≤ 1024 * n / a
  rw [← mul_div_assoc, div_le_div_iff₀ hp ha]
  have hw : (1 + τ) ^ 2 ≤ 4 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hw ha.le, (div_le_iff₀ hn).mp hy]

/-- Let `a > 0`, `b = −2β > 0`, `a ≤ A L⁵`, and let the integer `T ≥ 1` satisfy
`1024 L⁵ ≤ T a ≤ 1024 L⁵ + a`. Suppose that the criterion fails for the box of width `L` and
temporal length `8T`, and let `r ≥ 1` and `4r + 1 ≤ L`. Then for all sufficiently large `m` there is
a direction `i` such that the correlation of the spins at `0` and `2r e_i` on the free face of the
slab of length `8T` with time step `1/(m+1)` is at least `1/(65536 (8 (1024 + A))² L¹⁶)`. -/
theorem mesh_face_at (ha : 0 < a) (hβ : β < 0) (hA : a ≤ A * (L : ℝ) ^ 5)
    {T : ℕ} [NeZero T]
    (hT₁ : 1024 * (L : ℝ) ^ 5 ≤ T * a) (hT₂ : T * a ≤ 1024 * (L : ℝ) ^ 5 + a)
    (hno : ¬ CriterionAt L (8 * T) a β) {r : ℕ} (hr : 1 ≤ r) (hr' : 4 * r + 1 ≤ L) :
    ∀ᶠ m : ℕ in atTop, ∃ i : Fin 2,
      1 / (65536 * (8 * (1024 + A)) ^ 2 * (L : ℝ) ^ 16) ≤
      faceResponse L (8 * T * (m + 1)) (stepTime (-(2 * β)) m) (Real.tanh (a / (m + 1))) 0
        (Pi.single i (2 * r)) := by
  have hb : 0 < -(2 * β) := by linarith
  have hT := NeZero.pos T
  have hA₀ : 0 < A := pos_of_mul_pos_left (ha.trans_le hA) (by positivity)
  unfold CriterionAt at hno
  filter_upwards [mesh_constants ha hb, not_frequently.mp hno] with m hm he
  rw [stepPlane_eq] at he
  let τ := Real.tanh (a / (m + 1))
  let S := T * (m + 1)
  have hs : 128 * (L : ℝ) ^ 5 * ((1 + τ) ^ 2 / τ) ≤ S := by
    have h₁ := mul_le_mul_of_nonneg_left hm.2 (pow_nonneg (Nat.cast_nonneg L) 5)
    change (L : ℝ) ^ 5 * (128 * ((1 + τ) ^ 2 / τ)) ≤ _ at h₁
    rw [← mul_div_assoc _ _ a, le_div_iff₀ ha] at h₁
    unfold S
    push_cast
    apply le_of_mul_le_mul_right _ ha
    linarith only [h₁, mul_le_mul_of_nonneg_right hT₁
      (by positivity : 0 ≤ (m : ℝ) + 1)]
  have hc : ((8 * T * (m + 1) : ℕ) : ℝ) * τ ≤ 8 * (1024 + A) * (L : ℝ) ^ 5 := by
    have hu : τ * (m + 1 : ℝ) ≤ a := (le_div_iff₀ (by positivity)).mp (tanh_le_self (by positivity))
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg T), hT₂,
      hA]
  have hn : 2 * S + 2 < 8 * T * (m + 1) := by
    have : 0 < S := by unfold S; positivity
    rw [Nat.mul_assoc]
    change 2 * S + 2 < 8 * S
    omega
  exact slab_bound hm.1 (stepTime_lt_one hb m) (tanh_pos (by positivity)) (Real.tanh_lt_one _)
    (K := L / 2) (r := r) (by omega) (by omega) hn hs (by linarith) hc he

/-- Let `a > 0`, `b = −2β > 0`, `a ≤ A`, and suppose that the finite criterion
`HasFiniteCriterion a β` fails. For `r ≥ 1` with `4r + 1 ≤ L` there is an integer `T ≥ 1` such that
for all sufficiently large `m` there is a direction `i` for which the correlation of the spins at
`0` and `2r e_i` on the free face of the slab of length `T` with time step `1/(m+1)` is at least
`1/(65536 (8 (1024 + A))² L¹⁶)`. -/
theorem mesh_face (ha : 0 < a) (hβ : β < 0) (hA : a ≤ A)
    (hno : ¬ HasFiniteCriterion a β) {r : ℕ} (hr : 1 ≤ r) (hr' : 4 * r + 1 ≤ L) :
    ∃ T : ℕ, ∃ hT : 0 < T, letI : NeZero T := ⟨hT.ne'⟩
      ∀ᶠ m : ℕ in atTop, ∃ i : Fin 2,
      1 / (65536 * (8 * (1024 + A)) ^ 2 * (L : ℝ) ^ 16) ≤
      faceResponse L (T * (m + 1)) (stepTime (-(2 * β)) m) (Real.tanh (a / (m + 1))) 0
        (Pi.single i (2 * r)) := by
  obtain ⟨T, hT, hT₁, hT₂⟩ := choose_length L ha
  have : NeZero T := ⟨hT.ne'⟩
  have hl : 1 ≤ (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hu := hA.trans (le_mul_of_one_le_right (ha.le.trans hA) (one_le_pow₀ (n := 5) hl))
  exact ⟨8 * T, by omega, mesh_face_at ha hβ hu hT₁ hT₂ (fun h ↦ hno h.finite) hr hr'⟩

end LGT.Ising.Boundary
