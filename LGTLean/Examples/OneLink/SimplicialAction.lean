/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact

/-!
# The phases of the simplicial chiral models

The principal chiral model on a simplex with `d` vertices, every pair of the `d` unitary matrices
coupled with strength `β`, is reduced in hep-th/9508015, equations `seff` and `fxi`, to the
effective action of `N` eigenvalues `x_i ≥ 0`

`S_d(x) = (N / 4β) Σ_i x_i - N² d F(x) - Σ_{i≠j} log |x_i - x_j| + N² β d`,

`F(x) = (1/N) Σ_i √(r + x_i) - (1/2N²) Σ_{i,j} log ((√(r + x_i) + √(r + x_j)) / 2) - r/4 - 3/4`,

with `r = 0` if `(1/N) Σ_i 1/√x_i ≤ 1` (weak coupling), and otherwise `r > 0` determined by `(1/N)
Σ_i 1/√(r + x_i) = 1` (strong coupling). The source states "a conjecture about the location of the
critical surface", `β_c = 1/d` for all `d`, from numerical solutions of the saddle-point equation.

For every `N ≥ 1` and all real `β, d > 0`:

* `S_d` has a minimizer (`LGT.OneLink.exists_isMinimizer`);
* for `β d > 1` every minimizer is in the weak-coupling phase, with
  `(1/N) Σ_i 1/√x_i = 1 - √(1 - 1/(β d))` (`LGT.OneLink.IsMinimizer.isWeak`);
* for `β d < 1` every minimizer is in the strong-coupling phase
  (`LGT.OneLink.IsMinimizer.isStrong`); at `β d = 1` the constraint is saturated
  (`LGT.OneLink.IsMinimizer.saturated`), see `LGT.OneLink.IsMinimizer.weak_iff`.

So `β_c = 1/d`, whatever the order of the transition. The proof translates all `x_i` by the same
`t`. The logarithms of the differences do not change, and `F(x + t)` is `F(x) + t/4` in the strong
phase and has the derivative `(1 - (1 - J)²)/4`, `J = (1/N) Σ_i 1/√x_i`, in the weak phase.

The reduction of the matrix model to `S_d` uses the large-`N` form of the one-link integral and is
the source's; it is not proved here.
-/

open Finset Filter

open scoped Topology

namespace LGT.OneLink

variable {N : ℕ} {β d : ℝ} {x : Fin N → ℝ}

/-- `x + t` in every coordinate. -/
def shift (x : Fin N → ℝ) (t : ℝ) : Fin N → ℝ := fun i ↦ x i + t

/-- `J = (1/N) Σ_i 1/√x_i`. -/
noncomputable def scJ (x : Fin N → ℝ) : ℝ := (∑ i, (√(x i))⁻¹) / N

/-- `(1/N) Σ_i √x_i - (1/2N²) Σ_{i,j} log ((√x_i + √x_j) / 2)`. -/
noncomputable def scW (x : Fin N → ℝ) : ℝ :=
  (∑ i, √(x i)) / N - (∑ i, ∑ j, Real.log ((√(x i) + √(x j)) / 2)) / (2 * (N : ℝ) ^ 2)

/-- The weak-coupling phase, equation `wcond` of hep-th/9508015. -/
def IsWeak (x : Fin N → ℝ) : Prop := (∀ i, 0 < x i) ∧ scJ x ≤ 1

/-- The strong-coupling phase, equation `cond` of hep-th/9508015. -/
def IsStrong (x : Fin N → ℝ) : Prop := ∃ r, 0 < r ∧ scJ (shift x r) = 1

/-- The parameter `r`: the solution of `cond` in the strong phase, zero in the weak phase. -/
noncomputable def scR (x : Fin N → ℝ) : ℝ :=
  open Classical in if h : IsStrong x then h.choose else 0

/-- The large-`N` one-link function `F`, equation `fxi` of hep-th/9508015. -/
noncomputable def scF (x : Fin N → ℝ) : ℝ := scW (shift x (scR x)) - scR x / 4 - 3 / 4

/-- The effective action `S_d`, equation `seff` of hep-th/9508015. -/
noncomputable def scS (β d : ℝ) (x : Fin N → ℝ) : ℝ :=
  N / (4 * β) * ∑ i, x i - (N : ℝ) ^ 2 * d * scF x -
    ∑ i, ∑ j ∈ univ.erase i, Real.log |x i - x j| + (N : ℝ) ^ 2 * β * d

/-- The configurations: distinct nonnegative eigenvalues. At coinciding eigenvalues the action is
infinite. -/
def scDomain (N : ℕ) : Set (Fin N → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ Function.Injective x}

/-- A minimizer of the effective action. -/
structure IsMinimizer (β d : ℝ) (x : Fin N → ℝ) : Prop where
  mem : x ∈ scDomain N
  le : ∀ y ∈ scDomain N, scS β d x ≤ scS β d y

/-! ### The phases -/

theorem shift_shift (x : Fin N → ℝ) (s t : ℝ) : shift (shift x s) t = shift x (s + t) := by
  funext i; simp [shift, add_assoc]

@[simp] theorem shift_zero (x : Fin N → ℝ) : shift x 0 = x := by funext i; simp [shift]

theorem scJ_strictAnti (hN : 0 < N) (hx : ∀ i, 0 < x i) {t : ℝ} (ht : 0 < t) :
    scJ (shift x t) < scJ x := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  unfold scJ
  refine div_lt_div_of_pos_right (sum_lt_sum_of_nonempty univ_nonempty fun i _ ↦ ?_) hN0
  exact inv_strictAnti₀ (Real.sqrt_pos.mpr (hx i))
    (Real.sqrt_lt_sqrt (hx i).le (lt_add_of_pos_right _ ht))

theorem scJ_shift_lt (hN : 0 < N) (hx : ∀ i, 0 ≤ x i) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    scJ (shift x t) < scJ (shift x s) := by
  have h := scJ_strictAnti hN (x := shift x s) (fun i ↦ add_pos_of_nonneg_of_pos (hx i) hs)
    (sub_pos.mpr hst)
  rwa [shift_shift, add_sub_cancel] at h

/-- `r` is determined by the constraint. -/
theorem scR_eq (hN : 0 < N) (hx : ∀ i, 0 ≤ x i) {r : ℝ} (hr : 0 < r)
    (h : scJ (shift x r) = 1) : scR x = r := by
  have hS : IsStrong x := ⟨r, hr, h⟩
  rw [scR, dite_eq_left hS]
  obtain ⟨h1, h2⟩ := hS.choose_spec
  rcases lt_trichotomy hS.choose r with hlt | heq | hlt
  · exact absurd (h.trans h2.symm) (scJ_shift_lt hN hx h1 hlt).ne
  · exact heq
  · exact absurd (h2.trans h.symm) (scJ_shift_lt hN hx hr hlt).ne

theorem IsWeak.not_isStrong (hN : 0 < N) (h : IsWeak x) : ¬ IsStrong x := by
  rintro ⟨r, hr, h1⟩
  have := scJ_strictAnti hN h.1 hr
  linarith [h.2]

theorem IsWeak.scR_eq_zero (hN : 0 < N) (h : IsWeak x) : scR x = 0 := by
  rw [scR, dite_eq_right (h.not_isStrong hN)]

theorem continuous_shift (x : Fin N → ℝ) : Continuous (shift x) :=
  continuous_pi fun _ ↦ continuous_const.add continuous_id

theorem continuousAt_scJ (hx : ∀ i, 0 < x i) : ContinuousAt (scJ (N := N)) x := by
  unfold scJ
  refine ContinuousAt.div_const (tendsto_finsetSum _ fun i _ ↦ ?_) _
  exact ((continuous_apply i).continuousAt.sqrt).inv₀ (Real.sqrt_pos.mpr (hx i)).ne'

/-- The large shifts are in the weak phase. -/
theorem exists_scJ_lt (hN : 0 < N) (hx : ∀ i, 0 ≤ x i) (ρ : ℝ) :
    ∃ t, ρ < t ∧ 0 < t ∧ scJ (shift x t) < 1 := by
  refine ⟨max ρ 1 + 3, by linarith [le_max_left ρ 1], by linarith [le_max_right ρ 1], ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [scJ, div_lt_one hN0]
  calc ∑ i, (√(shift x (max ρ 1 + 3) i))⁻¹ < ∑ _i : Fin N, (1 : ℝ) := by
        refine sum_lt_sum_of_nonempty univ_nonempty fun i _ ↦ inv_lt_one_of_one_lt₀ ?_
        rw [Real.lt_sqrt one_pos.le]
        have := hx i
        have := le_max_right ρ 1
        simp only [shift]; linarith
    _ = N := by simp

/-- Every configuration is in one of the two phases. -/
theorem isWeak_or_isStrong (hN : 0 < N) (hx : ∀ i, 0 ≤ x i) : IsWeak x ∨ IsStrong x := by
  by_cases hw : IsWeak x
  · exact Or.inl hw
  right
  -- a small shift with `J > 1`
  obtain ⟨s, hs, hs1⟩ : ∃ s, 0 < s ∧ 1 < scJ (shift x s) := by
    by_cases hpos : ∀ i, 0 < x i
    · have h1 : 1 < scJ x := by
        by_contra h; exact hw ⟨hpos, not_lt.mp h⟩
      have h2 : ContinuousAt (fun s ↦ scJ (shift x s)) 0 :=
        ContinuousAt.comp (g := scJ) (by rw [shift_zero]; exact continuousAt_scJ hpos)
          (continuous_shift x).continuousAt
      have h3 : 1 < scJ (shift x 0) := by rwa [shift_zero]
      obtain ⟨s, h4, h5⟩ := (((h2.eventually_const_lt h3).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
      exact ⟨s, h5, h4⟩
    · push Not at hpos
      obtain ⟨k, hk⟩ := hpos
      have hk0 : x k = 0 := le_antisymm hk (hx k)
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      refine ⟨((2 * N : ℝ)⁻¹) ^ 2, by positivity, ?_⟩
      rw [scJ, lt_div_iff₀ hN0, one_mul]
      have h1 : (√(shift x (((2 * N : ℝ)⁻¹) ^ 2) k))⁻¹ = 2 * N := by
        rw [shift, hk0, zero_add, Real.sqrt_sq (by positivity), inv_inv]
      calc (N : ℝ) < 2 * N := by linarith
        _ = (√(shift x (((2 * N : ℝ)⁻¹) ^ 2) k))⁻¹ := h1.symm
        _ ≤ _ := single_le_sum (f := fun i ↦ (√(shift x (((2 * N : ℝ)⁻¹) ^ 2) i))⁻¹)
          (fun i _ ↦ by positivity) (mem_univ k)
  obtain ⟨t, hst, -, ht⟩ := exists_scJ_lt hN hx s
  have hc : ContinuousOn (fun s ↦ scJ (shift x s)) (Set.Icc s t) := fun u hu ↦
    (ContinuousAt.comp (g := scJ) (continuousAt_scJ fun i ↦
      add_pos_of_nonneg_of_pos (hx i) (hs.trans_le hu.1))
        (continuous_shift x).continuousAt).continuousWithinAt
  obtain ⟨r, hr, h⟩ := intermediate_value_Icc' hst.le hc ⟨ht.le, hs1.le⟩
  exact ⟨r, hs.trans_le hr.1, h⟩

/-- `r` and the constraint in both phases. -/
theorem scR_spec (hN : 0 < N) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ scR x ∧ IsWeak (shift x (scR x)) ∧ (0 < scR x → scJ (shift x (scR x)) = 1) := by
  rcases isWeak_or_isStrong hN hx with h | ⟨r, hr, h⟩
  · rw [h.scR_eq_zero hN, shift_zero]
    exact ⟨le_rfl, h, fun h ↦ absurd h (lt_irrefl _)⟩
  · rw [scR_eq hN hx hr h]
    exact ⟨hr.le, ⟨fun i ↦ add_pos_of_nonneg_of_pos (hx i) hr, h.le⟩, fun _ ↦ h⟩

/-! ### Translations -/

/-- The change of the action under a translation. -/
theorem scS_shift (β d : ℝ) (x : Fin N → ℝ) (t : ℝ) : scS β d (shift x t) - scS β d x =
    (N : ℝ) ^ 2 * (t / (4 * β) - d * (scF (shift x t) - scF x)) := by
  have h1 : ∑ i, shift x t i = ∑ i, x i + N * t := by simp [shift, sum_add_distrib]
  have h2 (i j : Fin N) : shift x t i - shift x t j = x i - x j := by simp [shift]
  simp only [scS, h1, h2]
  ring

theorem shift_mem {t : ℝ} (hx : x ∈ scDomain N) (h : ∀ i, 0 ≤ x i + t) :
    shift x t ∈ scDomain N :=
  ⟨h, fun _ _ hij ↦ hx.2 (add_right_cancel hij)⟩

/-- `dW/dt = J/2 - J²/4` along translations. -/
theorem hasDerivAt_scW (hN : 0 < N) (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun t ↦ scW (shift x t)) ((1 - (1 - scJ x) ^ 2) / 4) 0 := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hs (i : Fin N) : 0 < √(x i) := Real.sqrt_pos.mpr (hx i)
  have h1 (i : Fin N) : HasDerivAt (fun t ↦ √(shift x t i)) ((√(x i))⁻¹ / 2) 0 := by
    have h2 : HasDerivAt (fun t ↦ x i + t) 1 0 := (hasDerivAt_id 0).const_add (x i)
    have h3 := h2.sqrt (by simpa using (hx i).ne')
    refine h3.congr_deriv ?_
    rw [add_zero]; field_simp
  have h2 (i j : Fin N) : HasDerivAt
      (fun t ↦ Real.log ((√(shift x t i) + √(shift x t j)) / 2))
      ((√(x i))⁻¹ * (√(x j))⁻¹ / 2) 0 := by
    have h3 := (((h1 i).add (h1 j)).div_const 2).log (by
      simp only [Pi.add_apply, shift_zero]
      have := hs i; have := hs j
      positivity)
    refine h3.congr_deriv ?_
    simp only [Pi.add_apply, shift_zero]
    have := hs i; have := hs j
    field_simp
    ring
  have h3 := ((HasDerivAt.fun_sum fun i (_ : i ∈ univ) ↦ h1 i).div_const (N : ℝ)).sub
    ((HasDerivAt.fun_sum fun i (_ : i ∈ univ) ↦
      HasDerivAt.fun_sum fun j (_ : j ∈ univ) ↦ h2 i j).div_const (2 * (N : ℝ) ^ 2))
  refine h3.congr_deriv ?_
  have h4 : ∑ i, ∑ j, (√(x i))⁻¹ * (√(x j))⁻¹ / 2 = (∑ i, (√(x i))⁻¹) ^ 2 / 2 := by
    rw [sq, sum_mul_sum, sum_div]
    exact sum_congr rfl fun i _ ↦ (sum_div _ _ _).symm
  rw [h4, ← sum_div, scJ]
  field_simp
  ring

/-- Below a point with `J = 1` the function `F` is linear along translations. -/
theorem scF_shift_neg (hN : 0 < N) (hx : ∀ i, 0 < x i) (hJ : scJ x = 1) {t : ℝ} (ht : 0 < t)
    (h : ∀ i, 0 ≤ x i - t) : scF (shift x (-t)) = scF x - t / 4 := by
  have h1 : shift (shift x (-t)) t = x := by rw [shift_shift]; simp
  have h2 : scR (shift x (-t)) = t :=
    scR_eq hN (fun i ↦ by simpa [shift, sub_eq_add_neg] using h i) ht (by rw [h1, hJ])
  have h3 : IsWeak x := ⟨hx, hJ.le⟩
  rw [scF, h2, h1, scF, h3.scR_eq_zero hN, shift_zero]
  ring

/-- In the weak phase the action has a one-sided derivative along translations. -/
theorem IsWeak.hasDerivAt (hN : 0 < N) (h : IsWeak x) : HasDerivAt
    (fun t ↦ (N : ℝ) ^ 2 * (t / (4 * β) - d * (scW (shift x t) - scW x)))
    ((N : ℝ) ^ 2 / 4 * (1 / β - d * (1 - (1 - scJ x) ^ 2))) 0 := by
  have h1 := (((hasDerivAt_id (0 : ℝ)).div_const (4 * β)).sub
    (((hasDerivAt_scW hN h.1).sub_const (scW x)).const_mul d)).const_mul ((N : ℝ) ^ 2)
  refine h1.congr_deriv ?_
  ring

theorem IsWeak.scS_shift (hN : 0 < N) (h : IsWeak x) {t : ℝ} (ht : IsWeak (shift x t)) :
    scS β d (shift x t) - scS β d x =
      (N : ℝ) ^ 2 * (t / (4 * β) - d * (scW (shift x t) - scW x)) := by
  rw [LGT.OneLink.scS_shift, scF, scF, h.scR_eq_zero hN, ht.scR_eq_zero hN, shift_zero, shift_zero]
  ring

/-- A minimizer in the weak phase: translations upwards do not lower the action. -/
theorem IsMinimizer.weak_ge (hN : 0 < N) (hm : IsMinimizer β d x) (h : IsWeak x) :
    0 ≤ 1 / β - d * (1 - (1 - scJ x) ^ 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := (h.hasDerivAt (β := β) (d := d) hN).hasDerivWithinAt (s := Set.Ioi 0)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h1
  have h2 : 0 ≤ (N : ℝ) ^ 2 / 4 * (1 / β - d * (1 - (1 - scJ x) ^ 2)) := by
    refine ge_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have h3 : IsWeak (shift x t) :=
      ⟨fun i ↦ add_pos (h.1 i) ht0, (scJ_strictAnti hN h.1 ht0).le.trans h.2⟩
    have h4 := h.scS_shift (β := β) (d := d) hN h3
    have h5 := hm.le _ (shift_mem hm.mem fun i ↦ (add_pos (h.1 i) ht0).le)
    rw [slope_def_field, ← h4]
    simp only [shift_zero, sub_self, zero_div, mul_zero, sub_zero]
    exact div_nonneg (sub_nonneg.mpr h5) ht0.le
  exact (mul_nonneg_iff_of_pos_left (by positivity)).mp h2

/-- A minimizer in the interior of the weak phase. -/
theorem IsMinimizer.weak_eq (hN : 0 < N) (hm : IsMinimizer β d x) (h : IsWeak x)
    (hJ : scJ x < 1) : 1 / β = d * (1 - (1 - scJ x) ^ 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := h.hasDerivAt (β := β) (d := d) hN
  have hc : ContinuousAt (fun s ↦ scJ (shift x s)) 0 :=
    ContinuousAt.comp (g := scJ) (by rw [shift_zero]; exact continuousAt_scJ h.1)
      (continuous_shift x).continuousAt
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), IsWeak (shift x t) := by
    have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < x i + t := eventually_all.mpr fun i ↦
      (continuous_const.add continuous_id).continuousAt.eventually_const_lt
        (by simpa using h.1 i)
    filter_upwards [h3, hc.eventually_lt_const (show scJ (shift x 0) < 1 by rwa [shift_zero])]
      with t a1 a2 using ⟨a1, a2.le⟩
  have h3 : IsLocalMin (fun t ↦ (N : ℝ) ^ 2 * (t / (4 * β) - d * (scW (shift x t) - scW x))) 0 := by
    filter_upwards [h2] with t ht
    have h5 := hm.le _ (shift_mem hm.mem fun i ↦ (ht.1 i).le)
    rw [← h.scS_shift hN ht]
    simpa using h5
  have h4 := h3.hasDerivAt_eq_zero h1
  have h5 := (mul_eq_zero.mp h4).resolve_left (by positivity)
  linarith

/-! ### The critical coupling -/

/-- **Weak coupling**: for `β d > 1` every minimizer is in the weak-coupling phase, and
`(1/N) Σ_i 1/√x_i = 1 - √(1 - 1/(β d))`. -/
theorem IsMinimizer.isWeak (hN : 0 < N) (hβ : 0 < β) (hd : 0 < d) (h1 : 1 < β * d)
    (hm : IsMinimizer β d x) : IsWeak x ∧ scJ x = 1 - √(1 - 1 / (β * d)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : 1 / β < d := by rw [div_lt_iff₀ hβ]; linarith
  have hw : IsWeak x := by
    refine (isWeak_or_isStrong hN hm.mem.1).resolve_right ?_
    rintro ⟨r, hr, h⟩
    have h3 : IsWeak (shift x r) := ⟨fun i ↦ add_pos_of_nonneg_of_pos (hm.mem.1 i) hr, h.le⟩
    have h4 := hm.le _ (shift_mem hm.mem fun i ↦ (h3.1 i).le)
    have h5 := LGT.OneLink.scS_shift β d x r
    rw [scF, scF, h3.scR_eq_zero hN, scR_eq hN hm.mem.1 hr h, shift_zero] at h5
    have h6 : (N : ℝ) ^ 2 * (r / (4 * β) - d * (scW (shift x r) - 0 / 4 - 3 / 4 -
        (scW (shift x r) - r / 4 - 3 / 4))) = (N : ℝ) ^ 2 * r / 4 * (1 / β - d) := by
      field_simp; ring
    rw [h6] at h5
    have h7 : (N : ℝ) ^ 2 * r / 4 * (1 / β - d) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    linarith
  refine ⟨hw, ?_⟩
  have hJ : scJ x < 1 := by
    refine lt_of_le_of_ne hw.2 fun hJ ↦ ?_
    have := hm.weak_ge hN hw
    rw [hJ] at this
    linarith
  have h3 := hm.weak_eq hN hw hJ
  have h4 : 1 - 1 / (β * d) = (1 - scJ x) ^ 2 := by
    have : 1 / (β * d) = 1 / β / d := by field_simp
    rw [this, h3]; field_simp; ring
  rw [h4, Real.sqrt_sq (by linarith)]; ring

/-- **Strong coupling**: for `β d < 1` every minimizer is in the strong-coupling phase. -/
theorem IsMinimizer.isStrong (hN : 0 < N) (hβ : 0 < β) (hd : 0 < d) (h1 : β * d < 1)
    (hm : IsMinimizer β d x) : IsStrong x := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : d < 1 / β := by rw [lt_div_iff₀ hβ]; linarith
  refine (isWeak_or_isStrong hN hm.mem.1).resolve_left fun hw ↦ ?_
  rcases lt_or_eq_of_le hw.2 with hJ | hJ
  · have h3 := hm.weak_eq hN hw hJ
    nlinarith [mul_nonneg hd.le (sq_nonneg (1 - scJ x))]
  · -- translate downwards
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    obtain ⟨k, hk⟩ := Finite.exists_min x
    have ht := hw.1 k
    have h3 := scF_shift_neg hN hw.1 hJ ht fun i ↦ sub_nonneg.mpr (hk i)
    have h4 := hm.le _ (shift_mem (t := -x k) hm.mem fun i ↦ by linarith [hk i])
    have h5 := LGT.OneLink.scS_shift β d x (-x k)
    rw [h3] at h5
    have h6 : (N : ℝ) ^ 2 * (-x k / (4 * β) - d * (scF x - x k / 4 - scF x)) =
        -((N : ℝ) ^ 2 * x k / 4 * (1 / β - d)) := by field_simp; ring
    rw [h6] at h5
    have h7 : 0 < (N : ℝ) ^ 2 * x k / 4 * (1 / β - d) := by
      have := sub_pos.mpr h2
      positivity
    linarith

/-- **At `β d = 1`** the constraint is saturated at every minimizer: `J = 1` with `r = 0`, or the
strong phase, where `J = 1` by definition. -/
theorem IsMinimizer.saturated (hN : 0 < N) (hβ : 0 < β) (hd : 0 < d) (h1 : β * d = 1)
    (hm : IsMinimizer β d x) : scJ (shift x (scR x)) = 1 := by
  rcases isWeak_or_isStrong hN hm.mem.1 with hw | ⟨r, hr, h⟩
  · rw [hw.scR_eq_zero hN, shift_zero]
    by_contra hne
    have hJ : scJ x < 1 := lt_of_le_of_ne hw.2 hne
    have h2 := hm.weak_eq hN hw hJ
    have h3 : 1 / β = d := by rw [div_eq_iff hβ.ne']; linarith
    rw [h3] at h2
    nlinarith [mul_pos hd (pow_pos (sub_pos.mpr hJ) 2)]
  · rw [scR_eq hN hm.mem.1 hr h, h]

/-- **The critical coupling is `1/d`**: a minimizer of the effective action is in the weak-coupling
phase with an unsaturated constraint exactly for `β d > 1`. -/
theorem IsMinimizer.weak_iff (hN : 0 < N) (hβ : 0 < β) (hd : 0 < d) (hm : IsMinimizer β d x) :
    (IsWeak x ∧ scJ x < 1) ↔ 1 < β * d := by
  constructor
  · rintro ⟨hw, hJ⟩
    rcases lt_trichotomy (β * d) 1 with h | h | h
    · exact absurd (hm.isStrong hN hβ hd h) (hw.not_isStrong hN)
    · have := hm.saturated hN hβ hd h
      rw [hw.scR_eq_zero hN, shift_zero] at this
      exact absurd this hJ.ne
    · exact h
  · intro h
    obtain ⟨hw, hJ⟩ := hm.isWeak hN hβ hd h
    refine ⟨hw, ?_⟩
    have h0 : 0 < β * d := by positivity
    have : 0 < √(1 - 1 / (β * d)) := Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one h0).mpr h))
    linarith

/-! ### Existence of a minimizer -/

theorem scR_lt (hN : 0 < N) (hx : ∀ i, 0 ≤ x i) {ρ : ℝ} (hρ : 0 < ρ)
    (h : scJ (shift x ρ) < 1) : scR x < ρ := by
  obtain ⟨h0, -, h2⟩ := scR_spec hN hx
  by_contra hle
  have h3 := not_lt.mp hle
  have h4 := h2 (hρ.trans_le h3)
  rcases h3.eq_or_lt with e | hlt
  · rw [← e] at h4; linarith
  · linarith [scJ_shift_lt hN hx hρ hlt]

theorem lt_scR (hN : 0 < N) (hx : ∀ i, 0 ≤ x i) {ρ : ℝ} (h : 1 < scJ (shift x ρ)) :
    ρ < scR x := by
  obtain ⟨-, h1, -⟩ := scR_spec hN hx
  by_contra hle
  rcases (not_lt.mp hle).eq_or_lt with e | hlt
  · rw [← e] at h; linarith [h1.2]
  · have h3 := scJ_strictAnti hN h1.1 (sub_pos.mpr hlt)
    rw [shift_shift, add_sub_cancel] at h3
    linarith [h1.2]

theorem continuous_shift_left (t : ℝ) : Continuous fun x : Fin N → ℝ ↦ shift x t :=
  continuous_pi fun i ↦ (continuous_apply i).add continuous_const

theorem continuousOn_scR (hN : 0 < N) : ContinuousOn (scR (N := N)) {x | ∀ i, 0 ≤ x i} := by
  intro x hx
  have hc {ρ : ℝ} (hρ : 0 < ρ) : ContinuousAt (fun y : Fin N → ℝ ↦ scJ (shift y ρ)) x :=
    ContinuousAt.comp (g := scJ) (continuousAt_scJ fun i ↦ add_pos_of_nonneg_of_pos (hx i) hρ)
      (continuous_shift_left ρ).continuousAt
  obtain ⟨h0, h1, h2⟩ := scR_spec hN hx
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro a ha
    rcases lt_or_ge a 0 with h | h
    · filter_upwards [self_mem_nhdsWithin] with y hy using h.trans_le (scR_spec hN hy).1
    · -- a point between `a` and `r`
      obtain ⟨ρ, h3, h4⟩ := exists_between ha
      have hρ : 0 < ρ := h.trans_lt h3
      have h5 : 1 < scJ (shift x ρ) := by
        rw [← h2 (hρ.trans h4)]; exact scJ_shift_lt hN hx hρ h4
      filter_upwards [((hc hρ).eventually_const_lt h5).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with y hy hy0 using h3.trans (lt_scR hN hy0 hy)
  · intro a ha
    have hρ : 0 < a := h0.trans_lt ha
    have h5 : scJ (shift x a) < 1 := by
      have h3 := scJ_strictAnti hN h1.1 (sub_pos.mpr ha)
      rw [shift_shift, add_sub_cancel] at h3
      exact h3.trans_le h1.2
    filter_upwards [((hc hρ).eventually_lt_const h5).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y hy hy0 using scR_lt hN hy0 hρ hy

theorem continuousAt_scW (hx : ∀ i, 0 < x i) : ContinuousAt (scW (N := N)) x := by
  have hs (i : Fin N) : ContinuousAt (fun y : Fin N → ℝ ↦ √(y i)) x :=
    (continuous_apply i).continuousAt.sqrt
  have hl (i j : Fin N) : ContinuousAt (fun y : Fin N → ℝ ↦ Real.log ((√(y i) + √(y j)) / 2)) x :=
    (((hs i).add (hs j)).div_const 2).log
      (half_pos (add_pos (Real.sqrt_pos.mpr (hx i)) (Real.sqrt_pos.mpr (hx j)))).ne'
  have c1 : ContinuousAt (fun y : Fin N → ℝ ↦ ∑ i, √(y i)) x := tendsto_finsetSum _ fun i _ ↦ hs i
  have c2 : ContinuousAt (fun y : Fin N → ℝ ↦ ∑ i, ∑ j, Real.log ((√(y i) + √(y j)) / 2)) x :=
    tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ hl i j
  exact (c1.div_const _).sub (c2.div_const _)

theorem continuousOn_scF (hN : 0 < N) : ContinuousOn (scF (N := N)) {x | ∀ i, 0 ≤ x i} := by
  intro x hx
  have hR := continuousOn_scR hN x hx
  have h1 : ContinuousWithinAt (fun y : Fin N → ℝ ↦ shift y (scR y)) {x | ∀ i, 0 ≤ x i} x :=
    continuousWithinAt_pi.mpr fun i ↦ (continuous_apply i).continuousWithinAt.add hR
  have h2 := (continuousAt_scW (scR_spec hN hx).2.1.1).comp_continuousWithinAt
    (f := fun y : Fin N → ℝ ↦ shift y (scR y)) h1
  exact (h2.sub (hR.div_const 4)).sub_const (3 / 4)

theorem continuousOn_scS (hN : 0 < N) (β d : ℝ) : ContinuousOn (scS β d) (scDomain N) := by
  intro x hx
  have hF := (continuousOn_scF hN).mono (fun _ h ↦ h.1 : scDomain N ⊆ _) x hx
  unfold scS
  refine ((ContinuousWithinAt.sub ?_ (hF.const_mul _)).sub ?_).add_const _
  · exact ((continuous_finsetSum _ fun i _ ↦ continuous_apply i).const_mul _).continuousWithinAt
  · refine ContinuousAt.continuousWithinAt
      (tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j hj ↦ ?_)
    have h1 : x i - x j ≠ 0 := sub_ne_zero.mpr fun h ↦ (ne_of_mem_erase hj) (hx.2 h).symm
    exact (((continuous_apply i).sub (continuous_apply j)).abs.continuousAt).log
      (abs_ne_zero.mpr h1)

private theorem sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [show 0 ≤ 2 * √a * √b by positivity]

/-- `F(x) ≤ (1/N) Σ_i √x_i + 1/4`. -/
theorem scF_le (hN : 0 < N) (hx : ∀ i, 0 ≤ x i) : scF x ≤ (∑ i, √(x i)) / N + 1 / 4 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨h0, h1, -⟩ := scR_spec hN hx
  set r := scR x with hr
  set y := shift x r with hy
  have hs (i : Fin N) : 0 < √(y i) := Real.sqrt_pos.mpr (h1.1 i)
  -- `W(y) ≤ (1/N) Σ √y_i`
  have h2 : scW y ≤ (∑ i, √(y i)) / N := by
    have h3 (i j : Fin N) : 1 - ((√(y i))⁻¹ + (√(y j))⁻¹) / 2 ≤
        Real.log ((√(y i) + √(y j)) / 2) := by
      have a := hs i
      have b := hs j
      have h4 := Real.one_sub_inv_le_log_of_pos (show 0 < (√(y i) + √(y j)) / 2 by positivity)
      have h5 : ((√(y i) + √(y j)) / 2)⁻¹ ≤ ((√(y i))⁻¹ + (√(y j))⁻¹) / 2 := by
        rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
        field_simp
        nlinarith [sq_nonneg (√(y i) - √(y j))]
      linarith
    have h4 : 0 ≤ ∑ i, ∑ j, Real.log ((√(y i) + √(y j)) / 2) := by
      refine le_trans ?_ (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ h3 i j)
      have h5 : ∑ i, ∑ j, (1 - ((√(y i))⁻¹ + (√(y j))⁻¹) / 2) =
          (N : ℝ) * (N - ∑ i, (√(y i))⁻¹) := by
        simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div,
          sum_add_distrib, ← mul_sum]
        ring
      rw [h5]
      have h6 := h1.2
      rw [scJ, div_le_one hN0] at h6
      exact mul_nonneg hN0.le (sub_nonneg.mpr h6)
    rw [scW]
    linarith [div_nonneg h4 (show (0 : ℝ) ≤ 2 * (N : ℝ) ^ 2 by positivity)]
  have h3 : (∑ i, √(y i)) / N ≤ (∑ i, √(x i)) / N + √r := by
    rw [div_add' _ _ _ hN0.ne']
    refine div_le_div_of_nonneg_right ?_ hN0.le
    calc ∑ i, √(y i) ≤ ∑ i, (√(x i) + √r) :=
          sum_le_sum fun i _ ↦ sqrt_add_le (hx i) h0
      _ = _ := by simp [sum_add_distrib, mul_comm]
  have h4 : √r ≤ r / 4 + 1 := by nlinarith [Real.sq_sqrt h0, sq_nonneg (√r - 2)]
  rw [scF]
  linarith

/-- `log |x_i - x_j| ≤ 2 (√x_i + √x_j)`. -/
theorem log_sub_le (hx : ∀ i, 0 ≤ x i) (i j : Fin N) :
    Real.log |x i - x j| ≤ 2 * (√(x i) + √(x j)) := by
  have h2 : |x i - x j| ≤ x i + x j := by
    rw [abs_le]; constructor <;> linarith [hx i, hx j]
  have h3 := (Real.sqrt_le_sqrt h2).trans (sqrt_add_le (hx i) (hx j))
  rcases (abs_nonneg (x i - x j)).eq_or_lt with h4 | h4
  · rw [← h4, Real.log_zero]; positivity
  · have h5 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h4)
    rw [Real.log_sqrt h4.le] at h5
    linarith

theorem sum_sqrt_le : ∑ i, ∑ j ∈ univ.erase i, 2 * (√(x i) + √(x j)) ≤
    4 * N * ∑ i, √(x i) := by
  calc _ ≤ ∑ i, ∑ j, 2 * (√(x i) + √(x j)) :=
        sum_le_sum fun i _ ↦ sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
          fun j _ _ ↦ by positivity
    _ = _ := by
        simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring

/-- The sum of the logarithms, with one of them kept. -/
theorem sum_log_le (hx : ∀ i, 0 ≤ x i) {k l : Fin N} (hkl : k ≠ l) :
    ∑ i, ∑ j ∈ univ.erase i, Real.log |x i - x j| ≤
      4 * N * ∑ i, √(x i) + Real.log |x k - x l| := by
  have h3 (i j : Fin N) : 0 ≤ 2 * (√(x i) + √(x j)) - Real.log |x i - x j| :=
    sub_nonneg.mpr (log_sub_le hx i j)
  have h4 : 2 * (√(x k) + √(x l)) - Real.log |x k - x l| ≤
      ∑ i, ∑ j ∈ univ.erase i, (2 * (√(x i) + √(x j)) - Real.log |x i - x j|) :=
    (single_le_sum (f := fun j ↦ 2 * (√(x k) + √(x j)) - Real.log |x k - x j|)
      (fun j _ ↦ h3 k j) (mem_erase.mpr ⟨hkl.symm, mem_univ l⟩)).trans
    (single_le_sum (f := fun i ↦ ∑ j ∈ univ.erase i,
      (2 * (√(x i) + √(x j)) - Real.log |x i - x j|))
        (fun i _ ↦ sum_nonneg fun j _ ↦ h3 i j) (mem_univ k))
  simp only [sum_sub_distrib] at h4
  have h6 : 0 ≤ 2 * (√(x k) + √(x l)) := by positivity
  linarith [sum_sqrt_le (x := x)]

/-- The lower bound of the action in terms of a bound of the logarithms. -/
theorem scS_ge (hN : 0 < N) (hβ : 0 < β) (hd : 0 < d) (hx : ∀ i, 0 ≤ x i) {e : ℝ}
    (h2 : ∑ i, ∑ j ∈ univ.erase i, Real.log |x i - x j| ≤ 4 * N * ∑ i, √(x i) + e) :
    N / (8 * β) * ∑ i, x i -
      ((N : ℝ) * (2 * β * N * (d + 4) ^ 2) + (N : ℝ) ^ 2 * d / 4) - e ≤ scS β d x := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := scF_le hN hx
  -- each eigenvalue
  have h3 (i : Fin N) : N * (d + 4) * √(x i) ≤
      N / (8 * β) * x i + 2 * β * N * (d + 4) ^ 2 := by
    have h4 : N / (8 * β) * x i + 2 * β * N * (d + 4) ^ 2 - N * (d + 4) * √(x i) =
        N / (8 * β) * (√(x i) - 4 * β * (d + 4)) ^ 2 := by
      have h5 := Real.sq_sqrt (hx i)
      field_simp
      linear_combination (-1 : ℝ) * h5
    have h6 : 0 ≤ N / (8 * β) * (√(x i) - 4 * β * (d + 4)) ^ 2 := by positivity
    linarith
  have h4 := sum_le_sum fun i (_ : i ∈ univ) ↦ h3 i
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h4
  have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (N : ℝ) ^ 2 * d by positivity)
  have h6 : (N : ℝ) ^ 2 * d * ((∑ i, √(x i)) / N + 1 / 4) =
      N * d * ∑ i, √(x i) + (N : ℝ) ^ 2 * d / 4 := by field_simp
  have h7 : 0 < (N : ℝ) ^ 2 * β * d := by positivity
  have h8 : N / (4 * β) * ∑ i, x i = 2 * (N / (8 * β) * ∑ i, x i) := by field_simp; ring
  rw [scS, h8]
  linarith

/-- **The action has a minimizer** for every `N ≥ 1` and all `β, d > 0`. -/
theorem exists_isMinimizer (hN : 0 < N) (hβ : 0 < β) (hd : 0 < d) :
    ∃ x : Fin N → ℝ, IsMinimizer β d x := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  let x₀ : Fin N → ℝ := fun i ↦ (i : ℕ)
  have hx₀ : x₀ ∈ scDomain N :=
    ⟨fun i ↦ Nat.cast_nonneg _, fun i j h ↦ Fin.ext (Nat.cast_injective h)⟩
  set M := scS β d x₀ with hM
  set c := (N : ℝ) * (2 * β * N * (d + 4) ^ 2) + (N : ℝ) ^ 2 * d / 4 with hc
  set δ := Real.exp (-(M + c)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  set R := (M + c) / (N / (8 * β)) with hR
  -- the sublevel set lies in a compact set
  let 𝒦 : Set (Fin N → ℝ) := {x | (∀ i, x i ∈ Set.Icc 0 R) ∧ ∀ k l, k ≠ l → δ ≤ |x k - x l|}
  have hsub {x : Fin N → ℝ} (hx : x ∈ scDomain N) (hS : scS β d x ≤ M) : x ∈ 𝒦 := by
    have h2 : 0 ≤ N / (8 * β) * ∑ i, x i :=
      mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ hx.1 i)
    refine ⟨fun i ↦ ⟨hx.1 i, ?_⟩, fun k l hkl ↦ ?_⟩
    · have h1 := scS_ge hN hβ hd hx.1 (e := 0) (by
        rw [add_zero]
        exact (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ log_sub_le hx.1 i j).trans sum_sqrt_le)
      have h3 : x i ≤ ∑ i, x i := single_le_sum (fun i _ ↦ hx.1 i) (mem_univ i)
      rw [hR, le_div_iff₀ (by positivity)]
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ N / (8 * β) by positivity)
      linarith
    · have h1 := scS_ge hN hβ hd hx.1 (sum_log_le hx.1 hkl)
      have h3 : 0 < |x k - x l| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hkl (hx.2 h))
      rw [hδ, ← Real.le_log_iff_exp_le h3]
      linarith
  have hK : IsCompact 𝒦 := by
    have h1 : IsCompact (Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (0 : ℝ) R) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    refine h1.of_isClosed_subset ?_ fun x hx i _ ↦ hx.1 i
    have h2 : 𝒦 = (⋂ i, {x | x i ∈ Set.Icc 0 R}) ∩
        ⋂ k, ⋂ l, ⋂ _ : k ≠ l, {x | δ ≤ |x k - x l|} := by
      ext x; simp [𝒦]
    rw [h2]
    refine (isClosed_iInter fun i ↦ isClosed_Icc.preimage (continuous_apply i)).inter
      (isClosed_iInter fun k ↦ isClosed_iInter fun l ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const ((continuous_apply k).sub (continuous_apply l)).abs)
  have hKD : 𝒦 ⊆ scDomain N := fun x hx ↦ ⟨fun i ↦ (hx.1 i).1, fun k l h ↦ by
    by_contra hkl
    have := hx.2 k l hkl
    rw [h, sub_self, abs_zero] at this
    linarith⟩
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn ⟨x₀, hsub hx₀ le_rfl⟩
    ((continuousOn_scS hN β d).mono hKD)
  refine ⟨x, hKD hx, fun y hy ↦ ?_⟩
  rcases le_or_gt (scS β d y) M with h | h
  · exact hmin (hsub hy h)
  · exact (hmin (hsub hx₀ le_rfl)).trans h.le

end LGT.OneLink
