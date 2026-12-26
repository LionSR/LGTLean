/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.SimplicialAction

/-!
# Coexistence at the critical coupling of the simplicial chiral models

At `β = 1/d` the effective action of `LGTLean.Examples.OneLink.SimplicialAction` is constant along
the translations of `x` inside the strong-coupling phase. For every `N ≥ 1` and every real `d > 0`:

* there is a strong-coupling minimizer `x` with smallest eigenvalue zero and parameter `r > 0`, and
  `x + t`, `0 ≤ t ≤ r`, are minimizers, the last one in the weak-coupling phase
  (`LGT.OneLink.exists_coexistence`);
* the minimum of the action is not differentiable in `β` at `β = 1/d`
  (`LGT.OneLink.not_differentiableAt_scMin`); its left derivative exceeds its right derivative by
  at least `N² r d² / 4` (`LGT.OneLink.jump_ge`), which is the discontinuity of the internal
  energy given for `d > 4` in hep-lat/9609003, Section "The large-`N` criticality of simplicial
  models", with `r = a_c²`.

So the transition is of first order at every finite `N`, and its order at `N → ∞` is decided by
the limit of `r`. For `0 < d ≤ 4`, every minimizer at `β = 1/d` has `min_i x_i + r ≤ 1/N`
(`LGT.OneLink.IsMinimizer.critical_le`), so that this jump, divided by `N²`, vanishes in
the limit. For `d > 4` the source finds `r → a_c² > 0` numerically; a lower bound of
`r` uniform in `N` is proved in `LGTLean.Examples.OneLink.SimplicialGap`.
-/

open Finset Filter

open scoped Topology

namespace LGT.OneLink

variable {N : ℕ} {β d : ℝ} {x : Fin N → ℝ}

/-! ### Coexistence -/

/-- `F` is linear along translations inside the strong phase. -/
theorem scF_shift (hN : 0 < N) (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0 ≤ t) (htr : t ≤ scR x) :
    scF (shift x t) = scF x + t / 4 := by
  obtain ⟨h0, h1, h2⟩ := scR_spec hN hx
  have hx' : ∀ i, 0 ≤ shift x t i := fun i ↦ add_nonneg (hx i) ht
  have hR : scR (shift x t) = scR x - t := by
    rcases htr.eq_or_lt with h | h
    · rw [h, sub_self]; exact h1.scR_eq_zero hN
    · refine scR_eq hN hx' (sub_pos.mpr h) ?_
      rw [shift_shift, add_sub_cancel]
      exact h2 (ht.trans_lt h)
  rw [scF, hR, shift_shift, add_sub_cancel, scF]
  ring

theorem scS_shift_critical (hN : 0 < N) (hβ : 0 < β) (h : β * d = 1) (hx : ∀ i, 0 ≤ x i) {t : ℝ}
    (ht : 0 ≤ t) (htr : t ≤ scR x) : scS β d (shift x t) = scS β d x := by
  have h1 := scS_shift β d x t
  rw [scF_shift hN hx ht htr] at h1
  have h2 : (N : ℝ) ^ 2 * (t / (4 * β) - d * (scF x + t / 4 - scF x)) = 0 := by
    have : d = 1 / β := by rw [eq_div_iff hβ.ne']; linarith
    rw [this]; field_simp; ring
  linarith

/-- At the critical coupling the translate `x + r` of a minimizer is a minimizer in the weak phase
with `J = 1`. -/
theorem IsMinimizer.shift_scR (hN : 0 < N) (hβ : 0 < β) (hd : 0 < d) (h : β * d = 1)
    (hm : IsMinimizer β d x) : IsMinimizer β d (shift x (scR x)) ∧
      (∀ i, 0 < shift x (scR x) i) ∧ scJ (shift x (scR x)) = 1 := by
  obtain ⟨h0, h1, -⟩ := scR_spec hN hm.mem.1
  refine ⟨⟨shift_mem hm.mem fun i ↦ (h1.1 i).le, fun y hy ↦ ?_⟩, h1.1, hm.saturated hN hβ hd h⟩
  rw [scS_shift_critical hN hβ h hm.mem.1 h0 le_rfl]
  exact hm.le y hy

/-- **Coexistence of the two phases** at `β = 1/d`, for every `N ≥ 1` and `d > 0`: a minimizer in
the strong phase with an eigenvalue zero, whose translates by `0 ≤ t ≤ r` are minimizers, the last
one in the weak phase. -/
theorem exists_coexistence (hN : 0 < N) (hβ : 0 < β) (hd : 0 < d) (h : β * d = 1) :
    ∃ (x : Fin N → ℝ) (r : ℝ), 0 < r ∧ scR x = r ∧ IsStrong x ∧ (∃ k, x k = 0) ∧
      (∀ t, 0 ≤ t → t ≤ r → IsMinimizer β d (shift x t)) ∧ IsWeak (shift x r) := by
  obtain ⟨m, hm⟩ := exists_isMinimizer (N := N) hN hβ hd
  obtain ⟨hw, hpos, hJ⟩ := hm.shift_scR hN hβ hd h
  set w := shift m (scR m)
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨k, hk⟩ := Finite.exists_min w
  set x := shift w (-w k) with hx
  have hx0 : ∀ i, 0 ≤ x i := fun i ↦ by simp only [hx, shift]; linarith [hk i]
  have hxw : shift x (w k) = w := by rw [hx, shift_shift]; simp
  have hJx : scJ (shift x (w k)) = 1 := by rw [hxw, hJ]
  have hR : scR x = w k := scR_eq hN hx0 (hpos k) hJx
  have hxD : x ∈ scDomain N := shift_mem hw.mem fun i ↦ by linarith [hk i]
  have hS : scS β d w = scS β d x := by
    have := scS_shift_critical hN hβ h hx0 (hpos k).le hR.ge
    rwa [hxw] at this
  refine ⟨x, w k, hpos k, hR, ⟨w k, hpos k, hJx⟩, ⟨k, by simp [hx, shift]⟩, fun t ht htr ↦ ?_,
    by rw [hxw]; exact ⟨hpos, hJ.le⟩⟩
  refine ⟨shift_mem hxD fun i ↦ add_nonneg (hx0 i) ht, fun y hy ↦ ?_⟩
  rw [scS_shift_critical hN hβ h hx0 ht (htr.trans hR.ge), ← hS]
  exact hw.le y hy

/-! ### The jump of the derivative -/

/-- The minimum of the effective action. -/
noncomputable def scMin (N : ℕ) (d β : ℝ) : ℝ := ⨅ x : scDomain N, scS β d x.1

theorem IsMinimizer.scMin_eq (hm : IsMinimizer β d x) : scMin N d β = scS β d x := by
  have : Nonempty (scDomain N) := ⟨⟨x, hm.mem⟩⟩
  have hb : BddBelow (Set.range fun y : scDomain N ↦ scS β d y.1) :=
    ⟨scS β d x, by rintro _ ⟨y, rfl⟩; exact hm.le y.1 y.2⟩
  refine le_antisymm (ciInf_le hb ⟨x, hm.mem⟩) (le_ciInf fun y ↦ ?_)
  exact hm.le y.1 y.2

theorem scMin_le (hN : 0 < N) (hβ : 0 < β) (hd : 0 < d) (hx : x ∈ scDomain N) :
    scMin N d β ≤ scS β d x := by
  obtain ⟨m, hm⟩ := exists_isMinimizer (N := N) hN hβ hd
  rw [hm.scMin_eq]; exact hm.le x hx

/-- The derivative of the action in `β` at fixed `x`. -/
theorem hasDerivAt_scS (hβ : β ≠ 0) (d : ℝ) (x : Fin N → ℝ) :
    HasDerivAt (fun β ↦ scS β d x) (-(N / (4 * β ^ 2) * ∑ i, x i) + (N : ℝ) ^ 2 * d) β := by
  have h1 : HasDerivAt (fun β : ℝ ↦ N / (4 * β)) (-(N / (4 * β ^ 2))) β := by
    have := (hasDerivAt_const β (N : ℝ)).div ((hasDerivAt_id β).const_mul 4)
      (mul_ne_zero four_ne_zero hβ)
    refine this.congr_deriv ?_
    simp only [id]; field_simp; ring
  have h2 := (((h1.mul_const (∑ i, x i)).sub_const ((N : ℝ) ^ 2 * d * scF x)).sub_const
    (∑ i, ∑ j ∈ univ.erase i, Real.log |x i - x j|)).add
      (((hasDerivAt_id β).const_mul ((N : ℝ) ^ 2)).mul_const d)
  exact h2.congr_deriv (by ring)

/-- The derivative of the minimal action, where it exists, is that at every minimizer. -/
theorem IsMinimizer.deriv_eq (hN : 0 < N) (hβ : 0 < β) (hd : 0 < d) (hm : IsMinimizer β d x)
    {m' : ℝ} (h : HasDerivAt (scMin N d) m' β) :
    m' = -(N / (4 * β ^ 2) * ∑ i, x i) + (N : ℝ) ^ 2 * d := by
  have h1 := (hasDerivAt_scS hβ.ne' d x).sub h
  have h2 : IsLocalMin ((fun β ↦ scS β d x) - scMin N d) β := by
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    simp only [Pi.sub_apply, hm.scMin_eq, sub_self]
    exact sub_nonneg.mpr (scMin_le hN hb hd hm.mem)
  linarith [h2.hasDerivAt_eq_zero h1]

theorem sum_shift (x : Fin N → ℝ) (t : ℝ) : ∑ i, shift x t i = ∑ i, x i + N * t := by
  simp [shift, sum_add_distrib]

/-- **First-order transition at finite `N`**: the minimum of the action is not differentiable at
`β = 1/d`. -/
theorem not_differentiableAt_scMin (hN : 0 < N) (hd : 0 < d) :
    ¬ DifferentiableAt ℝ (scMin N d) (1 / d) := by
  intro hD
  have hβ : 0 < 1 / d := by positivity
  obtain ⟨x, r, hr, -, -, -, hm, -⟩ := exists_coexistence (N := N) hN hβ hd (by field_simp)
  have h1 := (hm 0 le_rfl hr.le).deriv_eq hN hβ hd hD.hasDerivAt
  have h2 := (hm r hr.le le_rfl).deriv_eq hN hβ hd hD.hasDerivAt
  rw [shift_zero] at h1
  rw [h1, sum_shift] at h2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h3 : 0 < N / (4 * (1 / d) ^ 2) * (N * r) := by positivity
  rw [mul_add] at h2
  linarith

/-- **The jump**: the left derivative of the minimal action at `β = 1/d` exceeds the right
derivative by at least `N² r d² / 4`, `r` the parameter of a coexisting pair. -/
theorem jump_ge (hN : 0 < N) (hd : 0 < d) {r : ℝ}
    (h0 : IsMinimizer (1 / d) d x) (h1 : IsMinimizer (1 / d) d (shift x r)) {L R : ℝ}
    (hL : HasDerivWithinAt (scMin N d) L (Set.Iio (1 / d)) (1 / d))
    (hR : HasDerivWithinAt (scMin N d) R (Set.Ioi (1 / d)) (1 / d)) :
    (N : ℝ) ^ 2 * r * d ^ 2 / 4 ≤ L - R := by
  have hβ : 0 < 1 / d := by positivity
  have hpos : ∀ᶠ b in 𝓝 (1 / d), 0 < b := Ioi_mem_nhds hβ
  have a1 : -(N / (4 * (1 / d) ^ 2) * ∑ i, x i) + (N : ℝ) ^ 2 * d ≤ L := by
    have h2 := ((hasDerivAt_scS hβ.ne' d x).hasDerivWithinAt (s := Set.Iio (1 / d))).sub hL
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h2
    have h3 := le_of_tendsto h2 (b := 0) (by
      filter_upwards [hpos.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with b hb hb1
      rw [slope_def_field]
      refine div_nonpos_of_nonneg_of_nonpos ?_ (sub_nonpos.mpr (le_of_lt hb1))
      simp only [Pi.sub_apply, h0.scMin_eq, sub_self, sub_zero]
      exact sub_nonneg.mpr (scMin_le hN hb hd h0.mem))
    linarith
  have a2 : R ≤ -(N / (4 * (1 / d) ^ 2) * ∑ i, shift x r i) + (N : ℝ) ^ 2 * d := by
    have h2 := ((hasDerivAt_scS hβ.ne' d (shift x r)).hasDerivWithinAt
      (s := Set.Ioi (1 / d))).sub hR
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h2
    have h3 := ge_of_tendsto h2 (b := 0) (by
      filter_upwards [hpos.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with b hb hb1
      rw [slope_def_field]
      refine div_nonneg ?_ (sub_nonneg.mpr (le_of_lt hb1))
      simp only [Pi.sub_apply, h1.scMin_eq, sub_self, sub_zero]
      exact sub_nonneg.mpr (scMin_le hN hb hd h1.mem))
    linarith
  rw [sum_shift] at a2
  have h4 : N / (4 * (1 / d) ^ 2) * (∑ i, x i + N * r) =
      N / (4 * (1 / d) ^ 2) * ∑ i, x i + (N : ℝ) ^ 2 * r * d ^ 2 / 4 := by field_simp
  rw [h4] at a2
  linarith

/-! ### The smallest eigenvalue for `d ≤ 4` -/

/-- The direction that moves every eigenvalue but one. -/
private def dir (k : Fin N) : Fin N → ℝ := fun i ↦ if i = k then 0 else 1

private theorem hasDerivAt_sqrt_dir (hx : ∀ i, 0 < x i) (k i : Fin N) :
    HasDerivAt (fun t ↦ √(x i + t * dir k i)) (dir k i * (√(x i))⁻¹ / 2) 0 := by
  have h2 : HasDerivAt (fun t ↦ x i + t * dir k i) (1 * dir k i) 0 :=
    ((hasDerivAt_id 0).mul_const _).const_add (x i)
  refine (h2.sqrt (by simpa using (hx i).ne')).congr_deriv ?_
  have := Real.sqrt_pos.mpr (hx i)
  rw [zero_mul, add_zero]; field_simp

/-- The derivative of `W` in this direction at a point with `J = 1`. -/
private theorem hasDerivAt_scW_dir (hN : 0 < N) (hx : ∀ i, 0 < x i) (hJ : scJ x = 1)
    (k : Fin N) : HasDerivAt (fun t ↦ scW fun i ↦ x i + t * dir k i)
      (1 / 4 - ((√(x k))⁻¹ / (2 * N) -
        (√(x k))⁻¹ * (∑ j, (√(x k) + √(x j))⁻¹) / (2 * (N : ℝ) ^ 2))) 0 := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hs (i : Fin N) : 0 < √(x i) := Real.sqrt_pos.mpr (hx i)
  have h1 := hasDerivAt_sqrt_dir hx k
  have h2 (i j : Fin N) : HasDerivAt
      (fun t ↦ Real.log ((√(x i + t * dir k i) + √(x j + t * dir k j)) / 2))
      ((dir k i * (√(x i))⁻¹ / 2 + dir k j * (√(x j))⁻¹ / 2) * (√(x i) + √(x j))⁻¹) 0 := by
    have h3 := (((h1 i).add (h1 j)).div_const 2).log (by
      simp only [Pi.add_apply, zero_mul, add_zero]
      have := hs i; have := hs j
      positivity)
    refine h3.congr_deriv ?_
    simp only [Pi.add_apply, zero_mul, add_zero]
    have := hs i; have := hs j
    field_simp
  have h3 := ((HasDerivAt.fun_sum fun i (_ : i ∈ univ) ↦ h1 i).div_const (N : ℝ)).sub
    ((HasDerivAt.fun_sum fun i (_ : i ∈ univ) ↦
      HasDerivAt.fun_sum fun j (_ : j ∈ univ) ↦ h2 i j).div_const (2 * (N : ℝ) ^ 2))
  refine h3.congr_deriv ?_
  have hsum : ∑ i, (√(x i))⁻¹ = N := by
    rw [scJ, div_eq_one_iff_eq hN0] at hJ; exact hJ
  have hdir (i : Fin N) : dir k i = 1 - if i = k then 1 else 0 := by
    unfold dir; split_ifs <;> simp
  have h4 : ∑ i, dir k i * (√(x i))⁻¹ / 2 = (N - (√(x k))⁻¹) / 2 := by
    rw [← sum_div]
    simp only [hdir, sub_mul, one_mul, sum_sub_distrib, hsum, ite_mul, zero_mul, sum_ite_eq',
      mem_univ, ite_true]
  have h5 : ∑ i, ∑ j, (dir k i * (√(x i))⁻¹ / 2 + dir k j * (√(x j))⁻¹ / 2) *
      (√(x i) + √(x j))⁻¹ = (N : ℝ) ^ 2 / 2 - (√(x k))⁻¹ * ∑ j, (√(x k) + √(x j))⁻¹ := by
    have e1 (i j : Fin N) : (dir k i * (√(x i))⁻¹ / 2 + dir k j * (√(x j))⁻¹ / 2) *
        (√(x i) + √(x j))⁻¹ = (√(x i))⁻¹ * (√(x j))⁻¹ / 2 -
          ((if i = k then (√(x i))⁻¹ * (√(x i) + √(x j))⁻¹ / 2 else 0) +
            if j = k then (√(x j))⁻¹ * (√(x i) + √(x j))⁻¹ / 2 else 0) := by
      have := hs i; have := hs j
      rw [hdir, hdir]
      split_ifs <;> field_simp <;> ring
    have e2 : ∑ i, ∑ j, (√(x i))⁻¹ * (√(x j))⁻¹ / 2 = (N : ℝ) ^ 2 / 2 := by
      simp only [← sum_div]
      rw [← sum_mul_sum, hsum]; ring
    simp only [e1, sum_sub_distrib, sum_add_distrib, e2]
    have e3 : ∑ i, ∑ j, (if i = k then (√(x i))⁻¹ * (√(x i) + √(x j))⁻¹ / 2 else 0) =
        (√(x k))⁻¹ * (∑ j, (√(x k) + √(x j))⁻¹) / 2 := by
      rw [sum_comm]
      simp only [sum_ite_eq', mem_univ, ite_true]
      rw [← sum_div, ← mul_sum]
    have e4 : ∑ i, ∑ j, (if j = k then (√(x j))⁻¹ * (√(x i) + √(x j))⁻¹ / 2 else 0) =
        (√(x k))⁻¹ * (∑ j, (√(x k) + √(x j))⁻¹) / 2 := by
      simp only [sum_ite_eq', mem_univ, ite_true]
      rw [← sum_div, ← mul_sum]
      simp only [add_comm]
    rw [e3, e4]; ring
  rw [h4, h5]
  field_simp
  ring

/-- At the critical coupling a minimizer in the weak phase with `J = 1`: the condition on one
eigenvalue. -/
theorem eigenvalue_condition (hN : 0 < N) (hd : 0 < d) (h : β * d = 1)
    (hm : IsMinimizer β d x) (hx : ∀ i, 0 < x i) (hJ : scJ x = 1) (k : Fin N) :
    0 ≤ -(N * d / 4) + d / 2 * ((√(x k))⁻¹ * N - (√(x k))⁻¹ * ∑ j, (√(x k) + √(x j))⁻¹) -
      2 * ∑ j ∈ univ.erase k, (x j - x k)⁻¹ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hw : IsWeak x := ⟨hx, hJ.le⟩
  let y : ℝ → Fin N → ℝ := fun t i ↦ x i + t * dir k i
  have hy0 : y 0 = x := by funext i; simp [y]
  have hdir0 (i : Fin N) : 0 ≤ dir k i := by unfold dir; split_ifs <;> norm_num
  -- the action along the curve
  let A : ℝ → ℝ := fun t ↦ N / (4 * β) * ∑ i, y t i - (N : ℝ) ^ 2 * d * (scW (y t) - 3 / 4) -
    ∑ i, ∑ j ∈ univ.erase i, Real.log (y t i - y t j) + (N : ℝ) ^ 2 * β * d
  have hA {t : ℝ} (ht : IsWeak (y t)) : scS β d (y t) = A t := by
    simp only [scS, scF, ht.scR_eq_zero hN, shift_zero, A, Real.log_abs]
    ring
  have hlog (i j : Fin N) (hij : i ≠ j) : HasDerivAt (fun t ↦ Real.log (y t i - y t j))
      ((dir k i - dir k j) / (x i - x j)) 0 := by
    have h1 (i : Fin N) : HasDerivAt (fun t ↦ y t i) (1 * dir k i) 0 :=
      ((hasDerivAt_id 0).mul_const _).const_add (x i)
    have h2 := ((h1 i).sub (h1 j)).log (by
      simp only [Pi.sub_apply, y, zero_mul, add_zero]
      exact sub_ne_zero.mpr fun h ↦ hij (hm.mem.2 h))
    refine h2.congr_deriv ?_
    simp only [Pi.sub_apply, y, zero_mul, add_zero, one_mul]
  have hsum : HasDerivAt (fun t ↦ ∑ i, y t i) (∑ i, dir k i) 0 :=
    HasDerivAt.fun_sum fun i _ ↦
      (((hasDerivAt_id 0).mul_const (dir k i)).const_add (x i)).congr_deriv (one_mul _)
  have hAd := (((hsum.const_mul (N / (4 * β))).sub
    (((hasDerivAt_scW_dir hN hx hJ k).sub_const (3 / 4)).const_mul ((N : ℝ) ^ 2 * d))).sub
      (HasDerivAt.fun_sum fun i (_ : i ∈ univ) ↦
        HasDerivAt.fun_sum fun j (hj : j ∈ univ.erase i) ↦
          hlog i j (ne_of_mem_erase hj).symm)).add_const ((N : ℝ) ^ 2 * β * d)
  -- it does not decrease for `t > 0`
  have hyw {t : ℝ} (ht : 0 < t) : IsWeak (y t) := by
    refine ⟨fun i ↦ add_pos_of_pos_of_nonneg (hx i) (mul_nonneg ht.le (hdir0 i)), ?_⟩
    rw [← hJ, scJ, scJ]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ ?_) hN0.le
    exact inv_anti₀ (Real.sqrt_pos.mpr (hx i))
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg ht.le (hdir0 i))))
  have hinj : ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (y t) := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, i ≠ j → y t i - y t j ≠ 0 := by
      refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun t h ↦ absurd hij h
      · have hc : ContinuousAt (fun t ↦ y t i - y t j) 0 := by simp only [y]; fun_prop
        have h2 : y 0 i - y 0 j ≠ 0 := by
          rw [hy0]; exact sub_ne_zero.mpr fun h ↦ hij (hm.mem.2 h)
        filter_upwards [hc.eventually_ne h2] with t ht _ using ht
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds] with t ht i j hij
    by_contra hne
    exact ht i j hne (sub_eq_zero.mpr hij)
  have hD := hAd.hasDerivWithinAt (s := Set.Ioi 0)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hD
  have hD0 := ge_of_tendsto hD (b := 0) (by
    filter_upwards [hinj, self_mem_nhdsWithin] with t h1 h2
    have h3 : IsWeak (y t) := hyw h2
    have h4 := hm.le (y t) ⟨fun i ↦ (h3.1 i).le, h1⟩
    rw [hA h3] at h4
    have h5 : scS β d x = A 0 := by rw [← hA (by rw [hy0]; exact hw), hy0]
    rw [h5] at h4
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr (le_of_lt h2)))
  -- evaluation of the derivative
  have e1 : ∑ i, dir k i = N - 1 := by
    have hdir (i : Fin N) : dir k i = 1 - if i = k then 1 else 0 := by
      unfold dir; split_ifs <;> simp
    simp [hdir, sum_sub_distrib]
  have e2 : ∑ i, ∑ j ∈ univ.erase i, (dir k i - dir k j) / (x i - x j) =
      2 * ∑ j ∈ univ.erase k, (x j - x k)⁻¹ := by
    have e3 : ∀ i ∈ univ.erase k,
        ∑ j ∈ univ.erase i, (dir k i - dir k j) / (x i - x j) = (x i - x k)⁻¹ := by
      intro i hi
      have hik : i ≠ k := ne_of_mem_erase hi
      rw [sum_eq_single_of_mem k (mem_erase.mpr ⟨hik.symm, mem_univ k⟩)]
      · simp [dir, hik]
      · intro j _ hjk; simp [dir, hik, hjk]
    have e4 : ∑ j ∈ univ.erase k, (dir k k - dir k j) / (x k - x j) =
        ∑ j ∈ univ.erase k, (x j - x k)⁻¹ := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≠ k := ne_of_mem_erase hj
      simp only [dir, hjk, ite_true, ite_false, zero_sub]
      rw [← neg_sub (x j) (x k), neg_div_neg_eq, one_div]
    rw [← add_sum_erase univ _ (mem_univ k), sum_congr rfl e3, e4]
    ring
  rw [e1, e2] at hD0
  refine hD0.trans (le_of_eq ?_)
  have hβd : β = 1 / d := by rw [eq_div_iff hd.ne']; exact h
  rw [hβd]
  field_simp
  ring

/-- **The coexistence interval closes for `d ≤ 4`**: every minimizer at `β = 1/d` satisfies
`min_i x_i + r ≤ 1/N`. -/
theorem IsMinimizer.critical_le (hN : 0 < N) (hd : 0 < d) (hd4 : d ≤ 4)
    (hm : IsMinimizer (1 / d) d x) : ∃ k, x k + scR x ≤ 1 / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hβ : 0 < 1 / d := by positivity
  have h1 : 1 / d * d = 1 := by field_simp
  obtain ⟨hw, hpos, hJ⟩ := hm.shift_scR hN hβ hd h1
  set w := shift x (scR x) with hwdef
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨k, hk⟩ := Finite.exists_min w
  refine ⟨k, ?_⟩
  change w k ≤ 1 / N
  have hc := eigenvalue_condition hN hd h1 hw hpos hJ k
  have hs (i : Fin N) : 0 < √(w i) := Real.sqrt_pos.mpr (hpos i)
  have hsum : (N : ℝ) = ∑ i, (√(w i))⁻¹ := by
    rw [scJ, div_eq_one_iff_eq hN0.ne'] at hJ; exact hJ.symm
  -- the terms of the other eigenvalues are nonpositive
  have hterm (j : Fin N) (hj : j ∈ univ.erase k) :
      d / 2 * ((√(w k))⁻¹ * (√(w j))⁻¹ - (√(w k))⁻¹ * (√(w k) + √(w j))⁻¹) ≤
        2 * (w j - w k)⁻¹ := by
    have hjk : j ≠ k := ne_of_mem_erase hj
    have hlt : w k < w j := lt_of_le_of_ne (hk j) fun h ↦ hjk (hw.mem.2 h).symm
    have hlt' : √(w k) < √(w j) := Real.sqrt_lt_sqrt (hpos k).le hlt
    have a := hs k
    have b := hs j
    have c := sub_pos.mpr hlt'
    have e : w j - w k = (√(w j) - √(w k)) * (√(w k) + √(w j)) := by
      linear_combination -(Real.sq_sqrt (hpos j).le) + Real.sq_sqrt (hpos k).le
    have e' : (√(w k))⁻¹ * (√(w j))⁻¹ - (√(w k))⁻¹ * (√(w k) + √(w j))⁻¹ =
        (√(w j) * (√(w k) + √(w j)))⁻¹ := by field_simp; ring
    rw [e, e', ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have f1 : d / 2 * (√(w j) - √(w k)) ≤ 2 * √(w j) := by nlinarith
    have f2 := mul_le_mul_of_nonneg_right f1 (add_pos a b).le
    linarith
  have hsum2 := sum_le_sum hterm
  rw [← mul_sum, ← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum] at hsum2
  have s1 := add_sum_erase univ (fun j ↦ (√(w j))⁻¹) (mem_univ k)
  have s2 := add_sum_erase univ (fun j ↦ (√(w k) + √(w j))⁻¹) (mem_univ k)
  have key : 0 ≤ -(N * d / 4) + d / 2 * ((√(w k))⁻¹ * (√(w k))⁻¹ -
      (√(w k))⁻¹ * (√(w k) + √(w k))⁻¹) := by
    have s3 : (√(w k))⁻¹ * N = (√(w k))⁻¹ * (√(w k))⁻¹ +
        (√(w k))⁻¹ * ∑ j ∈ univ.erase k, (√(w j))⁻¹ := by rw [hsum, ← s1]; ring
    rw [s3, ← s2] at hc
    linarith
  have a := hs k
  have e : (√(w k))⁻¹ * (√(w k))⁻¹ - (√(w k))⁻¹ * (√(w k) + √(w k))⁻¹ = 1 / (2 * w k) := by
    have := Real.sq_sqrt (hpos k).le
    conv_rhs => rw [← this]
    field_simp; ring
  rw [e] at key
  have hwk := hpos k
  have h5 : d / 2 * (1 / (2 * w k)) = d / 4 * (1 / w k) := by field_simp; ring
  rw [h5] at key
  have h6 : (N : ℝ) ≤ 1 / w k := by
    by_contra hlt
    have := mul_lt_mul_of_pos_left (not_le.mp hlt) (show 0 < d / 4 by positivity)
    linarith
  rw [le_div_iff₀ hwk] at h6
  rw [le_div_iff₀ hN0]
  linarith

end LGT.OneLink
