/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.SmallCoupling
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The formula `H_N(h, q) ≈ exp[N² (h² / 4 - P(x))]` at a fixed small coupling

Equation `Hfunct_res` of arXiv:2008.00773 as a limit at a fixed real `h`: if `N → ∞`,
`q / N → x` with `0 < x ≤ y³`, `0 < y < 1`, and `h² < (1 - y)³`, then
`N⁻² log H_N(h, q) → h² / 4 - P(x)` (`LGT.OneLink.tendsto_log_seriesH_small`), where the series
`Px_def` converges. With `y = x^{1/3}` the condition is `h² < (1 - x^{1/3})³`
(`LGT.OneLink.tendsto_log_seriesH_rpow`), which tends to `h² < 1`, the strong-coupling
region of the Gross–Witten–Wadia model, as `x → 0`. For larger `h` the limit is still given by
`LGT.OneLink.tendsto_log_realH`.
-/

open Finset PowerSeries Filter

open scoped Topology

namespace LGT.OneLink

/-! ### Power series inside their disc of convergence -/

theorem AbsConv.mono {ρ t : ℝ} {f : ℝ⟦X⟧} (h : AbsConv ρ f) (h0 : 0 ≤ t) (ht : t ≤ ρ) :
    AbsConv t f :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 ht n) (abs_nonneg _)) h

theorem AbsConv.hasDerivAt {ρ t : ℝ} {f : ℝ⟦X⟧} (h : AbsConv ρ (d⁄dX f)) (ht : |t| < ρ) :
    HasDerivAt (evalR f) (evalR (d⁄dX f) t) t := by
  have hρ : 0 < ρ := (abs_nonneg t).trans_lt ht
  have hu : Summable fun n : ℕ ↦ |coeff n f| * (n * ρ ^ (n - 1)) := by
    refine (summable_nat_add_iff 1).mp (h.congr fun n ↦ ?_)
    rw [coeff_derivative, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
      Nat.add_sub_cancel]
    push_cast
    ring
  have hb (n : ℕ) (y : ℝ) (hy : |y| ≤ ρ) :
      ‖coeff n f * (n * y ^ (n - 1))‖ ≤ |coeff n f| * (n * ρ ^ (n - 1)) := by
    rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs y, Real.norm_natCast, Real.norm_eq_abs]
    gcongr
  have h1 := hasDerivAt_tsum_of_isPreconnected (g := fun n y ↦ coeff n f * y ^ n)
    (g' := fun n y ↦ coeff n f * (n * y ^ (n - 1))) (y₀ := 0) (y := t)
    hu (Metric.isOpen_ball (x := (0 : ℝ)))
    (convex_ball (0 : ℝ) ρ).isPreconnected
    (fun n y _ ↦ (hasDerivAt_pow n y).const_mul _)
    (fun n y hy ↦ hb n y (by simpa using (mem_ball_zero_iff.mp hy).le)) (by simpa using hρ)
    (summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
      have : m ≠ 0 := by simpa using hm
      simp [this]) (by simpa using ht)
  change HasDerivAt (fun z ↦ ∑' n : ℕ, coeff n f * z ^ n) _ t
  convert h1 using 1
  rw [(hu.of_norm_bounded fun n ↦ hb n t ht.le).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, evalR, coeff_derivative,
    Nat.add_sub_cancel]
  exact tsum_congr fun n ↦ by push_cast; ring

theorem AbsConv.of_derivative {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℝ⟦X⟧} (h : AbsConv ρ (d⁄dX f)) :
    AbsConv ρ f := by
  refine (summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun n ↦ ?_) (Summable.mul_left ρ h))
  rw [coeff_derivative, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), pow_succ]
  have h1 : (1 : ℝ) ≤ n + 1 := by
    have : (0 : ℝ) ≤ n := by positivity
    linarith
  calc |coeff (n + 1) f| * (ρ ^ n * ρ) = ρ * (|coeff (n + 1) f| * 1 * ρ ^ n) := by ring
    _ ≤ _ := by gcongr

theorem AbsConv.continuousOn {ρ : ℝ} {f : ℝ⟦X⟧} (h : AbsConv ρ f) :
    ContinuousOn (evalR f) (Set.Icc 0 ρ) :=
  continuousOn_tsum (fun n ↦ by fun_prop) h fun n t ht ↦ by
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg ht.1]
    have := ht.1
    have := ht.2
    gcongr

@[simp] theorem evalR_at_zero (f : ℝ⟦X⟧) : evalR f 0 = constantCoeff f := by
  rw [evalR, tsum_eq_single 0 fun m hm ↦ by simp [hm]]
  simp

/-! ### Monotonicity of the coupling -/

theorem strictMonoOn_couplingK {x K : ℝ} (hx : 0 < x) (h1 : K < 1) :
    StrictMonoOn (couplingK x) (Set.Icc 0 K) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 K) (fun k hk ↦
    (hasDerivAt_couplingK hk.1 (hk.2.trans_lt h1)).continuousAt.continuousWithinAt) fun k hk ↦ ?_
  rw [interior_Icc] at hk
  have h0 := hk.1
  have h2 : k < 1 := hk.2.trans h1
  have hb : 0 < 1 - k := sub_pos.mpr h2
  rw [(hasDerivAt_couplingK h0.le h2).deriv]
  have e : couplingK' x k = (1 / (1 + k) + x / (1 - k)) *
      ((1 - k) / (1 + k) ^ 2 + x * (1 + k) / (1 - k) ^ 2) := by
    rw [couplingK']; field_simp; ring
  rw [e]
  positivity

/-! ### The sums in terms of the parameter -/

/-- The generating function of the coefficients of `h² / 4 - P(x)` at a real `x`, a power series
in `s = h² / 4`. -/
noncomputable def planar (x : ℝ) : ℝ⟦X⟧ :=
  mk fun n ↦ if n = 0 then 0 else evalR (limitSeries n) x

theorem derivative_theta_planar (x : ℝ) (P : Param) :
    d⁄dX (theta (planar x)) = mk fun n ↦ evalR (coeff n P.u) x := by
  ext n
  rw [coeff_derivative, coeff_theta, planar, coeff_mk, coeff_mk, ← P.sq_mul_limitSeries,
    ite_eq_right (Nat.succ_ne_zero n)]
  simp only [evalR, coeff_C_mul, mul_assoc, tsum_mul_left]
  push_cast
  ring

namespace Region

variable {x y s : ℝ}

theorem absConv_u (r : Region x y s) : AbsConv s (d⁄dX (theta (planar x))) := by
  obtain ⟨P⟩ := nonempty_param
  rw [derivative_theta_planar x P]
  refine ((r.conv_u P).norm r.hx r.hs).congr fun n ↦ ?_
  rw [coeff_mk, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg r.hs n)]

theorem absConv_derivative (r : Region x y s) : AbsConv s (d⁄dX (planar x)) := by
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (abs_nonneg _) (pow_nonneg r.hs n))
    (fun n ↦ mul_le_mul_of_nonneg_right ?_ (pow_nonneg r.hs n)) r.absConv_u
  rw [coeff_derivative, coeff_derivative, coeff_theta, abs_mul, abs_mul, abs_mul]
  have h1 : (1 : ℝ) ≤ |((n + 1 : ℕ) : ℝ)| := by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast Nat.le_add_left 1 n
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact le_mul_of_one_le_left (abs_nonneg _) h1

/-- The value of `(s d/ds)²` of the planar function in terms of the parameter. -/
theorem evalR_u (r : Region x y s) (hx0 : 0 < x) {K : ℝ} (h0 : 0 ≤ K) (h1 : K < 1)
    (hK : couplingK x K = s) :
    evalR (d⁄dX (theta (planar x))) s = limitV x K := by
  obtain ⟨P⟩ := nonempty_param
  have hU : evalR (d⁄dX (theta (planar x))) s = eval₂ x s P.u := by
    rw [derivative_theta_planar x P]; simp [evalR, eval₂]
  let wf : ℝ → ℝ := fun t ↦ eval₂ x t P.W
  -- the relations between the sums, at every `t ≤ s`
  have hrel (t : ℝ) (ht0 : 0 ≤ t) (hts : t ≤ s) :
      4 * t * (1 + 2 * wf t) ^ 2 =
        ((1 + 2 * wf t) ^ 2 - 1) * (1 + x * (1 + 2 * wf t)) ^ 2 ∧
      eval₂ x t P.u * (1 + x * (1 + 2 * wf t)) = 1 := by
    have r' := r.mono ht0 hts
    have hx := r.hx
    have cC (c : ℝ) := absConv₂_C (x := x) (s := t) (absConv_C (x := x) c)
    have cW := r'.conv_W P
    have cu := r'.conv_u P
    have cX := absConv₂_X (x := x) (s := t)
    have cx : AbsConv₂ x t xx ∧ eval₂ x t xx = evalR X x := absConv₂_C (absConv_X (x := x))
    have eC (c : ℝ) : eval₂ x t (C (C c)) = c := (cC c).2.trans (evalR_C c x)
    have ex : eval₂ x t xx = x := cx.2.trans (evalR_X x)
    -- `Z = 1 + 2 W`, `D = 1 + x Z`
    have cZ := (cC 1).1.add hx ht0 ((cC 2).1.mul hx ht0 cW).1
    have eZ : eval₂ x t (C (C 1) + C (C 2) * P.W) = 1 + 2 * wf t := by
      rw [cZ.2, ((cC 2).1.mul hx ht0 cW).2, eC, eC]
    have cxZ := cx.1.mul hx ht0 cZ.1
    have cD := (cC 1).1.add hx ht0 cxZ.1
    have eD : eval₂ x t (C (C 1) + xx * (C (C 1) + C (C 2) * P.W)) = 1 + x * (1 + 2 * wf t) := by
      rw [cD.2, cxZ.2, eZ, eC, ex]
    have cZ2 := cZ.1.mul hx ht0 cZ.1
    have cD2 := cD.1.mul hx ht0 cD.1
    have cZm := cZ2.1.add hx ht0 (cC (-1)).1
    have cL := ((cC 4).1.mul hx ht0 cX.1)
    have hc1 : (C (C 1) : Biv) = 1 := by simp
    have hc2 : (C (C 2) : Biv) = 2 := by rw [map_ofNat, map_ofNat]
    have hc4 : (C (C 4) : Biv) = 4 := by rw [map_ofNat, map_ofNat]
    have hcm : (C (C (-1)) : Biv) = -1 := by simp
    constructor
    · have h2 : C (C 4) * X * ((C (C 1) + C (C 2) * P.W) * (C (C 1) + C (C 2) * P.W)) =
          ((C (C 1) + C (C 2) * P.W) * (C (C 1) + C (C 2) * P.W) + C (C (-1))) *
          ((C (C 1) + xx * (C (C 1) + C (C 2) * P.W)) *
            (C (C 1) + xx * (C (C 1) + C (C 2) * P.W))) := by
        rw [hc1, hc2, hc4, hcm]
        linear_combination P.W_relation
      have h3 := congrArg (eval₂ x t) h2
      rw [(cL.1.mul hx ht0 cZ2.1).2, cL.2, cX.2, cZ2.2, (cZm.1.mul hx ht0 cD2.1).2, cZm.2, cZ2.2,
        cD2.2, eC, eC, eZ, eD] at h3
      linear_combination h3
    · have h2 : P.u * (C (C 1) + xx * (C (C 1) + C (C 2) * P.W)) = C (C 1) := by
        rw [hc1, hc2]; exact P.u_relation
      have h3 := congrArg (eval₂ x t) h2
      rwa [(cu.mul hx ht0 cD.1).2, eD, eC] at h3
  -- `Z > 0` by continuity
  have hcont : ContinuousOn wf (Set.Icc 0 s) := by
    have h2 : AbsConv s (PowerSeries.mk fun n ↦ evalR (coeff n P.W) x) := by
      refine ((r.conv_W P).norm r.hx r.hs).congr fun n ↦ ?_
      rw [coeff_mk, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg r.hs n)]
    refine h2.continuousOn.congr fun t _ ↦ ?_
    simp [wf, evalR, eval₂]
  have hw0 : wf 0 = 0 := by
    have : coeff 0 P.W = 0 := by simp [Param.W, P.K_zero]
    simp only [wf, eval₂]
    rw [tsum_eq_single 0 fun m hm ↦ by simp [hm], this]
    simp [evalR]
  have hZpos : 0 < 1 + 2 * wf s := by
    by_contra hneg
    have h3 : (-1 / 2 : ℝ) ∈ Set.Icc (wf s) (wf 0) := ⟨by linarith, by rw [hw0]; norm_num⟩
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc' r.hs hcont h3
    have h4 := (hrel t ht.1 ht.2).1
    rw [e] at h4
    norm_num at h4
  obtain ⟨h2, h3⟩ := hrel s r.hs le_rfl
  set Z := 1 + 2 * wf s with hZ
  have hD : 0 < 1 + x * Z := by have := r.hx; positivity
  have hZ1 : 1 ≤ Z := by
    have h4 : 0 ≤ (Z ^ 2 - 1) * (1 + x * Z) ^ 2 := by
      rw [← h2]; have := r.hs; positivity
    have h5 : 0 ≤ Z ^ 2 - 1 := nonneg_of_mul_nonneg_left h4 (by positivity)
    nlinarith
  -- the parameter `(Z - 1) / (Z + 1)` is `K`
  let K' : ℝ := (Z - 1) / (Z + 1)
  have k0 : 0 ≤ K' := div_nonneg (by linarith) (by linarith)
  have k1 : K' < 1 := by
    have : 0 < Z + 1 := by linarith
    rw [div_lt_one this]; linarith
  have a1 : 1 / (1 + K') = (Z + 1) / (2 * Z) := by
    have : 0 < Z + 1 := by linarith
    simp only [K']; field_simp; ring
  have a2 : x / (1 - K') = x * (Z + 1) / 2 := by
    have : 0 < Z + 1 := by linarith
    have e1 : 1 - K' = 2 / (Z + 1) := by simp only [K']; field_simp; ring
    rw [e1]; field_simp
  have hK' : couplingK x K' = s := by
    have : 0 < Z + 1 := by linarith
    rw [couplingK, a1, a2]
    simp only [K']
    field_simp
    linear_combination -h2
  have hKK : K' = K := by
    have hm : max K' K < 1 := max_lt k1 h1
    exact (strictMonoOn_couplingK hx0 hm).injOn ⟨k0, le_max_left _ _⟩ ⟨h0, le_max_right _ _⟩
      (hK'.trans hK.symm)
  rw [hU, eq_div_of_mul_eq hD.ne' h3, ← hKK, limitV]
  have : 0 < Z + 1 := by linarith
  have e1 : 1 - K' = 2 / (Z + 1) := by simp only [K']; field_simp; ring
  have e2 : 1 + K' = 2 * Z / (Z + 1) := by simp only [K']; field_simp; ring
  rw [e1, e2]
  field_simp

/-- The planar function in terms of the parameter. -/
theorem evalR_planar (r : Region x y s) (hx0 : 0 < x) {K : ℝ} (h0 : 0 ≤ K) (h1 : K < 1)
    (hK : couplingK x K = s) : evalR (planar x) s = limitF x K := by
  -- a slightly larger radius
  let ρ : ℝ := (s + (1 - y) ^ 3 / 4) / 2
  have hsy := r.hsy
  have hρ : s < ρ := by simp only [ρ]; linarith
  have r' : Region x y ρ :=
    ⟨r.hx, r.hy0, r.hy1, r.hxy, r.hs.trans hρ.le, by simp only [ρ]; linarith⟩
  have hk1 : ∀ k ∈ Set.Icc 0 K, k < 1 := fun k hk ↦ hk.2.trans_lt h1
  have hle : ∀ k ∈ Set.Icc 0 K, couplingK x k ≤ s := fun k hk ↦ by
    rw [← hK]
    exact (strictMonoOn_couplingK hx0 h1).monotoneOn hk ⟨h0, le_rfl⟩ hk.2
  have hnn : ∀ k ∈ Set.Icc 0 K, 0 ≤ couplingK x k := fun k hk ↦ couplingK_nonneg hk.1
  have habs : ∀ k ∈ Set.Icc 0 K, |couplingK x k| < ρ := fun k hk ↦ by
    rw [abs_of_nonneg (hnn k hk)]; exact (hle k hk).trans_lt hρ
  have hcont : ContinuousOn (couplingK x) (Set.Icc 0 K) := fun k hk ↦
    (hasDerivAt_couplingK hk.1 (hk1 k hk)).continuousAt.continuousWithinAt
  have hmaps : Set.MapsTo (couplingK x) (Set.Icc 0 K) (Set.Icc 0 ρ) := fun k hk ↦
    ⟨hnn k hk, ((hle k hk).trans hρ.le)⟩
  have hcV : ContinuousOn (fun k ↦ limitV x k * couplingK' x k) (Set.Icc 0 K) := by
    refine ((r'.absConv_u.continuousOn.comp hcont hmaps).mul
      (continuousOn_couplingK' x h1)).congr fun k hk ↦ ?_
    rw [Pi.mul_apply, Function.comp_apply,
      (r.mono (hnn k hk) (hle k hk)).evalR_u hx0 hk.1 (hk1 k hk) rfl]
  -- first integration
  have hR (k : ℝ) (hk : k ∈ Set.Icc 0 K) :
      evalR (theta (planar x)) (couplingK x k) = limitR x k := by
    have hsub : Set.Icc 0 k ⊆ Set.Icc 0 K := Set.Icc_subset_Icc_right hk.2
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcV
    have h := tendsto_of_deriv (ι := ℕ) (l := atTop) (C := C) hk.1
      (f := fun _ k ↦ evalR (theta (planar x)) (couplingK x k))
      (f' := fun _ k ↦ limitV x k * couplingK' x k) (g := limitR x)
      (g' := fun k ↦ limitV x k * couplingK' x k)
      (fun _ j hj ↦ by
        have hj' := hsub hj
        have := (r'.absConv_u.hasDerivAt (habs j hj')).comp j
          (hasDerivAt_couplingK hj.1 (hk1 j hj'))
        rwa [(r.mono (hnn j hj') (hle j hj')).evalR_u hx0 hj.1 (hk1 j hj') rfl] at this)
      (fun _ ↦ hcV.mono hsub)
      (Eventually.of_forall fun _ j hj ↦ hC j (hsub (Set.Ioc_subset_Icc_self hj)))
      (fun j hj ↦ hasDerivAt_limitR hx0 hj.1 (hk1 j (hsub hj))) (hcV.mono hsub)
      (fun _ ↦ by simp [limitR, theta_apply]) (fun _ _ ↦ tendsto_const_nhds)
    exact tendsto_nhds_unique tendsto_const_nhds h
  -- second integration
  have hL (k : ℝ) (hk : k ∈ Set.Ioc 0 K) :
      evalR (d⁄dX (planar x)) (couplingK x k) = limitL x k := by
    have hk' := Set.Ioc_subset_Icc_self hk
    have hkk := hk1 k hk'
    have hb' : 0 < 1 - k := sub_pos.mpr hkk
    have h3 := hk.1
    have hpos : 0 < couplingK x k := by rw [couplingK]; positivity
    have h4 := hR k hk'
    rw [theta_apply, AbsConv.evalR_mul hpos.le absConv_X
      (r'.absConv_derivative.mono hpos.le ((hle k hk').trans hρ.le)), evalR_X] at h4
    rw [eq_div_of_mul_eq hpos.ne' ((mul_comm _ _).trans h4), limitR, couplingK, limitL]
    field_simp
  have hcL : ContinuousOn (fun k ↦ evalR (d⁄dX (planar x)) (couplingK x k) * couplingK' x k)
      (Set.Icc 0 K) :=
    (r'.absConv_derivative.continuousOn.comp hcont hmaps).mul (continuousOn_couplingK' x h1)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcL
  have hcL' : ContinuousOn (fun k ↦ limitL x k * couplingK' x k) (Set.Icc 0 K) := by
    have hL : ContinuousOn (limitL x) (Set.Icc 0 K) := fun k hk ↦ by
      have hb' : 0 < 1 - k := sub_pos.mpr (hk1 k hk)
      have h3 := hk.1
      have e1 : 1 - k ≠ 0 := hb'.ne'
      have e2 : 1 + k ≠ 0 := by positivity
      have e3 : (1 + k) ^ 2 ≠ 0 := by positivity
      have e4 : (1 / (1 + k) + x / (1 - k)) ^ 2 ≠ 0 := by positivity
      unfold limitL
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
    exact hL.mul (continuousOn_couplingK' x h1)
  have h := tendsto_of_deriv (ι := ℕ) (l := atTop) (C := C) h0
    (f := fun _ k ↦ evalR (planar x) (couplingK x k))
    (f' := fun _ k ↦ evalR (d⁄dX (planar x)) (couplingK x k) * couplingK' x k) (g := limitF x)
    (g' := fun k ↦ limitL x k * couplingK' x k)
    (fun _ j hj ↦ (r'.absConv_derivative.hasDerivAt (habs j hj)).comp j
      (hasDerivAt_couplingK hj.1 (hk1 j hj)))
    (fun _ ↦ hcL) (Eventually.of_forall fun _ j hj ↦ hC j (Set.Ioc_subset_Icc_self hj))
    (fun j hj ↦ hasDerivAt_limitF hx0 hj.1 (hk1 j hj)) hcL'
    (fun _ ↦ by
      have h3 : (1 + x) / (1 + x) = 1 := div_self (by positivity)
      simp [limitF, planar, h3])
    (fun j hj ↦ by rw [← hL j hj]; exact tendsto_const_nhds)
  rw [← hK]
  exact tendsto_nhds_unique tendsto_const_nhds h

end Region

/-! ### The theorem in the variable `h` -/

private theorem tsum_even {f : ℕ → ℝ} (h : ∀ j, ¬ 2 ∣ j → f j = 0) :
    ∑' j, f j = ∑' k, f (2 * k) :=
  (Function.Injective.tsum_eq (g := fun k : ℕ ↦ 2 * k) (fun a b hab ↦ by simpa using hab)
    (fun j hj ↦ by
      by_contra hn
      exact hj (h j fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩))).symm

/-- `H_N(h, q)` as the sum of the series in `h`. -/
theorem evalR_seriesH (N q : ℕ) (h : ℝ) :
    evalR (seriesH N q) h = realH N q ((N : ℝ) ^ 2 * (h ^ 2 / 4)) := by
  rw [evalR, tsum_even fun j hj ↦ by rw [seriesH, coeff_mk, ite_eq_right hj, zero_mul],
    realH, evalR]
  refine tsum_congr fun k ↦ ?_
  rw [seriesH, coeff_mk, ite_eq_left (dvd_mul_right 2 k), Nat.mul_div_cancel_left _ two_pos,
    seriesHt, coeff_mk, pow_mul, pow_mul]
  have : ((N : ℝ) ^ 2 * (h ^ 2 / 4)) ^ k = ((N / 2 : ℝ) ^ 2) ^ k * (h ^ 2) ^ k := by
    rw [← mul_pow]; congr 1; ring
  rw [this]
  ring

theorem evalR_exponent {x : ℝ} (hx : |x| < 1) (h : ℝ) :
    evalR (C (1 / 4 : ℝ) * X ^ 2 - seriesP x) h = evalR (planar x) (h ^ 2 / 4) := by
  have h0 (j : ℕ) (hj : ¬(2 ∣ j ∧ j ≠ 0)) : coeff j (C (1 / 4 : ℝ) * X ^ 2 - seriesP x) = 0 := by
    have e2 : j ≠ 2 := fun h ↦ hj ⟨by simp [h], by simp [h]⟩
    rw [map_sub, coeff_C_mul, coeff_X_pow, seriesP, coeff_mk, ite_eq_right hj, ite_eq_right e2]
    simp
  rw [evalR, tsum_even fun j hj ↦ by rw [h0 j fun hh ↦ hj hh.1, zero_mul], evalR]
  refine tsum_congr fun k ↦ ?_
  cases k with
  | zero => rw [h0 _ (by simp), planar, coeff_mk]; simp
  | succ k =>
    obtain ⟨P, r, hP, -⟩ := Scales.exists_tendsto.{0} (scales_logCoeff k)
    rw [coeff_exponent (hP x hx), planar, coeff_mk, ite_eq_right (Nat.succ_ne_zero k), evalR,
      (hP x hx).tsum_eq, pow_mul, pow_mul, div_eq_mul_one_div (h ^ 2) 4, mul_pow]
    have : ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
    rw [this]
    ring

/-- **Equation `Hfunct_res` of arXiv:2008.00773 at a fixed real coupling.** Let `N → ∞` and
`q / N → x` with `0 < x ≤ y³`, `0 < y < 1`, and let `h² < (1 - y)³`. Then
`N⁻² log H_N(h, q) → h² / 4 - P(x)`. -/
theorem tendsto_log_seriesH_small {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {N q : ι → ℕ} {x y h : ℝ} (hx : 0 < x) (hy0 : 0 < y) (hy1 : y < 1) (hxy : x ≤ y ^ 3)
    (hh : h ^ 2 < (1 - y) ^ 3) (hN : Tendsto N l atTop)
    (hq : Tendsto (fun i ↦ (q i : ℝ) / N i) l (𝓝 x)) :
    Tendsto (fun i ↦ Real.log (evalR (seriesH (N i) (q i)) h) / (N i : ℝ) ^ 2) l
      (𝓝 (evalR (C (1 / 4 : ℝ) * X ^ 2 - seriesP x) h)) := by
  have r : Region x y (h ^ 2 / 4) := ⟨hx.le, hy0, hy1, hxy, by positivity, by linarith⟩
  obtain ⟨K, h0, h1, hK⟩ := exists_couplingK hx r.hs
  rw [evalR_exponent (by rw [abs_of_pos hx]; exact r.x_lt_one), r.evalR_planar hx h0 h1 hK]
  simp only [evalR_seriesH, ← hK]
  exact tendsto_log_realH hx hN hq h0 h1

/-- The same with the explicit condition `h² < (1 - x^{1/3})³`, `0 < x < 1`. -/
theorem tendsto_log_seriesH_rpow {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {N q : ι → ℕ} {x h : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hh : h ^ 2 < (1 - x ^ (1 / 3 : ℝ)) ^ 3) (hN : Tendsto N l atTop)
    (hq : Tendsto (fun i ↦ (q i : ℝ) / N i) l (𝓝 x)) :
    Tendsto (fun i ↦ Real.log (evalR (seriesH (N i) (q i)) h) / (N i : ℝ) ^ 2) l
      (𝓝 (evalR (C (1 / 4 : ℝ) * X ^ 2 - seriesP x) h)) := by
  refine tendsto_log_seriesH_small hx (Real.rpow_pos_of_pos hx _)
    (Real.rpow_lt_one hx.le hx1 (by norm_num)) (le_of_eq ?_) hh hN hq
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  norm_num

/-- For every real `h` and `x > 0` the limit of `N⁻² log H_N(h, q)` exists. -/
theorem exists_tendsto_log_seriesH {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {N q : ι → ℕ} {x : ℝ} (hx : 0 < x) (h : ℝ) (hN : Tendsto N l atTop)
    (hq : Tendsto (fun i ↦ (q i : ℝ) / N i) l (𝓝 x)) :
    ∃ K, 0 ≤ K ∧ K < 1 ∧ h ^ 2 / 4 = K * (1 / (1 + K) + x / (1 - K)) ^ 2 ∧
      Tendsto (fun i ↦ Real.log (evalR (seriesH (N i) (q i)) h) / (N i : ℝ) ^ 2) l
        (𝓝 (limitF x K)) := by
  obtain ⟨K, h0, h1, hK⟩ := exists_couplingK hx (by positivity : 0 ≤ h ^ 2 / 4)
  refine ⟨K, h0, h1, hK.symm, ?_⟩
  simp only [evalR_seriesH, ← hK]
  exact tendsto_log_realH hx hN hq h0 h1

end LGT.OneLink
