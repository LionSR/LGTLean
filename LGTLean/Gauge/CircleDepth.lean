/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.CircleDivergence
import LGTLean.Net.AngularDepth
import LGTLean.Net.PhaseSlip
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The activation energy on a connected graph

A link rotation transfers an angle between the two ends of an edge.
For any connected graph the conserved total phase is the only constraint
on such motions. The depth for single-link resampling of the cosine action
depends only on the number of vertices.

For the upper bound, a minimum on a component of a strict sublevel
must be homogeneous with positive real part. One phase slip takes a
nontrivial such minimum to a lower energy. For the lower bound, a
neighborhood of the first winding is isolated up to the saddle height.
-/

noncomputable section

open Finset Real Filter Topology MeasureTheory

namespace LGT.Lattice

open HeatBath.Landscape AngleModel

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
  {Λ : Lattice V E} {r : V} {x : E → Circle} {a : ℝ}

private theorem pair_motion (p : ∀ v, Λ.Path v r) (x : E → Circle)
    {j k : V} (hjk : j ≠ k) :
    ∃ u : ℝ → E → Circle, Continuous u ∧ u 0 = x ∧
      (∀ t, Λ.circleAction (u t) = Λ.circleAction x +
        ((Λ.circleDivergence j x : ℂ).re + (Λ.circleDivergence k x : ℂ).re) * (1 - cos t) +
        ((Λ.circleDivergence j x : ℂ).im - (Λ.circleDivergence k x : ℂ).im) * sin t) ∧
      (∀ t, Λ.circleDivergence j (u t) = Λ.circleDivergence j x * Circle.exp t) ∧
      ∀ t v, v ≠ j → v ≠ k → Λ.circleDivergence v (u t) = Λ.circleDivergence v x := by
  let q (v : V) : ℝ := (if v = j then 1 else 0) - (if v = k then 1 else 0)
  obtain ⟨u, hu, h0, he⟩ := circleDivergence_motion p x (q := q)
    (by simp [q, sum_sub_distrib])
  refine ⟨u, hu, h0, ?_, fun t ↦ by simp [he, q, hjk], fun t v hj hk ↦ by
    simp [he, q, hj, hk]⟩
  intro t
  let d (v : V) := (Λ.circleDivergence v x : ℂ).re - (Λ.circleDivergence v (u t) : ℂ).re
  have hd (v : V) : d v = (if v = j then d j else 0) + (if v = k then d k else 0) := by
    by_cases hj : v = j
    · simp [hj, hjk]
    by_cases hk : v = k
    · simp [hk, hjk.symm]
    simp [d, he, q, hj, hk]
  have hh : Λ.circleAction (u t) - Λ.circleAction x = d j + d k := by
    change (∑ v, (1 - (Λ.circleDivergence v (u t) : ℂ).re)) -
      (∑ v, (1 - (Λ.circleDivergence v x : ℂ).re)) = _
    rw [← sum_sub_distrib]
    calc
      _ = ∑ v, d v := sum_congr rfl fun v _ ↦ by unfold d; ring
      _ = _ := by rw [sum_congr rfl fun v _ ↦ hd v]; simp [sum_add_distrib]
  simp only [d, he, q, hjk, hjk.symm, ↓reduceIte, sub_zero, zero_sub, mul_neg, mul_one,
    Circle.coe_mul, Complex.mul_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, cos_neg, sin_neg] at hh
  linarith only [hh]

private theorem equal_im (p : ∀ v, Λ.Path v r) (hx : Λ.circleAction x < a)
    (hm : ∀ y, Reach Λ.circleAction a x y → Λ.circleAction x ≤ Λ.circleAction y)
    (j k : V) : (Λ.circleDivergence j x : ℂ).im = (Λ.circleDivergence k x : ℂ).im := by
  by_cases h : j = k
  · rw [h]
  obtain ⟨u, hu, h0, he, _⟩ := pair_motion p x h
  have hmin : IsLocalMin (fun t ↦ Λ.circleAction (u t)) 0 := by
    have hh : ∀ᶠ t in 𝓝 (0 : ℝ), Reach Λ.circleAction a x (u t) :=
      hu.continuousAt.eventually ((isOpen_reach Λ.circleAction a x).mem_nhds
        (show Reach Λ.circleAction a x (u 0) by rw [h0]; exact .refl hx))
    filter_upwards [hh] with t ht
    simpa only [h0] using hm (u t) ht
  simp_rw [he] at hmin
  have hd := (((hasDerivAt_cos 0).const_sub 1).const_mul
    ((Λ.circleDivergence j x : ℂ).re + (Λ.circleDivergence k x : ℂ).re)).const_add
      (Λ.circleAction x)
  have hd' := hd.add ((hasDerivAt_sin 0).const_mul
    ((Λ.circleDivergence j x : ℂ).im - (Λ.circleDivergence k x : ℂ).im))
  simpa [sub_eq_zero] using hmin.hasDerivAt_eq_zero hd'


/-- Opposite real parts would give a whole circle of minima, contradicting
stationarity against a third vertex. -/
private theorem re_sum_pos (p : ∀ v, Λ.Path v r) (hn : 3 ≤ Fintype.card V)
    (hx : Λ.circleAction x < a)
    (hm : ∀ y, Reach Λ.circleAction a x y → Λ.circleAction x ≤ Λ.circleAction y)
    {j k : V} (hjk : j ≠ k) :
    0 < (Λ.circleDivergence j x : ℂ).re + (Λ.circleDivergence k x : ℂ).re := by
  by_contra! hn'
  obtain ⟨u, hu, h0, he, hj, ho⟩ := pair_motion p x hjk
  have hle (t : ℝ) : Λ.circleAction (u t) ≤ Λ.circleAction x := by
    rw [he, equal_im p hx hm j k, sub_self, zero_mul, add_zero]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hn'
      (sub_nonneg.mpr (cos_le_one t)))
  have hr (t : ℝ) : Reach Λ.circleAction a x (u t) := by
    rw [← h0]
    exact reach_of_curve isPreconnected_univ hu.continuousOn
      (fun s _ ↦ (hle s).trans_lt hx) (Set.mem_univ 0) (Set.mem_univ t)
  obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card
    (show #{j, k} < #(univ : Finset V) by rw [card_univ]; exact card_le_two.trans_lt hn)
  simp only [mem_insert, mem_singleton, not_or] at hv
  have hi (t : ℝ) :
      sin t = (Λ.circleDivergence v x : ℂ).im := by
    let s := t - (Λ.circleDivergence j x : ℂ).arg
    have h := equal_im p ((hle s).trans_lt hx)
      (fun y hy ↦ (hle s).trans (hm y ((hr s).trans hy))) j v
    rw [hj, ho s v hv.1 hv.2] at h
    have heq : Λ.circleDivergence j x * Circle.exp s = Circle.exp t := by
      rw [show t = (Λ.circleDivergence j x : ℂ).arg + s by unfold s; ring,
        Circle.exp_add, Circle.exp_arg]
    rwa [heq, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h
  have h := (hi 0).trans (hi (π / 2)).symm
  simp at h

private theorem homogeneous (p : ∀ v, Λ.Path v r) (hn : 3 ≤ Fintype.card V)
    (hx : Λ.circleAction x < a)
    (hm : ∀ y, Reach Λ.circleAction a x y → Λ.circleAction x ≤ Λ.circleAction y) :
    ∃ γ : ℝ, |γ| < π / 2 ∧ ∀ v, Λ.circleDivergence v x = Circle.exp γ := by
  have hall (v : V) : Λ.circleDivergence v x = Λ.circleDivergence r x := by
    by_cases h : v = r
    · rw [h]
    have hi := equal_im p hx hm v r
    have hv := Complex.sq_norm_sub_sq_re (Λ.circleDivergence v x)
    have hr := Complex.sq_norm_sub_sq_re (Λ.circleDivergence r x)
    rw [Circle.norm_coe, hi] at hv
    rw [Circle.norm_coe] at hr
    refine Circle.ext (Complex.ext ?_ hi)
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show
        ((Λ.circleDivergence v x : ℂ).re - (Λ.circleDivergence r x : ℂ).re) *
        ((Λ.circleDivergence v x : ℂ).re + (Λ.circleDivergence r x : ℂ).re) = 0 by
          linarith only [hv, hr])).resolve_right (re_sum_pos p hn hx hm h).ne'
  refine ⟨(Λ.circleDivergence r x : ℂ).arg, ?_, fun v ↦ by rw [Circle.exp_arg, hall]⟩
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card
    (show #{r} < #(univ : Finset V) by rw [card_univ, card_singleton]; omega)
  have h := re_sum_pos p hn hx hm (show j ≠ r by simpa using hj)
  rw [hall j] at h
  by_contra! hle
  have hc := cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (Complex.abs_arg_le_pi _) hle
  rw [cos_pi_div_two, cos_abs, Complex.cos_arg (Circle.coe_ne_zero _), Circle.norm_coe,
    div_one] at hc
  linarith


private theorem turn_le_of_homogeneous {γ : ℝ} (hγ : γ ≠ 0)
    (hn : (4 : ℝ) ≤ Fintype.card V) (h : ∀ v, Λ.circleDivergence v x = Circle.exp γ) :
    turn (Fintype.card V) ≤ |γ| := by
  have hp : (0 : ℝ) < Fintype.card V := by linarith
  have he := Λ.prod_circleDivergence x
  simp only [h, prod_const, card_univ, ← Circle.exp_nsmul, nsmul_eq_mul] at he
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp he
  have hk' : k ≠ 0 := by
    intro h0
    simp only [h0, Int.cast_zero, zero_mul] at hk
    exact (mul_ne_zero hp.ne' hγ) hk
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk'
  have ha := congrArg abs hk
  rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos (by positivity : 0 < 2 * π)] at ha
  rw [turn, div_le_iff₀ hp, mul_comm |γ|, ha]
  exact le_mul_of_one_le_left (by positivity) hk1

private theorem slip_motion (p : ∀ v, Λ.Path v r) {γ : ℝ}
    (h : ∀ v, Λ.circleDivergence v x = Circle.exp γ) :
    ∃ u : ℝ → E → Circle, Continuous u ∧ u 0 = x ∧
      ∀ t, Λ.circleAction (u t) = slip (Fintype.card V) |γ| t := by
  let n : ℝ := Fintype.card V
  let s : ℝ := if 0 ≤ γ then 1 else -1
  have hc (t : ℝ) : cos (γ + s * t) = cos (|γ| + t) := by
    by_cases h : 0 ≤ γ
    · simp [s, h, abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h), ← cos_neg (-γ + t)]
      congr 1
      simp [s, h]
      ring
  let q (v : V) := (if v = r then n * s else 0) - s
  obtain ⟨u, hu, h0, he⟩ := circleDivergence_motion p x (q := q)
    (by simp [q, sum_sub_distrib, n, nsmul_eq_mul])
  refine ⟨u, hu, h0, fun t ↦ ?_⟩
  let d (v : V) := 1 - (Λ.circleDivergence v (u t) : ℂ).re
  have hd (v : V) : d v = 1 - cos (γ + t * q v) := by
    unfold d
    rw [he, h, ← Circle.exp_add, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re]
  have hr : d r = 1 - cos (|γ| + (n - 1) * t) := by
    rw [hd, show t * q r = s * ((n - 1) * t) by simp [q]; ring, hc]
  have ho (v : V) (hv : v ≠ r) : d v = 1 - cos (|γ| - t) := by
    rw [hd, show t * q v = s * (-t) by simp [q, hv]; ring, hc, sub_eq_add_neg |γ| t]
  have hp : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  change ∑ v, d v = _
  rw [← add_sum_erase univ d (mem_univ r), hr,
    sum_congr rfl (fun v hv ↦ ho v (mem_erase.mp hv).1), sum_const,
    nsmul_eq_mul, card_erase_of_mem (mem_univ r), card_univ, Nat.cast_sub hp, Nat.cast_one]
  rfl

private theorem homogeneous_action {γ : ℝ}
    (h : ∀ v, Λ.circleDivergence v x = Circle.exp γ) :
    Λ.circleAction x = Fintype.card V * (1 - cos γ) := by
  simp [circleAction, h, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, nsmul_eq_mul, mul_sub]

/-- Every configuration can be joined to the flat field with at most the
first phase-slip excess. -/
theorem passes_circleAction (p : ∀ v, Λ.Path v r) (hn : 4 ≤ Fintype.card V) :
    Passes Λ.circleAction 1 (activation (Fintype.card V)) := by
  have hn' : (4 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  refine passes_of_minima (activation_nonneg hn') ?_
  intro x a hx ha hm
  obtain ⟨γ, hγ, he⟩ := homogeneous p (by omega) hx hm
  by_cases h0 : γ = 0
  · simp only [h0, Circle.exp_zero] at he
    obtain ⟨u, hu, h0, h1, hd⟩ := flat_motion p he
    have hp : 0 < a := (Λ.circleAction_nonneg x).trans_lt hx
    rw [← h0, ← h1]
    exact reach_of_curve isPreconnected_univ hu.continuousOn
      (fun t _ ↦ by simpa [circleAction, hd] using hp) (Set.mem_univ 0) (Set.mem_univ 1)
  let n : ℝ := Fintype.card V
  have ht := turn_le_of_homogeneous h0 hn' he
  obtain ⟨u, hu, h0, hd⟩ := slip_motion p he
  rw [homogeneous_action he, ← cos_abs γ] at ha
  have hr : Reach Λ.circleAction a x (u (turn n)) := by
    rw [← h0]
    refine reach_of_curve isPreconnected_Icc hu.continuousOn ?_
      (Set.left_mem_Icc.mpr (turn_pos hn').le) (Set.right_mem_Icc.mpr (turn_pos hn').le)
    intro t h
    rw [hd]
    exact (slip_le hn' ht hγ.le h).trans_lt ha
  have hle := hm _ hr
  rw [homogeneous_action he, ← cos_abs γ, hd, slip,
    show |γ| + (↑(Fintype.card V) - 1) * turn n = |γ| - turn n + 2 * π by
      change |γ| + (n - 1) * turn n = _
      linarith only [show n * turn n = 2 * π from mul_turn hn'], cos_add_two_pi] at hle
  have hc := cos_lt_cos_of_nonneg_of_le_pi (sub_nonneg.mpr ht)
    (show |γ| ≤ π by linarith only [hγ, pi_pos]) (sub_lt_self _ (turn_pos hn'))
  exact False.elim (by
    unfold n at hle
    linarith only [hle, mul_lt_mul_of_pos_left hc (by linarith : (0 : ℝ) < Fintype.card V)])


omit [Fintype V] in
private theorem abs_arg_continuous (Λ : Lattice V E) (v : V) :
    Continuous fun x ↦ |(Λ.circleDivergence v x : ℂ).arg| := by
  have he (z : Circle) : |(z : ℂ).arg| = arccos (z : ℂ).re := by
    rw [← arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi z), cos_abs,
      Complex.cos_arg (Circle.coe_ne_zero _), Circle.norm_coe, div_one]
  simp_rw [he]
  exact continuous_arccos.comp (Complex.continuous_re.comp
    (continuous_subtypeVal.comp (Λ.continuous_circleDivergence v)))

private theorem angle_sum_continuous (hx : ∀ v, |(Λ.circleDivergence v x : ℂ).arg| < π) :
    ContinuousAt (fun y ↦ ∑ v, (Λ.circleDivergence v y : ℂ).arg) x := by
  apply tendsto_finsetSum
  intro v _
  have h : (Λ.circleDivergence v x : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.mpr ⟨(abs_lt.mp (hx v)).2.ne, Circle.coe_ne_zero _⟩
  exact (Complex.continuousAt_arg h).comp (f := fun y ↦ (Λ.circleDivergence v y : ℂ))
    (continuous_subtypeVal.comp (Λ.continuous_circleDivergence v)).continuousAt

private def sector (Λ : Lattice V E) : Set (E → Circle) :=
  {x | (∀ v, |(Λ.circleDivergence v x : ℂ).arg| < π - saddleAngle (Fintype.card V)) ∧
        π < ∑ v, (Λ.circleDivergence v x : ℂ).arg}

private theorem open_sector (Λ : Lattice V E) (hn : (4 : ℝ) ≤ Fintype.card V) :
    IsOpen (sector Λ) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨h, hs⟩
  have ha := (angles hn).1
  have hc := angle_sum_continuous (fun v ↦ (h v).trans (sub_lt_self _ ha))
  exact Filter.Eventually.and (eventually_all.mpr fun v ↦
    (abs_arg_continuous Λ v).continuousAt.eventually (Iio_mem_nhds (h v)))
    (hc.eventually (Ioi_mem_nhds hs))

private theorem mem_sector_of_low (hn : (4 : ℝ) ≤ Fintype.card V)
    (hx : Λ.circleAction x < saddleHeight (Fintype.card V))
    (h : ∀ v, |(Λ.circleDivergence v x : ℂ).arg| ≤ π - saddleAngle (Fintype.card V))
    (hs : π ≤ ∑ v, (Λ.circleDivergence v x : ℂ).arg) : x ∈ sector Λ := by
  have hs' : 2 * π ≤ ∑ v, (Λ.circleDivergence v x : ℂ).arg := by
    obtain ⟨k, hk⟩ := Λ.sum_arg_circleDivergence x
    rw [hk] at hs ⊢
    have hk' : (0 : ℝ) < (k : ℝ) := pos_of_mul_pos_left (pi_pos.trans_le hs) (by positivity)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt (Int.cast_pos.mp hk')
    exact le_mul_of_one_le_left (by positivity) hk1
  refine ⟨fun j ↦ (h j).lt_of_ne fun hj ↦ hx.not_ge ?_, by linarith only [hs', pi_pos]⟩
  have hh := saddle_le (fun v ↦ (Λ.circleDivergence v x : ℂ).arg) hn h hs' hj
  simp only [Complex.cos_arg (Circle.coe_ne_zero _), Circle.norm_coe, div_one] at hh
  exact hh

private theorem open_rest (Λ : Lattice V E) (hn : (4 : ℝ) ≤ Fintype.card V) :
    IsOpen {x | Λ.circleAction x < saddleHeight (Fintype.card V) ∧ x ∉ sector Λ} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, hs⟩
  refine Filter.Eventually.and
    (Λ.circleAction.continuous.continuousAt.eventually (Iio_mem_nhds hx)) ?_
  by_cases h : ∀ v, |(Λ.circleDivergence v x : ℂ).arg| ≤ π - saddleAngle (Fintype.card V)
  · have he := lt_of_not_ge fun h' ↦ hs (mem_sector_of_low hn hx h h')
    have hc := angle_sum_continuous (fun v ↦ (h v).trans_lt (sub_lt_self _ (angles hn).1))
    filter_upwards [hc.eventually (Iio_mem_nhds he)] with y hy
    exact fun h ↦ h.2.not_ge (le_of_lt hy)
  · push Not at h
    obtain ⟨j, hj⟩ := h
    filter_upwards [(abs_arg_continuous Λ j).continuousAt.eventually (Ioi_mem_nhds hj)]
      with y hy
    exact fun h ↦ (h.1 j).not_ge (le_of_lt hy)


/-- The uniform first winding cannot be unwound below the saddle height,
even by arbitrary jumps of one link. -/
theorem not_reach_first_winding (hn : 4 < Fintype.card V)
    (he : ∀ v, Λ.circleDivergence v x = Circle.exp (turn (Fintype.card V))) :
    ¬Reach Λ.circleAction (saddleHeight (Fintype.card V)) 1 x := by
  classical
  have hn' : (4 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have ht : turn (Fintype.card V) < π / 2 := by
    rw [turn, div_lt_iff₀ (by linarith : (0 : ℝ) < Fintype.card V)]
    linarith only [mul_lt_mul_of_pos_left hn' pi_pos]
  have hp := turn_pos hn'.le
  have hx : x ∈ sector Λ := by
    have hh (v : V) : (Λ.circleDivergence v x : ℂ).arg = turn (Fintype.card V) := by
      rw [he, Circle.arg_exp (by linarith [pi_pos]) (by linarith [pi_pos])]
    refine ⟨fun v ↦ ?_, ?_⟩
    · rw [hh, abs_of_pos hp]
      linarith only [ht, (angles hn'.le).2.1]
    · simp_rw [hh]
      rw [sum_const, card_univ, nsmul_eq_mul, mul_turn hn'.le]
      linarith only [pi_pos]
  intro hr
  obtain ⟨s, hs, hs1, hsx, ha⟩ := FirstHarmonic.preconnected Λ.circleAction_harmonic hr
  have h1 := hs.subset_left_of_subset_union (open_sector Λ hn'.le) (open_rest Λ hn'.le)
    (Set.disjoint_left.mpr fun _ h h' ↦ h'.2 h)
    (fun y hy ↦ or_iff_not_imp_left.mpr fun h ↦ ⟨ha y hy, h⟩) ⟨x, hsx, hx⟩ hs1
  have h := h1.2
  simp only [map_one, Circle.coe_one, Complex.arg_one, sum_const_zero] at h
  exact pi_pos.not_gt h

/-- Exact depth for the cosine of a conserved divergence, on every
connected graph with at least four vertices. For the cycle compare the
barrier in arXiv:2412.15136v2, lines 1742–1759. The graph statement and
the comparison of relaxation rates are independent of that analysis. -/
theorem depth_circleAction (p : ∀ v, Λ.Path v r) (hn : 4 ≤ Fintype.card V) :
    depth Λ.circleAction 1 = activation (Fintype.card V) := by
  refine le_antisymm ((depth_spec _ _).2 (passes_circleAction p hn)) ?_
  rcases hn.eq_or_lt with h | h
  · rw [← h, show ((4 : ℕ) : ℝ) = 4 by norm_num, activation_four]
    exact Passes.nonneg (depth_spec _ _).1
  have ht := mul_turn (show (4 : ℝ) ≤ Fintype.card V by exact_mod_cast hn)
  obtain ⟨x, hx⟩ := exists_circleDivergence p
    (q := fun _ ↦ Circle.exp (turn (Fintype.card V))) (by
      rw [prod_const, card_univ, ← Circle.exp_nsmul, nsmul_eq_mul, ht, Circle.exp_two_pi])
  have hl := le_depth_of_not_reach (not_reach_first_winding h hx)
  rw [homogeneous_action hx] at hl
  exact hl


/-- A nonconstant test at every size, including the zero-depth case. -/
theorem exists_circleAction_pos (p : ∀ v, Λ.Path v r) (hn : 4 ≤ Fintype.card V) :
    ∃ y, Λ.circleAction 1 < Λ.circleAction y := by
  have hn' : (4 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  obtain ⟨x, hx⟩ := exists_circleDivergence p
    (q := fun _ ↦ Circle.exp (turn (Fintype.card V))) (by
      rw [prod_const, card_univ, ← Circle.exp_nsmul, nsmul_eq_mul, mul_turn hn', Circle.exp_two_pi])
  refine ⟨x, ?_⟩
  rw [circleAction_one, homogeneous_action hx]
  have hc := cos_lt_cos_of_nonneg_of_le_pi le_rfl
    (show turn (Fintype.card V) ≤ π by linarith only [(angles hn').2.2, pi_pos]) (turn_pos hn')
  rw [cos_zero] at hc
  exact mul_pos (by linarith) (sub_pos.mpr hc)

/-- All five variational and spectral rates have the same activation
energy. Set `θ = 0` for approximate tensorization and `θ = 1` for modified
log-Sobolev. The test class for the two angular rates can be restricted
to functions invariant under a connected symmetry of the action. -/
theorem tendsto_log_circle_rates [DecidableEq E]
    (p : ∀ v, Λ.Path v r) (hn : 4 ≤ Fintype.card V)
    (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    {ι : Type*} {l : Filter ι} {β : ι → ℝ} {W : ι → HeatBath.Weight E Circle}
    (hb : Tendsto β l atTop) (hw : ∀ᶠ i in l, ∃ c, Law Λ.circleAction (β i) c (W i))
    {θ : ℝ} (hθ : 0 ≤ θ) {S : ι → Set C(E → Circle, ℝ)}
    (hS : ∀ᶠ i in l, levelTests Λ.circleAction ⊆ S i)
    (hs : ∀ᶠ i in l, ∀ f ∈ S i, ∀ c, ContinuousMap.const _ c + f ∈ S i) :
    let t := 𝓝 (-activation (Fintype.card V))
    Tendsto (fun i ↦ Real.log ((W i).gapL2 (fun _ ↦ ν)) / β i) l t ∧
    Tendsto (fun i ↦ Real.log ((W i).entropyRate (fun _ ↦ ν) univ θ) / β i) l t ∧
    Tendsto (fun i ↦ Real.log ((W i).gradientGap ν (S i)) / β i) l t ∧
    Tendsto (fun i ↦ Real.log ((W i).gradientEntropyRate ν (S i)) / β i) l t := by
  have hz (y) : Λ.circleAction 1 ≤ Λ.circleAction y := by
    rw [circleAction_one]
    exact Λ.circleAction_nonneg y
  have h : FirstHarmonic Λ.circleAction := Λ.circleAction_harmonic
  obtain ⟨y, hy⟩ := exists_circleAction_pos p hn
  obtain ⟨e, he⟩ := Function.ne_iff.mp (show (1 : E → Circle) ≠ y from
    fun h ↦ hy.ne (congrArg Λ.circleAction h))
  have : Nonempty E := ⟨e⟩
  have : Nontrivial Circle := ⟨1, y e, he⟩
  rw [← depth_circleAction p hn]
  exact ⟨tendsto_log_gap _ hz hb hw, tendsto_log_entropyRate _ hz hb hw hθ,
    h.tendsto_log_gradient_gap ν hz ⟨y, hy⟩ hb hw hS,
    h.tendsto_log_gradient_entropy ν hz ⟨y, hy⟩ hb hw hS hs⟩

end LGT.Lattice
