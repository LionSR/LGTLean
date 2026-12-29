/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleHeatBathMixing
import LGTLean.Net.VonMises
import LGTLean.Realization.GroupElementGauge

/-!
# Low-temperature relaxation of the two-dimensional U(1) angular-gradient form

The Wilson law conditional on one link is a first harmonic in the exponent.
The one-site comparison from `Net/AngularGradient` therefore preserves the
exponential scale of the heat-bath lower bound. For the other direction,
differentiate the regularized charge. Only links touching a plaquette in
the cutoff region contribute. Combining approximate tensorization with
the uniform von Mises inequality gives the same activation exponent
for the logarithmic Sobolev rate.

The normalization is the Dirichlet form with one squared angular derivative
per link, without a factor of `1/β`. All statements concern this variational
problem on functions with continuous angular partial derivatives.
-/

noncomputable section

open Finset MeasureTheory Real Topology Filter

namespace LGT.CircleHeatBath

open HeatBath AngleModel

variable {β b : ℝ} {M N : ℕ} [NeZero M] [NeZero N]

private theorem central_circle (f : Circle → ℝ) (g h : Circle) :
    f (h * g * h⁻¹) = f g := by rw [mul_comm h, mul_inv_cancel_right]

omit [NeZero M] [NeZero N] in
private theorem agrees (x : (ZMod M × ZMod N) × Bool → Circle) (e) (t : Circle) :
    AgreeOff {e} x (Function.update x e t) := by
  intro r hr
  exact (Function.update_of_ne (show r ≠ e by simpa using hr) _ _).symm

/-- The local field is a linear combination of two staples. Its amplitude
may vanish, which gives a uniform conditional distribution. -/
theorem exists_harmonic (hβ : 0 ≤ β) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (e : (ZMod M × ZMod N) × Bool) (x : (ZMod M × ZMod N) × Bool → Circle) :
    ∃ (c : ℝ) (a : ℂ), ∀ y : Circle, ((wilson hβ).torus M N).val (Function.update x e y) =
      Real.exp (c + (a * y).re) := by
  obtain ⟨v, he⟩ := exists_chart_of_link (w := fun z : Circle ↦ Real.exp (β * (z : ℂ).re))
    (wilson hβ).central e
  let C := (wilson hβ).chart v
  obtain ⟨D, _, _, _, p, q, hp⟩ := C.link_faces hM hN he
  let a : ℂ := (p x : ℂ) + (↑((q x)⁻¹) : ℂ)
  have h (t : Circle) : C.total action (Function.update x e t) - C.total action x =
      (2 - (a * t).re) - C.faceSum action x D := by
    obtain ⟨h₁, h₂⟩ := hp x _ (agrees x e t) action (central_circle _)
    rw [h₁, h₂, Function.update_self]
    simp only [action, a, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im]
    ring
  refine ⟨β * (M * (N : ℝ) - C.total action x + C.faceSum action x D - 2), β * a, ?_⟩
  intro t
  rw [wilson_eq_total hβ v, mul_assoc, Complex.re_ofReal_mul]
  congr 1
  change β * (M * (N : ℝ) - C.total action (Function.update x e t)) = _
  linarith only [congrArg (β * ·) (h t)]

/-- The one-link law has a mode, including at zero amplitude. -/
theorem exists_mode (hβ : 0 ≤ β) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (e : (ZMod M × ZMod N) × Bool) (x : (ZMod M × ZMod N) × Bool → Circle) :
    ∃ z, UnimodalAt (fun t ↦ ((wilson hβ).torus M N).val (Function.update x e t)) z := by
  obtain ⟨c, a, ha⟩ := exists_harmonic hβ hM hN e x
  refine ⟨_, unimodal_of_harmonic a ?_⟩
  intro t s hs
  rw [ha, ha, Real.exp_le_exp]
  exact add_le_add le_rfl hs

variable (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- Volume-independent Poincaré inequality in the gradient normalization. -/
theorem gradient_poincare (hβ : 0 ≤ β) (hM : 2 ≤ M) (hN : 2 ≤ N)
    {f : C((ZMod M × ZMod N) × Bool → Circle, ℝ)}
    {D : (ZMod M × ZMod N) × Bool → C((ZMod M × ZMod N) × Bool → Circle, ℝ)}
    (h : HasAngularGradient f D) :
    ((wilson hβ).torus M N).energy (fun _ ↦ ν) univ f ≤
      (2 * π ^ 2 * 10 ^ 8 * (β + 1) * Real.exp (2 * β)) *
        ∑ e, ((wilson hβ).torus M N).sq (fun _ ↦ ν) (D e) := by
  let W := (wilson hβ).torus M N
  refine (poincare ν hβ hM hN f).trans (le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun e _ ↦ W.energy_le_of_unimodal ν e (exists_mode hβ hM hN e) h))
    (by positivity)) ?_)
  rw [← mul_sum]
  exact le_of_eq (by ring)

/-- A log-Sobolev inequality with no volume loss at any aspect ratio. -/
theorem gradient_logSobolev (hβ : 0 ≤ β) (hM : 2 ≤ M) (hN : 2 ≤ N)
    {f : C((ZMod M × ZMod N) × Bool → Circle, ℝ)}
    {D : (ZMod M × ZMod N) × Bool → C((ZMod M × ZMod N) × Bool → Circle, ℝ)}
    (h : HasAngularGradient f D) :
    ((wilson hβ).torus M N).entropyOf (fun _ ↦ ν) univ (f ^ 2) ≤
      (2515200000000000 * (β + 1) ^ 2 * Real.exp (2 * β)) *
        ∑ e, ((wilson hβ).torus M N).sq (fun _ ↦ ν) (D e) := by
  let W := (wilson hβ).torus M N
  have hf : 0 ≤ f ^ 2 := fun x ↦ sq_nonneg (f x)
  refine ((tensorizes ν hβ hM hN).entropyOf_le hf).trans (le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun e _ ↦ W.entropyOf_le_of_harmonic ν e
      (exists_harmonic hβ hM hN e) h)) (by positivity)) ?_)
  rw [← mul_sum]
  exact le_of_eq (by ring)

/-- The trial observable is invariant under the full vertex gauge group. -/
theorem totalCharge_gauge (hb : b < 2) (k : ZMod M × ZMod N → Circle)
    (x : (ZMod M × ZMod N) × Bool → Circle) :
    totalCharge M N hb (GroupElement.gaugeAct (Λ := rectangularTorus M N) k x) =
      totalCharge M N hb x := by
  change torusPlaquetteSum (charge b) _ = torusPlaquetteSum (charge b) x
  apply sum_congr rfl
  intro v _
  rw [GroupElement.holonomy_gaugeAct, mul_comm (k v), mul_inv_cancel_right]


private def gate (b : ℝ) (z : Circle) := 2 * (2 - action z) / (2 - b) - 1

private theorem continuous_gate (b : ℝ) : Continuous (gate b) := by
  unfold gate action
  fun_prop

private theorem smooth_deriv : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl

private theorem deriv_zero {t : ℝ} (ht : t < 0) : deriv Real.smoothTransition t = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  rw [h.deriv_eq, deriv_const']

private theorem deriv_one {t : ℝ} (ht : 1 < t) : deriv Real.smoothTransition t = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
  rw [h.deriv_eq, deriv_const']

private def slope (b : ℝ) (z : Circle) : ℝ :=
  deriv Real.smoothTransition (gate b z) * (2 * -(z : ℂ).im / (2 - b)) * (z : ℂ).arg +
    Real.smoothTransition (gate b z)

private theorem gate_neg (hb : b < 2) {z : Circle} (hz : 2 ≤ action z) : gate b z < 0 := by
  rw [gate, sub_neg, div_lt_iff₀ (sub_pos.mpr hb)]
  linarith

private theorem slope_zero {z : Circle} (hz : gate b z < 0) : slope b z = 0 := by
  rw [slope, deriv_zero hz, Real.smoothTransition.zero_of_nonpos hz.le, zero_mul, zero_mul,
    add_zero]

private theorem continuous_slope (hb : b < 2) : Continuous (slope b) := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases lt_or_ge (action z) 2 with hz | hz
  · have hs : ContinuousAt (fun w : Circle ↦ (w : ℂ).arg) z :=
      (Complex.continuousAt_arg (slitPlane_of_action_lt hz)).comp
        (f := fun w : Circle ↦ (w : ℂ)) (by fun_prop)
    exact (((smooth_deriv.comp (continuous_gate b)).continuousAt.mul
      (show ContinuousAt (fun w : Circle ↦ 2 * -(w : ℂ).im / (2 - b)) z by fun_prop)).mul hs).add
      (Real.smoothTransition.continuous.comp (continuous_gate b)).continuousAt
  · refine continuousAt_const.congr (f := fun _ ↦ (0 : ℝ)) ?_
    filter_upwards [(continuous_gate b).continuousAt.eventually
      (Iio_mem_nhds (gate_neg hb hz))] with y hy
    exact (slope_zero hy).symm

private theorem deriv_action (z : Circle) :
    HasDerivAt (fun t ↦ action (Circle.exp t * z)) (z : ℂ).im 0 := by
  have h := (((Real.hasDerivAt_cos 0).mul_const (z : ℂ).re).sub
    ((Real.hasDerivAt_sin 0).mul_const (z : ℂ).im)).const_sub 1
  simp only [action, re_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  simpa using h

private theorem deriv_arg {z : Circle} (hz : action z < 2) :
    HasDerivAt (fun t ↦ ((Circle.exp t * z : Circle) : ℂ).arg) 1 0 := by
  refine ((hasDerivAt_id' (0 : ℝ)).add_const (z : ℂ).arg).congr_of_eventuallyEq ?_
  have hc : Continuous (fun t ↦ action (Circle.exp t) + action z) :=
    (continuous_action.comp (by fun_prop : Continuous Circle.exp)).add continuous_const
  have ha : action (Circle.exp 0) + action z < 2 := by simpa [action] using hz
  filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds ha),
    Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos] with t ht ht'
  rw [arg_mul_of_action_lt ht, Circle.arg_exp ht'.1 ht'.2.le]

private theorem deriv_charge (hb : b < 2) (z : Circle) :
    HasDerivAt (fun t ↦ charge b (Circle.exp t * z)) (slope b z) 0 := by
  rcases lt_or_ge (action z) 2 with hz | hz
  · have hd := ((((deriv_action z).const_sub 2).const_mul 2).div_const (2 - b)).sub_const 1
    have ht : Differentiable ℝ Real.smoothTransition :=
      (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    have hu := ((ht _).hasDerivAt.comp 0 hd).mul (deriv_arg hz)
    simpa only [slope, gate, charge, Function.comp_apply, Pi.mul_def, Circle.exp_zero, one_mul,
      mul_one, Function.comp_def] using hu
  · have hc : Continuous (fun t ↦ gate b (Circle.exp t * z)) :=
      (continuous_gate b).comp (by fun_prop : Continuous (fun t ↦ Circle.exp t * z))
    have ha : gate b (Circle.exp 0 * z) < 0 := by simpa using gate_neg hb hz
    rw [slope_zero (gate_neg hb hz)]
    refine (hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds ha)] with t ht
    change Real.smoothTransition (gate b (Circle.exp t * z)) * _ = _
    rw [Real.smoothTransition.zero_of_nonpos (le_of_lt ht), zero_mul]


/-- Take a cutoff layer of order `1/(1+β)` in action, hence order
`1/√(1+β)` in angle. -/
def cutoff (β : ℝ) : ℝ := 2 - (β + 1)⁻¹

theorem cutoff_lt (hβ : 0 ≤ β) : cutoff β < 2 := sub_lt_self _ (by positivity)

theorem one_le_cutoff (hβ : 0 ≤ β) : 1 ≤ cutoff β := by
  unfold cutoff
  linarith only [inv_le_one_of_one_le₀ (show 1 ≤ β + 1 by linarith)]

private theorem slope_one (hb : b < 2) {z : Circle} (hz : action z < b) :
    slope b z = 1 := by
  have h : 1 < gate b z := by
    rw [gate, lt_sub_iff_add_lt, lt_div_iff₀ (sub_pos.mpr hb)]
    linarith
  rw [slope, deriv_one h, Real.smoothTransition.one_of_one_le h.le, zero_mul, zero_mul, zero_add]

private theorem slope_factor (hβ : 0 ≤ β) {z : Circle} (hz : cutoff β ≤ action z) :
    (2 * -(z : ℂ).im / (2 - cutoff β)) ^ 2 ≤ 8 * (β + 1) := by
  have hb : 0 < β + 1 := by positivity
  have hr := Complex.sq_norm_sub_sq_re (z : ℂ)
  rw [Circle.norm_coe] at hr
  have hu : (z : ℂ).im ^ 2 ≤ 2 * (β + 1)⁻¹ := by
    unfold cutoff action at hz
    nlinarith only [hr, hz, sq_nonneg ((z : ℂ).re + 1)]
  rw [cutoff, sub_sub_cancel, div_inv_eq_mul, mul_pow, mul_pow, neg_sq]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu
    (by norm_num : 0 ≤ (2 : ℝ) ^ 2)) (sq_nonneg _)).trans ?_
  field_simp
  norm_num

private theorem exists_slope_cost :
    ∃ A : ℝ, 0 < A ∧ ∀ {β : ℝ}, 0 ≤ β → ∀ z : Circle,
      (slope (cutoff β) z - 1) ^ 2 ≤
        A * (β + 1) * Real.exp (-(2 * β)) * Real.exp (-(2 * β * (z : ℂ).re)) := by
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) smooth_deriv.continuousOn
  have hd (u : ℝ) : deriv Real.smoothTransition u ^ 2 ≤ L ^ 2 := by
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
    · have h := hL u hu
      rw [Real.norm_eq_abs] at h
      exact sq_le_sq.mpr (h.trans (le_abs_self _))
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with hu | hu
    · rw [deriv_zero hu, zero_pow (by decide)]
      exact sq_nonneg _
    · rw [deriv_one hu, zero_pow (by decide)]
      exact sq_nonneg _
  let K := 16 * L ^ 2 * π ^ 2 + 2
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K * Real.exp 2, by positivity, ?_⟩
  intro β hβ z
  rcases lt_or_ge (action z) (cutoff β) with hz | hz
  · rw [slope_one (cutoff_lt hβ) hz, sub_self, zero_pow (by decide)]
    positivity
  let u := gate (cutoff β) z
  let d := 2 * -(z : ℂ).im / (2 - cutoff β)
  have hx : (deriv Real.smoothTransition u * d * (z : ℂ).arg) ^ 2 ≤
      L ^ 2 * (8 * (β + 1)) * π ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul (mul_le_mul (hd u) (slope_factor hβ hz) (sq_nonneg _) (sq_nonneg _))
      (sq_le_sq.mpr ((Complex.abs_arg_le_pi _).trans (le_abs_self _)))
      (sq_nonneg _) (by positivity)
  have hy : (Real.smoothTransition u - 1) ^ 2 ≤ 1 := by
    nlinarith only [Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u]
  have hsq : (slope (cutoff β) z - 1) ^ 2 ≤ K * (β + 1) := by
    change (_ * d * _ + Real.smoothTransition u - 1) ^ 2 ≤ _
    unfold K
    nlinarith only [hx, hy, hβ, sq_nonneg (deriv Real.smoothTransition u * d * (z : ℂ).arg -
      (Real.smoothTransition u - 1))]
  refine hsq.trans ?_
  have h : β * (1 + (z : ℂ).re) ≤ 1 := by
    have he : β * (β + 1)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    apply le_trans _ he
    apply mul_le_mul_of_nonneg_left _ hβ
    unfold cutoff action at hz
    linarith
  rw [mul_right_comm K, mul_assoc, mul_assoc (K * _), ← Real.exp_add, ← Real.exp_add]
  apply le_mul_of_one_le_right (by positivity)
  exact Real.one_le_exp_iff.mpr (by linarith)


private def flip (hβ : 0 ≤ β) (v : ZMod M × ZMod N) (p : ℕ × ℕ) :
    C((ZMod M × ZMod N) × Bool → Circle, ℝ) :=
  ⟨fun x ↦ Real.exp (-(2 * β * (((wilson hβ).chart v).faceHom p x : ℂ).re)),
    (continuous_const.mul (Complex.continuous_re.comp (continuous_subtypeVal.comp
      (((wilson hβ).chart v).continuous_faceHom p)))).neg.rexp⟩

private theorem mass_flip (hβ : 0 ≤ β) (v : ZMod M × ZMod N)
    {p : ℕ × ℕ} (hp : p ∈ range M ×ˢ range N) :
    ((wilson hβ).torus M N).mass (fun _ ↦ ν) (flip hβ v p) ≤
      ((wilson hβ).torus M N).mass (fun _ ↦ ν) 1 := by
  let C := (wilson hβ).chart v
  let μ := Measure.pi (fun _ : (ZMod M × ZMod N) × Bool ↦ ν)
  change (∫ x, ((wilson hβ).torus M N).val x * flip hβ v p x ∂μ) ≤
    ∫ x, ((wilson hβ).torus M N).val x * 1 ∂μ
  rw [wilson_eq_weight hβ v]
  simp only [mul_one]
  simpa only [sum_singleton, flip, ContinuousMap.coe_mk] using
    flip_moment μ C.faceHom C.continuous_faceHom hβ (singleton_subset_iff.mpr hp)

private theorem along_pair (hb : b < 2) (p q : Circle) :
    HasDerivAt (fun t ↦ charge b (Circle.exp t * p) + charge b (Circle.exp (-t) * q))
      (slope b p - slope b q) 0 := by
  have h := (deriv_charge hb q).comp_of_eq 0 (hasDerivAt_id' (0 : ℝ)).neg (by simp)
  simpa only [Pi.add_def, Function.comp_def, Pi.neg_apply, mul_neg, mul_one, sub_eq_add_neg] using
    (deriv_charge hb p).add h

/-- The derivative on a link is the difference of two slopes. The slopes
both equal one away from the cutoff, so the derivative there vanishes. -/
private theorem exists_link_gradient (hβ : 0 ≤ β) (hb : b < 2) (hM : 2 ≤ M) (hN : 2 ≤ N)
    {A : ℝ} (hA : 0 < A)
    (hc : ∀ z : Circle, (slope b z - 1) ^ 2 ≤ A * Real.exp (-(2 * β * (z : ℂ).re)))
    (e : (ZMod M × ZMod N) × Bool) :
    ∃ d : C((ZMod M × ZMod N) × Bool → Circle, ℝ),
      (∀ x, HasDerivAt (fun t : ℝ ↦ totalCharge M N hb
        (Function.update x e (Circle.exp t * x e))) (d x) 0) ∧
      ((wilson hβ).torus M N).sq (fun _ ↦ ν) d ≤
        (4 * A) * ((wilson hβ).torus M N).mass (fun _ ↦ ν) 1 := by
  let W := (wilson hβ).torus M N
  let μ := fun _ : (ZMod M × ZMod N) × Bool ↦ ν
  obtain ⟨v, he⟩ := exists_chart_of_link (w := fun z : Circle ↦ Real.exp (β * (z : ℂ).re))
    (wilson hβ).central e
  let C := (wilson hβ).chart v
  obtain ⟨D, hD, hd, _, p, q, hp⟩ := C.link_faces hM hN he
  let d : C((ZMod M × ZMod N) × Bool → Circle, ℝ) :=
    ⟨fun x ↦ slope b (p x * x e) - slope b ((x e)⁻¹ * q x),
      ((continuous_slope hb).comp (p.continuous.mul (continuous_apply e))).sub
        ((continuous_slope hb).comp ((continuous_apply e).inv.mul q.continuous))⟩
  refine ⟨d, ?_, ?_⟩
  · intro x
    have h := (along_pair hb (p x * x e) ((x e)⁻¹ * q x)).add_const
      (C.total (charge b) x - C.faceSum (charge b) x D)
    apply h.congr_of_eventuallyEq
    refine .of_forall fun t ↦ ?_
    obtain ⟨h₁, h₂⟩ := hp x _ (agrees x e (Circle.exp t * x e)) (charge b) (central_circle _)
    rw [h₂, Function.update_self, mul_left_comm (p x), mul_inv, mul_assoc (Circle.exp t)⁻¹] at h₁
    simp only [charge_eq_total hβ hb v, Circle.exp_neg]
    linarith only [h₁]
  · let F := ∑ i ∈ D, flip hβ v i
    have hF : W.mass μ F ≤ 2 * W.mass μ 1 := by
      have hh := sum_le_sum (s := D) (fun i hi ↦ mass_flip ν hβ v (hD hi))
      unfold F
      rw [map_sum]
      simpa only [sum_const, hd, nsmul_eq_mul, Nat.cast_ofNat] using hh
    have hle : d ^ 2 ≤ (2 * A) • F := by
      intro x
      let g (z : Circle) := Real.exp (-(2 * β * (z : ℂ).re))
      have hfx : F x = C.faceSum g x D := by unfold F; rw [sum_apply]; rfl
      rw [(hp x x (fun _ _ ↦ rfl) g (central_circle _)).2] at hfx
      change (slope b (p x * x e) - slope b ((x e)⁻¹ * q x)) ^ 2 ≤ 2 * A * F x
      rw [hfx]
      unfold g
      nlinarith only [hc (p x * x e), hc ((x e)⁻¹ * q x),
        sq_nonneg (slope b (p x * x e) + slope b ((x e)⁻¹ * q x) - 2)]
    refine (W.mass_mono μ hle).trans ?_
    rw [map_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 2 * A)).trans
      (le_of_eq (by change _ = 4 * A * W.mass μ 1; ring))

/-- A single numerical constant works for every coupling and lattice.
Each edge pays a factor of order `(1 + β) exp(-2β)` in the normalized law. -/
theorem exists_charge_gradient :
    ∃ A : ℝ, 0 < A ∧ ∀ {β : ℝ} (hβ : 0 ≤ β) {M N : ℕ} [NeZero M] [NeZero N],
      2 ≤ M → 2 ≤ N →
      ∃ D, HasAngularGradient (totalCharge M N (cutoff_lt hβ)) D ∧
        ∀ e, ((wilson hβ).torus M N).sq (fun _ ↦ ν) (D e) ≤
          (A * (β + 1) * Real.exp (-(2 * β))) *
            ((wilson hβ).torus M N).mass (fun _ ↦ ν) 1 := by
  obtain ⟨K, hK, hk⟩ := exists_slope_cost
  refine ⟨4 * K, by positivity, ?_⟩
  intro β hβ M N _ _ hM hN
  choose D hd he using exists_link_gradient ν hβ (cutoff_lt hβ) hM hN
    (A := K * (β + 1) * Real.exp (-(2 * β))) (by positivity) (hk hβ)
  exact ⟨D, hd, fun e ↦ by simpa only [mul_assoc] using he e⟩


/-- The trial observable has strictly positive variance even on a two by two
torus. Compare the flat configuration with a single uniformly spread turn. -/
theorem charge_energy_pos (hβ : 0 ≤ β) (hb : 1 ≤ b) (hb' : b < 2)
    (hM : 2 ≤ M) (hN : 2 ≤ N) :
    0 < ((wilson hβ).torus M N).energy (fun _ ↦ ν) univ (totalCharge M N hb') := by
  let v : ZMod M × ZMod N := 0
  let C := (wilson hβ).chart v
  let θ : ℝ := 2 * π / ↑(M * N)
  have hk : 4 ≤ M * N := Nat.mul_le_mul hM hN
  have hk' : (4 : ℝ) ≤ ↑(M * N) := by exact_mod_cast hk
  have hθ : 0 < θ := by unfold θ; positivity
  have hu : θ ≤ π / 2 := by
    unfold θ
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hz : Circle.exp θ ^ (M * N) = 1 :=
    (root_pow (by omega) (2 * π)).trans Circle.exp_two_pi
  obtain ⟨y, _, hy⟩ := C.exists_uniform_twist (Nat.zero_add M).le (Nat.zero_add N).le hz
  simp only [Nat.zero_add, Nat.Ico_zero_eq_range] at hy
  have ha : action (Circle.exp θ) ≤ b := by
    rw [action_exp]
    exact (sub_le_self _ (cos_nonneg_of_mem_Icc ⟨by linarith, hu⟩)).trans hb
  have hf (p) (hp : p ∈ range M ×ˢ range N) :
      charge b (planarHolonomy C.h C.v y p.1 p.2) = θ := by
    rw [hy p hp, charge_eq hb' _ ha, Circle.arg_exp (by linarith) (by linarith)]
  apply Weight.energy_pos_of_ne (x := y) (y := 1) _ _ (by simp)
  rw [charge_eq_total hβ hb' v]
  change C.total (charge b) y ≠ C.total (charge b) 1
  have h₀ : charge b 1 = 0 := by simp [charge]
  unfold PlanarChart.total
  rw [sum_congr rfl hf]
  simp only [sum_const, card_product, card_range, nsmul_eq_mul, planarHolonomy, Pi.one_apply,
    inv_one, one_mul, h₀, mul_zero]
  positivity

/-- Gauge-invariant continuous real test functions. -/
def gaugeInvariant (M N : ℕ) [NeZero M] [NeZero N] :
    Set C((ZMod M × ZMod N) × Bool → Circle, ℝ) :=
  {f | ∀ k x, f (GroupElement.gaugeAct (Λ := rectangularTorus M N) k x) = f x}

theorem totalCharge_mem (hb : b < 2) : totalCharge M N hb ∈ gaugeInvariant M N :=
  totalCharge_gauge hb

variable {S : Set C((ZMod M × ZMod N) × Bool → Circle, ℝ)}

/-- The gradient gap is the largest admissible Poincaré rate, both on all
tests and on the gauge-invariant sector. The bound holds for every test
class containing the regularized charge. -/
theorem gradient_gap_lower (hβ : 0 ≤ β) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hS : totalCharge M N (cutoff_lt hβ) ∈ S) :
    IsGreatest (((wilson hβ).torus M N).gradientRates ν S)
      (((wilson hβ).torus M N).gradientGap ν S) ∧
    Real.exp (-(2 * β)) / (2 * π ^ 2 * 10 ^ 8 * (β + 1)) ≤
      ((wilson hβ).torus M N).gradientGap ν S := by
  let W := (wilson hβ).torus M N
  obtain ⟨_, _, hc⟩ := exists_charge_gradient ν
  obtain ⟨D, hd, _⟩ := hc hβ hM hN
  have hg := W.gradientGap_spec ν hS hd
    (charge_energy_pos ν hβ (one_le_cutoff hβ) (cutoff_lt hβ) hM hN)
  refine ⟨hg, hg.2 ?_⟩
  intro f _ J hj
  rw [Real.exp_neg, inv_div_left, inv_mul_le_iff₀ (by positivity)]
  exact gradient_poincare ν hβ hM hN hj


/-- **Upper bound with the same Arrhenius exponent.** The numerical prefactor
is independent of both the volume and the test class. -/
theorem gradient_gap_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ {β : ℝ} (hβ : 0 ≤ β) {M N : ℕ} [NeZero M] [NeZero N]
      {S : Set C((ZMod M × ZMod N) × Bool → Circle, ℝ)},
      52 ≤ β → 2 ≤ M → 2 ≤ N → 12 ≤ M * N →
      totalCharge M N (cutoff_lt hβ) ∈ S →
        ((wilson hβ).torus M N).gradientGap ν S ≤
          C * (β + 1) ^ 2 * Real.exp (max 1 (2 * π ^ 2 * β / ↑(M * N)) - 2 * β) := by
  obtain ⟨A, hA, hc⟩ := exists_charge_gradient ν
  refine ⟨1920 * A / π ^ 2, by positivity, ?_⟩
  intro β hβ M N _ _ S h hM hN hV hS
  obtain ⟨m, n, hm, hn, hk, hu, he, ht⟩ := exists_rectangle h hV
  obtain ⟨D, hd, hd'⟩ := hc hβ hM hN
  let W := (wilson hβ).torus M N
  let μ := fun _ : (ZMod M × ZMod N) × Bool ↦ ν
  let δ := W.gradientGap ν S
  let t := A * (β + 1) * Real.exp (-(2 * β))
  have hp : 0 < t := by unfold t; positivity
  obtain ⟨hmax, hl⟩ := gradient_gap_lower ν hβ hM hN hS
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hl
  have hh := ge_of_charge ν hβ (one_le_cutoff hβ) (cutoff_lt hβ) hN hm hn hk he
    (fun e ↦ W.sq μ (D e)) (fun e ↦ W.sq_nonneg _ _) hp hd' (K := δ⁻¹)
    ((le_inv_mul_iff₀ hδ).mpr (hmax.1 _ hS _ hd))
  have hk' : 0 < (↑(m * n) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ((inv_le_inv₀ (by positivity) hδ).mp hh).trans ?_
  calc
    _ = 48 * ↑(m * n) * (A * (β + 1)) / π ^ 2 *
        Real.exp (β * twistCost (m * n) - 2 * β) := by
      unfold t
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ 48 * (40 * (β + 1)) * (A * (β + 1)) / π ^ 2 *
        Real.exp (max 1 (2 * π ^ 2 * β / ↑(M * N)) - 2 * β) := by
      exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu (by norm_num)) (by positivity)) (sq_nonneg _))
        (Real.exp_le_exp.mpr (sub_le_sub ht le_rfl)) (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- **Arrhenius law for the U(1) angular-gradient form.** The test class
can vary with the lattice and coupling. In particular it may consist of all
gauge-invariant observables, or of all continuous functions with continuous
angular derivatives. No relation between the two diverging scales is imposed. -/
theorem tendsto_log_gradient_gap {ι : Type*} {l : Filter ι} {M N : ι → ℕ}
    [∀ i, NeZero (M i)] [∀ i, NeZero (N i)] {β : ι → ℝ} (hβ : ∀ i, 0 ≤ β i)
    (hb : Tendsto β l atTop) (hM : ∀ᶠ i in l, 2 ≤ M i) (hN : ∀ᶠ i in l, 2 ≤ N i)
    (hV : Tendsto (fun i ↦ M i * N i) l atTop)
    {S : ∀ i, Set C((ZMod (M i) × ZMod (N i)) × Bool → Circle, ℝ)}
    (hS : ∀ᶠ i in l, totalCharge (M i) (N i) (cutoff_lt (hβ i)) ∈ S i) :
    Tendsto (fun i ↦ Real.log (((wilson (hβ i)).torus (M i) (N i)).gradientGap ν (S i)) /
      β i) l (𝓝 (-2)) := by
  obtain ⟨C, hC, hu⟩ := gradient_gap_upper ν
  refine tendsto_log_of_bounds hV hb (c := 2 * π ^ 2 * 10 ^ 8) (by positivity) hC 1 2 ?_
  filter_upwards [hM, hN, hV.eventually (eventually_ge_atTop 12),
    hb.eventually (eventually_ge_atTop 52), hS] with i hi hj hv ht hs
  rw [pow_one]
  exact ⟨(gradient_gap_lower ν (hβ i) hi hj hs).2, hu (hβ i) ht hi hj hv hs⟩

/-- The sector of gauge-invariant functions is closed under addition of constants. -/
theorem gaugeInvariant_add_const (f : C((ZMod M × ZMod N) × Bool → Circle, ℝ))
    (hf : f ∈ gaugeInvariant M N) (c : ℝ) :
    ContinuousMap.const _ c + f ∈ gaugeInvariant M N :=
  fun k x ↦ congrArg (c + ·) (hf k x)

/-- The optimal log-Sobolev rate is positive at every coupling and at most
half the angular Poincaré gap, including for the gauge-invariant sector. -/
theorem gradient_entropy_bounds (hβ : 0 ≤ β) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hS : totalCharge M N (cutoff_lt hβ) ∈ S)
    (hs : ∀ f ∈ S, ∀ c, ContinuousMap.const _ c + f ∈ S) :
    let W := (wilson hβ).torus M N
    IsGreatest (W.gradientEntropyRates ν S) (W.gradientEntropyRate ν S) ∧
      Real.exp (-(2 * β)) / (2515200000000000 * (β + 1) ^ 2) ≤ W.gradientEntropyRate ν S ∧
      2 * W.gradientEntropyRate ν S ≤ W.gradientGap ν S := by
  obtain ⟨hg, hu⟩ := Weight.gradientEntropyRate_spec hs (gradient_gap_lower ν hβ hM hN hS).1
  refine ⟨hg, hg.2 ?_, hu⟩
  intro f _ D hd
  rw [Real.exp_neg, inv_div_left, inv_mul_le_iff₀ (by positivity)]
  exact gradient_logSobolev ν hβ hM hN hd

/-- **Arrhenius law for the U(1) log-Sobolev rate.** The normalization is
`ρ Ent(f²) ≤ ∑ E[(∂ᵢ f)²]`. The two scales can grow independently and
the test class may consist of all gauge-invariant observables. -/
theorem tendsto_log_gradient_entropy {ι : Type*} {l : Filter ι} {M N : ι → ℕ}
    [∀ i, NeZero (M i)] [∀ i, NeZero (N i)] {β : ι → ℝ} (hβ : ∀ i, 0 ≤ β i)
    (hb : Tendsto β l atTop) (hM : ∀ᶠ i in l, 2 ≤ M i) (hN : ∀ᶠ i in l, 2 ≤ N i)
    (hV : Tendsto (fun i ↦ M i * N i) l atTop)
    {S : ∀ i, Set C((ZMod (M i) × ZMod (N i)) × Bool → Circle, ℝ)}
    (hS : ∀ᶠ i in l, totalCharge (M i) (N i) (cutoff_lt (hβ i)) ∈ S i)
    (hs : ∀ᶠ i in l, ∀ f ∈ S i, ∀ c, ContinuousMap.const _ c + f ∈ S i) :
    Tendsto (fun i ↦ Real.log (((wilson (hβ i)).torus (M i) (N i)).gradientEntropyRate
      ν (S i)) / β i) l (𝓝 (-2)) := by
  obtain ⟨C, hC, hu⟩ := gradient_gap_upper ν
  refine tendsto_log_of_bounds hV hb (c := 2515200000000000) (C := C / 2)
    (by norm_num) (by positivity) 2 2 ?_
  filter_upwards [hM, hN, hV.eventually (eventually_ge_atTop 12),
    hb.eventually (eventually_ge_atTop 52), hS, hs] with i hi hj hv ht hq hc
  obtain ⟨_, hl, h'⟩ := gradient_entropy_bounds ν (hβ i) hi hj hq hc
  exact ⟨hl, by linarith only [h', hu (hβ i) ht hi hj hv hq]⟩

end LGT.CircleHeatBath
