/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.SemicircleMoment
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The critical eigenvalue density of the simplicial chiral models

The simplicial chiral model with parameter `d` consists of `d` unitary matrices, every pair of
which is coupled with the strength `β`. In the limit of large matrices it is described by a
density `ρ` on an interval `[a, b]`, `0 < a < b`. At `β = 1/d` the saddle-point equation is, in
the form of hep-th/9508015, Eq. (s4e12a),

    ρ(z) = √((b - z)(z - a)) / π · (d / 4 - (d - 2) / 2 ∫ ρ(y) dy / ((y + z) √((b + y)(y + a)))),

with the normalization (s4e4) and the strong-coupling constraint (s4e5), `∫ ρ(z) / z = 1`. This is
`LGT.OneLink.IsCriticalDensity d a b ρ`. Existence for large `d` is proved in
`LGTLean/Examples/OneLink/SimplicialExistence.lean`.

In the variables `u = (z - c) / 2`, `u' = (y - c) / 2`, `c = (a + b) / 2`, the equation says that
the integral against `ρ` is the integral against the semicircle law of `[a, b]` with a weight
(`LGT.OneLink.IsCriticalDensity.moment_eq`), expressed by the functional `LGT.OneLink.pairing`.
The constraints imply `a ≤ 1 ≤ b`.

## Main definitions

* `LGT.OneLink.IsCriticalDensity`, `LGT.OneLink.pairing`, `LGT.OneLink.critKernel`.

## Main results

* `LGT.OneLink.IsCriticalDensity.moment_eq`: the equation for the moments of `ρ`.
* `LGT.OneLink.IsCriticalDensity.abs_pairing_le`: a bound of the functional.
-/

open MeasureTheory Set

namespace LGT.OneLink

/-- **The critical density** on `[a, b]` of the simplicial chiral model with parameter `d`:
hep-th/9508015, Eq. (s4e12a) at `β = 1/d`, the normalization (s4e4) and the constraint (s4e5),
which holds with equality on the critical line. -/
structure IsCriticalDensity (d a b : ℝ) (ρ : ℝ → ℝ) : Prop where
  /-- The interval is contained in the positive numbers. -/
  pos : 0 < a
  /-- The interval has positive length. -/
  lt : a < b
  /-- The density is continuous on `[a, b]`. -/
  continuousOn : ContinuousOn ρ (Icc a b)
  /-- The density is nonnegative on `[a, b]`. -/
  nonneg : ∀ z ∈ Icc a b, 0 ≤ ρ z
  /-- The saddle-point equation at `β = 1/d`. -/
  eq : ∀ z ∈ Icc a b, ρ z = √((b - z) * (z - a)) / Real.pi *
    (d / 4 - (d - 2) / 2 * ∫ y in a..b, ρ y / ((y + z) * √((b + y) * (y + a))))
  /-- The density is normalized. -/
  norm : ∫ z in a..b, ρ z = 1
  /-- The strong-coupling constraint holds with equality. -/
  inv : ∫ z in a..b, ρ z / z = 1

/-- The integral of `F u u'` against the semicircle law of `[a, b]` in `u` and `ρ` in `u'`, both
variables measured from the centre in units of `2`. -/
noncomputable def pairing (a b : ℝ) (ρ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  ∫ z in a..b, semicircle a b z *
    ∫ y in a..b, ρ y * F ((z - (a + b) / 2) / 2) ((y - (a + b) / 2) / 2)

/-- The kernel `1 / ((y + z) √((b + y)(y + a)))` of the critical equation, as a function of
`u = (z - c) / 2` and `u' = (y - c) / 2`, `c = (a + b) / 2`, up to a factor `4`. -/
noncomputable def critKernel (a b u u' : ℝ) : ℝ :=
  ((a + b) / 2 + u + u')⁻¹ * (√(((a + b) / 2 + u') ^ 2 - 4 * ((b - a) ^ 2 / 64)))⁻¹

variable {d a b : ℝ} {ρ : ℝ → ℝ}

theorem mem_Icc_centre {z : ℝ} (hz : z ∈ Icc a b) :
    (z - (a + b) / 2) / 2 ∈ Icc (-((b - a) / 4)) ((b - a) / 4) :=
  ⟨by linarith [hz.1], by linarith [hz.2]⟩

namespace IsCriticalDensity

variable (h : IsCriticalDensity d a b ρ)

include h

theorem intervalIntegrable_mul {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable (fun y ↦ ρ y * f y) volume a b :=
  (h.continuousOn.mul hf).intervalIntegrable_of_Icc h.lt.le

theorem continuousOn_inner {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun x : ℝ × ℝ ↦ F x.1 x.2)
      (Icc (-((b - a) / 4)) ((b - a) / 4) ×ˢ Icc (-((b - a) / 4)) ((b - a) / 4))) :
    ContinuousOn (fun z ↦ ∫ y in a..b, ρ y * F ((z - (a + b) / 2) / 2) ((y - (a + b) / 2) / 2))
      (Icc a b) := by
  have hab := h.lt.le
  let π : ℝ → ℝ := fun z ↦ (projIcc a b hab z : ℝ)
  have hπ : Continuous π := continuous_subtypeVal.comp continuous_projIcc
  have hπm : ∀ z, π z ∈ Icc a b := fun z ↦ (projIcc a b hab z).2
  have hπe : ∀ z ∈ Icc a b, π z = z := fun z hz ↦ by simp [π, projIcc_of_mem hab hz]
  have h1 : Continuous fun x : ℝ × ℝ ↦
      ρ (π x.2) * F ((π x.1 - (a + b) / 2) / 2) ((π x.2 - (a + b) / 2) / 2) := by
    refine (h.continuousOn.comp_continuous (hπ.comp continuous_snd) fun x ↦ hπm _).mul ?_
    exact hF.comp_continuous (f := fun x : ℝ × ℝ ↦
      ((π x.1 - (a + b) / 2) / 2, (π x.2 - (a + b) / 2) / 2)) (by fun_prop)
      fun x ↦ ⟨mem_Icc_centre (hπm _), mem_Icc_centre (hπm _)⟩
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun z y ↦
      ρ (π y) * F ((π z - (a + b) / 2) / 2) ((π y - (a + b) / 2) / 2)) h1 a b).continuousOn.congr ?_
  intro z hz
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hab] at hy
  simp only [hπe z hz, hπe y hy]

/-- The functional `pairing a b ρ` is additive on continuous functions of `(u, u')`. -/
theorem pairing_add {F G : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun x : ℝ × ℝ ↦ F x.1 x.2)
      (Icc (-((b - a) / 4)) ((b - a) / 4) ×ˢ Icc (-((b - a) / 4)) ((b - a) / 4)))
    (hG : ContinuousOn (fun x : ℝ × ℝ ↦ G x.1 x.2)
      (Icc (-((b - a) / 4)) ((b - a) / 4) ×ˢ Icc (-((b - a) / 4)) ((b - a) / 4))) :
    pairing a b ρ (fun u v ↦ F u v + G u v) = pairing a b ρ F + pairing a b ρ G := by
  have hab := h.lt.le
  have hs := (continuous_semicircle a b).continuousOn (s := Icc a b)
  refine Eq.trans ?_ (intervalIntegral.integral_add
    ((hs.mul (h.continuousOn_inner hF)).intervalIntegrable_of_Icc hab)
    ((hs.mul (h.continuousOn_inner hG)).intervalIntegrable_of_Icc hab))
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rw [uIcc_of_le hab] at hz
  have hm : MapsTo (fun y ↦ ((z - (a + b) / 2) / 2, (y - (a + b) / 2) / 2)) (Icc a b)
      (Icc (-((b - a) / 4)) ((b - a) / 4) ×ˢ Icc (-((b - a) / 4)) ((b - a) / 4)) :=
    fun y hy ↦ ⟨mem_Icc_centre hz, mem_Icc_centre hy⟩
  have h1 := h.intervalIntegrable_mul (hF.comp (by fun_prop) hm)
  have h2 := h.intervalIntegrable_mul (hG.comp (by fun_prop) hm)
  simp only [Function.comp_def] at h1 h2
  simp only
  rw [← mul_add, ← intervalIntegral.integral_add h1 h2]
  simp only [mul_add]

omit h in
theorem pairing_const_mul (k : ℝ) (F : ℝ → ℝ → ℝ) :
    pairing a b ρ (fun u v ↦ k * F u v) = k * pairing a b ρ F := by
  unfold pairing
  simp only [mul_left_comm _ k, intervalIntegral.integral_const_mul]

theorem pairing_congr {F G : ℝ → ℝ → ℝ}
    (hFG : ∀ u ∈ Icc (-((b - a) / 4)) ((b - a) / 4), ∀ v ∈ Icc (-((b - a) / 4)) ((b - a) / 4),
      F u v = G u v) : pairing a b ρ F = pairing a b ρ G := by
  have hab := h.lt.le
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rw [uIcc_of_le hab] at hz
  congr 1
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hab] at hy
  simp only [hFG _ (mem_Icc_centre hz) _ (mem_Icc_centre hy)]

/-- If `|F| ≤ C` on the square of all `(u, u')`, then `|pairing a b ρ F| ≤ C`, since both measures
are probability measures. -/
theorem abs_pairing_le {F : ℝ → ℝ → ℝ} {C : ℝ}
    (hF : ∀ u ∈ Icc (-((b - a) / 4)) ((b - a) / 4), ∀ v ∈ Icc (-((b - a) / 4)) ((b - a) / 4),
      |F u v| ≤ C) : |pairing a b ρ F| ≤ C := by
  have hab := h.lt.le
  have hi : ∀ z ∈ Icc a b,
      |∫ y in a..b, ρ y * F ((z - (a + b) / 2) / 2) ((y - (a + b) / 2) / 2)| ≤ C := by
    intro z hz
    have := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (g := fun y ↦ ρ y * C)
      (f := fun y ↦ ρ y * F ((z - (a + b) / 2) / 2) ((y - (a + b) / 2) / 2)) hab
      (Filter.Eventually.of_forall fun y hy ↦ by
        have hy' : y ∈ Icc a b := Ioc_subset_Icc_self hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg y hy')]
        exact mul_le_mul_of_nonneg_left (hF _ (mem_Icc_centre hz) _ (mem_Icc_centre hy'))
          (h.nonneg y hy')) (h.intervalIntegrable_mul continuousOn_const)
    rwa [intervalIntegral.integral_mul_const, h.norm, one_mul] at this
  have := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (g := fun z ↦ semicircle a b z * C)
    (f := fun z ↦ semicircle a b z *
      ∫ y in a..b, ρ y * F ((z - (a + b) / 2) / 2) ((y - (a + b) / 2) / 2)) hab
    (Filter.Eventually.of_forall fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (semicircle_nonneg a b z)]
      exact mul_le_mul_of_nonneg_left (hi z (Ioc_subset_Icc_self hz)) (semicircle_nonneg a b z))
    (((continuous_semicircle a b).mul continuous_const).intervalIntegrable _ _)
  rwa [intervalIntegral.integral_mul_const, integral_semicircle h.lt, one_mul] at this

omit h in
theorem pairing_mul (f k : ℝ → ℝ) :
    pairing a b ρ (fun u v ↦ f u * k v) =
      (∫ z in a..b, semicircle a b z * f ((z - (a + b) / 2) / 2)) *
        ∫ y in a..b, ρ y * k ((y - (a + b) / 2) / 2) := by
  unfold pairing
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  simp only [mul_left_comm (ρ _), intervalIntegral.integral_const_mul]
  ring

theorem continuousOn_critKernel :
    ContinuousOn (fun x : ℝ × ℝ ↦ critKernel a b x.1 x.2)
      (Icc (-((b - a) / 4)) ((b - a) / 4) ×ˢ Icc (-((b - a) / 4)) ((b - a) / 4)) := by
  have ha := h.pos
  have hb := h.lt
  have c1 : Continuous fun x : ℝ × ℝ ↦ (a + b) / 2 + x.1 + x.2 := by fun_prop
  have c2 : Continuous fun x : ℝ × ℝ ↦ √(((a + b) / 2 + x.2) ^ 2 - 4 * ((b - a) ^ 2 / 64)) := by
    fun_prop
  have h1 := c1.continuousOn (s := Icc (-((b - a) / 4)) ((b - a) / 4) ×ˢ
    Icc (-((b - a) / 4)) ((b - a) / 4)) |>.inv₀ (by
      rintro ⟨u, v⟩ ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
      simp only at h1 h2 ⊢
      linarith)
  have h2 := c2.continuousOn (s := Icc (-((b - a) / 4)) ((b - a) / 4) ×ˢ
    Icc (-((b - a) / 4)) ((b - a) / 4)) |>.inv₀ (by
      rintro ⟨u, v⟩ ⟨_, ⟨h2, _⟩⟩
      simp only at h2 ⊢
      refine (Real.sqrt_pos.2 ?_).ne'
      nlinarith [mul_pos ha (sub_pos.2 hb)])
  exact h1.mul h2

/-- **The critical equation for moments**: integration against `ρ` is integration against the
semicircle law with the weight `p (2 - (1 - 2/d) ∫ ρ K)`, `p = d (b - a)² / 64`. -/
theorem moment_eq (hd : 0 < d) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ z in a..b, ρ z * f ((z - (a + b) / 2) / 2) = d * ((b - a) ^ 2 / 64) *
      (2 * pairing a b ρ (fun u _ ↦ f u) -
        (1 - 2 * d⁻¹) * pairing a b ρ (fun u v ↦ f u * critKernel a b u v)) := by
  have hab := h.lt.le
  have ha := h.pos
  have hlt := h.lt
  have hs := (continuous_semicircle a b).continuousOn (s := Icc a b)
  have hK := h.continuousOn_inner h.continuousOn_critKernel
  have hfc : Continuous fun z : ℝ ↦ f ((z - (a + b) / 2) / 2) := hf.comp (by fun_prop)
  have hker : ∀ z ∈ Icc a b, ∫ y in a..b, ρ y / ((y + z) * √((b + y) * (y + a))) =
      1 / 4 * ∫ y in a..b, ρ y *
        critKernel a b ((z - (a + b) / 2) / 2) ((y - (a + b) / 2) / 2) := by
    intro z hz
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have e : (b + y) * (y + a) = 2 ^ 2 * (((a + b) / 2 + (y - (a + b) / 2) / 2) ^ 2 -
      4 * ((b - a) ^ 2 / 64)) := by ring
    simp only [critKernel]
    rw [e, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
      show y + z = 2 * ((a + b) / 2 + (z - (a + b) / 2) / 2 + (y - (a + b) / 2) / 2) by ring]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have e1 : pairing a b ρ (fun u _ ↦ f u) =
      ∫ z in a..b, semicircle a b z * f ((z - (a + b) / 2) / 2) := by
    have := pairing_mul (a := a) (b := b) (ρ := ρ) f fun _ ↦ 1
    simpa [h.norm] using this
  have e2 : pairing a b ρ (fun u v ↦ f u * critKernel a b u v) =
      ∫ z in a..b, semicircle a b z * f ((z - (a + b) / 2) / 2) *
        ∫ y in a..b, ρ y * critKernel a b ((z - (a + b) / 2) / 2) ((y - (a + b) / 2) / 2) := by
    unfold pairing
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    simp only [mul_left_comm (ρ _), intervalIntegral.integral_const_mul]
    ring
  rw [e1, e2, mul_sub, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
  · refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le hab] at hz
    have h0 : b - a ≠ 0 := by linarith
    have := Real.pi_ne_zero
    rw [h.eq z hz, hker z hz]
    simp only [semicircle]
    field_simp
    ring
  · exact ((hs.mul hfc.continuousOn).const_mul _ |>.const_mul _).intervalIntegrable_of_Icc hab
  · exact (((hs.mul hfc.continuousOn).mul hK).const_mul _ |>.const_mul _).intervalIntegrable_of_Icc
      hab

/-- The interval of a critical density starts at most at `1`. -/
theorem le_one : a ≤ 1 := by
  have hab := h.lt.le
  have ha := h.pos
  have h1 : ∫ z in a..b, ρ z / z ≤ ∫ z in a..b, ρ z * a⁻¹ := by
    refine intervalIntegral.integral_mono_on hab ?_
      (h.intervalIntegrable_mul continuousOn_const) fun z hz ↦ ?_
    · exact (h.continuousOn.div continuousOn_id fun z hz ↦
        (ha.trans_le hz.1).ne').intervalIntegrable_of_Icc hab
    · exact mul_le_mul_of_nonneg_left (inv_anti₀ ha hz.1) (h.nonneg z hz)
  rw [h.inv, intervalIntegral.integral_mul_const, h.norm, one_mul] at h1
  exact (one_le_inv₀ ha).1 h1

/-- The interval of a critical density ends at least at `1`. -/
theorem one_le : 1 ≤ b := by
  have hab := h.lt.le
  have ha := h.pos
  have h1 : ∫ z in a..b, ρ z * b⁻¹ ≤ ∫ z in a..b, ρ z / z := by
    refine intervalIntegral.integral_mono_on hab (h.intervalIntegrable_mul continuousOn_const) ?_
      fun z hz ↦ ?_
    · exact (h.continuousOn.div continuousOn_id fun z hz ↦
        (ha.trans_le hz.1).ne').intervalIntegrable_of_Icc hab
    · exact mul_le_mul_of_nonneg_left (inv_anti₀ (ha.trans_le hz.1) hz.2) (h.nonneg z hz)
  rw [h.inv, intervalIntegral.integral_mul_const, h.norm, one_mul] at h1
  exact (inv_le_one₀ (ha.trans h.lt)).1 h1

end IsCriticalDensity

end LGT.OneLink
