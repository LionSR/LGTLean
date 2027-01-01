/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Return amplitudes for a finite set of lines and a continuum

Use `MeasureTheory.charFun μ t` for the integral of `exp (i t E)`
against a finite positive measure on the energy axis. Replacing
`t` by `-t` just conjugates the answer. If the restriction off
a finite set is absolutely continuous, only those finitely many
frequencies persist at late times. Their total mass is the exact
limit superior of the absolute value of the amplitude.

The inputs are the Riemann–Lebesgue lemma and compactness of
a finite product of circles.
-/

open Filter MeasureTheory Topology

noncomputable section

namespace LGT

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- The absolutely continuous part of a finite energy distribution
has vanishing return amplitude. -/
theorem tendsto_charFun_of_absolutelyContinuous (hμ : μ ≪ volume) :
    Tendsto (charFun μ) atTop (𝓝 0) := by
  let c : ℝ := (2 * Real.pi)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have ht : Tendsto (fun t : ℝ ↦ -(c * t)) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)).mono_right atBot_le_cocompact
  have h := (Real.tendsto_integral_exp_smul_cocompact
    (fun x ↦ ((μ.rnDeriv volume x).toReal : ℂ))).comp ht
  refine h.congr fun t ↦ ?_
  rw [charFun_apply_real]
  refine Eq.trans ?_ (congrArg (fun ν : Measure ℝ ↦
    ∫ x : ℝ, Complex.exp (t * x * Complex.I) ∂ν) (Measure.withDensity_rnDeriv_eq μ volume hμ))
  rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
    (Measure.rnDeriv_lt_top _ _)]
  apply integral_congr_ae
  filter_upwards with x
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, Complex.real_smul, mul_comm]
  congr 2
  have he : 2 * Real.pi * -(x * -(c * t)) = t * x := by
    calc
      _ = (2 * Real.pi * c) * (t * x) := by ring
      _ = _ := by rw [show 2 * Real.pi * c = 1 from mul_inv_cancel₀ (by positivity), one_mul]
  rw [he, Complex.ofReal_mul]

variable {s : Set ℝ}

theorem integrable_return (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (t * x * Complex.I)) μ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  exact Eventually.of_forall fun x ↦ by
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

/-- The contribution of a finite set of energies is a finite sum of phases. -/
theorem charFun_restrict_finite (hs : s.Finite) (t : ℝ) :
    charFun (μ.restrict s) t = ∑ x ∈ hs.toFinset, μ.real {x} •
      Complex.exp (t * x * Complex.I) := by
  rw [charFun_apply_real]
  simpa only [hs.coe_toFinset] using setIntegral_finset (μ := μ)
    (f := fun x : ℝ ↦ Complex.exp (t * x * Complex.I)) hs.toFinset
      (integrable_return _ t)

/-- Removing the return from the exceptional energies leaves a decaying amplitude. -/
theorem tendsto_charFun_sub_restrict (hs : MeasurableSet s) (hμ : μ.restrict sᶜ ≪ volume) :
    Tendsto (fun t ↦ charFun μ t - charFun (μ.restrict s) t) atTop (𝓝 0) := by
  refine (tendsto_charFun_of_absolutelyContinuous hμ).congr fun t ↦ ?_
  have h : charFun μ t = charFun (μ.restrict s) t + charFun (μ.restrict sᶜ) t := by
    simp only [charFun_apply_real]
    rw [← integral_add_measure (integrable_return _ t) (integrable_return _ t),
      Measure.restrict_add_restrict_compl hs]
  rw [h, add_sub_cancel_left]

/-- Any finite set of energies admits arbitrarily late common returns.
The times can be chosen integral. -/
theorem exists_tendsto_energy_phases (hs : s.Finite) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ ∀ x ∈ s,
      Tendsto (fun n ↦ Complex.exp ((r n : ℂ) * x * Complex.I)) atTop (𝓝 1) := by
  let : Fintype s := hs.fintype
  let q : ℕ → s → ℂ := fun n x ↦ Complex.exp ((n : ℂ) * (x.val : ℂ) * Complex.I)
  have hc : IsCompact {z : s → ℂ | ∀ x, z x ∈ Metric.sphere (0 : ℂ) 1} :=
    isCompact_pi_infinite fun _ ↦ isCompact_sphere _ _
  have hm (n : ℕ) (x : s) : q n x ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖Complex.exp ((n : ℂ) * (x.val : ℂ) * Complex.I)‖ = 1
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  obtain ⟨z, hz, φ, hφ, hq⟩ := hc.tendsto_subseq (x := q) hm
  let ψ := fun n ↦ φ n + n
  have hψ : Tendsto ψ atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) tendsto_id
  refine ⟨fun n ↦ φ (ψ n) - φ n, tendsto_atTop_mono (f := id) (fun n ↦ ?_) tendsto_id, ?_⟩
  · have hh : φ n + n ≤ φ (ψ n) := hφ.id_le (ψ n)
    change n ≤ _
    omega
  intro x hx
  let i : s := ⟨x, hx⟩
  have hz' : z i ≠ 0 := by
    have hu := hz i
    rw [Metric.mem_sphere, dist_zero_right] at hu
    exact norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have ht := tendsto_pi_nhds.mp hq i
  have h := (ht.comp hψ).div ht hz'
  rw [div_self hz'] at h
  refine h.congr fun n ↦ ?_
  have hle : φ n ≤ φ (ψ n) := (Nat.le_add_right (φ n) n).trans (hφ.id_le (ψ n))
  rw [Nat.cast_sub hle, sub_mul, sub_mul, Complex.exp_sub]
  rfl

/-- Along a sequence of integer times tending to infinity, the return
amplitude tends to the total mass on the exceptional energies. -/
theorem exists_tendsto_charFun_of_finite (hs : s.Finite) (hμ : μ.restrict sᶜ ≪ volume) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
      Tendsto (fun n ↦ charFun μ (r n : ℝ)) atTop (𝓝 (μ.real s : ℂ)) := by
  obtain ⟨r, hr, h⟩ := exists_tendsto_energy_phases hs
  have ht : Tendsto (fun n ↦ charFun (μ.restrict s) (r n : ℝ)) atTop
      (𝓝 (charFun (μ.restrict s) 0)) := by
    simp only [charFun_restrict_finite hs, Complex.ofReal_natCast, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero]
    exact tendsto_finsetSum _ fun i hi ↦
      tendsto_const_nhds.smul (h i (hs.mem_toFinset.mp hi))
  rw [charFun_zero, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter] at ht
  have hu := (tendsto_charFun_sub_restrict hs.measurableSet hμ).comp
    (tendsto_natCast_atTop_atTop.comp hr)
  refine ⟨r, hr, ?_⟩
  simpa [Function.comp_def] using hu.add ht

/-- **The exact recurring amplitude.** For a finite positive measure
absolutely continuous off a finite set, the limit superior of the
modulus of its characteristic function is the total mass of its atoms. -/
theorem limsup_norm_charFun_of_finite (hs : s.Finite) (hμ : μ.restrict sᶜ ≪ volume) :
    limsup (fun t ↦ ‖charFun μ t‖) atTop = μ.real s := by
  apply le_antisymm
  · have h := (tendsto_charFun_sub_restrict hs.measurableSet hμ).norm.add_const (μ.real s)
    rw [norm_zero, zero_add] at h
    refine le_trans (limsup_le_limsup ?_ (isCoboundedUnder_le_of_eventually_le _
      (Eventually.of_forall fun t ↦ norm_nonneg (charFun μ t))) h.isBoundedUnder_le) h.limsup_eq.le
    refine Eventually.of_forall fun t ↦ ?_
    have hb := norm_charFun_le (μ := μ.restrict s) t
    rw [measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter] at hb
    exact (norm_le_norm_sub_add _ _).trans (add_le_add_right hb _)
  · obtain ⟨r, hr, h⟩ := exists_tendsto_charFun_of_finite hs hμ
    refine le_limsup_of_le
      (isBoundedUnder_of_eventually_le (Eventually.of_forall fun t ↦ norm_charFun_le (μ := μ) t))
      fun c hc ↦ ?_
    have ht := le_of_tendsto h.norm ((tendsto_natCast_atTop_atTop.comp hr).eventually hc)
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] at ht

/-- Decay of the full amplitude tests whether all the exceptional
energies together have zero mass. -/
theorem tendsto_charFun_zero_iff_of_finite (hs : s.Finite) (hμ : μ.restrict sᶜ ≪ volume) :
    Tendsto (charFun μ) atTop (𝓝 0) ↔ μ s = 0 := by
  constructor
  · intro ht
    have h := ht.norm.limsup_eq
    rw [limsup_norm_charFun_of_finite hs hμ, norm_zero] at h
    exact (measureReal_eq_zero_iff (measure_ne_top μ s)).1 h
  · intro hz
    have he := Measure.restrict_add_restrict_compl (μ := μ) hs.measurableSet
    rw [Measure.restrict_eq_zero.mpr hz, zero_add] at he
    rw [he] at hμ
    exact tendsto_charFun_of_absolutelyContinuous hμ

end LGT
