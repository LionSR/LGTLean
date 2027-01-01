/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrbitLaw
import LGTLean.Net.OrbitRate

/-!
# A finite-time lower bound for arbitrary spectral measures

Take a part of the law whose density is bounded by `c` and supported on a
bounded interval. Its time samples are the images of mutually orthogonal
vectors by a contraction. Counting them bounds the dimension of any
approximating space for the original orbit. The length and location of
the supporting interval drop out of the resulting estimate.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

noncomputable section

namespace ManyBody.UnitaryFlow

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem sum_sq_inner_contraction [CompleteSpace K] [CompleteSpace H]
    {ι : Type*} {y : ι → K} (hy : Orthonormal ℂ y) (s : Finset ι)
    {C : K →L[ℂ] H} (hc : ‖C‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r) (z : H) :
    ∑ i ∈ s, ‖⟪C ((√r : ℂ) • y i), z⟫_ℂ‖ ^ 2 ≤ r * ‖z‖ ^ 2 := by
  have ha : ‖C.adjoint z‖ ≤ ‖z‖ := by
    refine (C.adjoint.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rwa [ContinuousLinearMap.adjoint.norm_map]
  simp only [← ContinuousLinearMap.adjoint_inner_right, inner_smul_left, norm_mul,
    RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt hr, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((hy.sum_inner_products_le (s := s) _).trans
    (pow_le_pow_left₀ (norm_nonneg _) ha _)) hr

theorem energyWave_bessel {a w c : ℝ} (hw : 0 < w) (hc : 0 < c)
    (h : ν ≤ ENNReal.ofReal c • volume.restrict (Ioc a (a + w))) (s : Finset ℕ)
    (z : Lp ℂ 2 ν) :
    ∑ i ∈ s, ‖⟪energyWave ν (i * (2 * π / w)), z⟫_ℂ‖ ^ 2 ≤ c * w * ‖z‖ ^ 2 := by
  have : Fact (0 < w) := ⟨hw⟩
  have := intervalLaw_probability a hw
  let y := energyWave (intervalLaw a w)
  let r := c * w
  have hr : 0 < r := mul_pos hc hw
  let ρ := ENNReal.ofReal r • intervalLaw a w
  have : IsFiniteMeasure ρ := ⟨by simp [ρ]⟩
  have hρ : ν ≤ ρ := by
    unfold ρ r intervalLaw
    rwa [ENNReal.ofReal_mul hc.le, smul_smul, mul_assoc,
      ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top, mul_one]
  have hg (s t : ℝ) :
      ⟪(√r : ℂ) • y s, (√r : ℂ) • y t⟫_ℂ = charFun ρ (s - t) := by
    rw [inner_smul_left, inner_smul_right, inner_energyWave, Complex.conj_ofReal, ← mul_assoc,
      ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hr.le]
    simp only [ρ, charFun_apply_real, integral_smul_measure, ENNReal.toReal_ofReal hr.le,
      Complex.real_smul]
  obtain ⟨C, hC, hCy⟩ := exists_orbit_contraction hρ (u := fun t ↦ (√r : ℂ) • y t)
    hg (inner_energyWave ν)
  have ho : Orthonormal ℂ (fun i : ℕ ↦ y (i * (2 * π / w))) := by
    simpa only [Function.comp_def, Int.cast_neg, Int.cast_natCast, neg_neg] using
      (orthonormal_interval_samples (y := y) (inner_energyWave _)).comp
        (fun i : ℕ ↦ -(i : ℤ)) (neg_injective.comp Int.ofNat_injective)
  simpa only [hCy] using sum_sq_inner_contraction ho s hC hr.le z

/-- **Finite-time lower bound from a submeasure.** The tolerance is in
Hilbert norm, so its square must be subtracted from the retained mass.
The estimate is useful for all truncation levels `c` simultaneously. -/
theorem orbitDimension_lower_of_submeasure [CompleteSpace K]
    {U : UnitaryFlow K} {x : K} {a w c ε T : ℝ}
    (hx : ∀ t, ⟪x, U t x⟫_ℂ = charFun μ (-t))
    (hν : ν ≤ μ) (hc : 0 < c) (hw : 0 < w)
    (h : ν ≤ ENNReal.ofReal c • volume.restrict (Ioc a (a + w)))
    (hε : 0 < ε) (hT : 0 ≤ T) :
    T * (ν.real univ - ε ^ 2) ≤ 2 * π * c * U.orbitDimension x T ε := by
  by_cases hm : ν.real univ ≤ ε ^ 2
  · exact (mul_nonpos_of_nonneg_of_nonpos hT (sub_nonpos.mpr hm)).trans (by positivity)
  have hg (s t : ℝ) : ⟪U s x, U t x⟫_ℂ = charFun μ (s - t) := by
    rw [U.inner_apply_left, ← U.map_add, hx]
    congr 1
    ring
  obtain ⟨C, hC, hCy⟩ := exists_orbit_contraction hν (u := fun t ↦ U t x)
    hg (inner_energyWave ν)
  obtain ⟨S, hS, hdim, hs⟩ := U.exists_orbitDimension x T hε
  let V := S.map C.toLinearMap
  have hp : 0 < 2 * π / w := by positivity
  let n := ⌊T / (2 * π / w)⌋₊
  let s := Finset.range (n + 1)
  let y (i : ℕ) := energyWave ν (i * (2 * π / w))
  have hv (i : ℕ) (hi : i ∈ s) : ∃ z ∈ V, ‖y i - z‖ ≤ ε := by
    have ht : (i : ℝ) * (2 * π / w) ≤ T := (le_div_iff₀ hp).mp
      ((Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans
        (Nat.floor_le (div_nonneg hT hp.le)))
    obtain ⟨z, hz, he⟩ := hs _ ⟨by positivity, ht⟩
    refine ⟨C z, ⟨z, hz, rfl⟩, ?_⟩
    rw [show y i = C (U (i * (2 * π / w)) x) from (hCy _).symm, ← map_sub]
    exact (C.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hC).trans he)
  have hb := dimension_of_bessel_samples (y := y) s (A := ν.real univ)
    (fun _ _ ↦ norm_sq_energyWave _ _) (energyWave_bessel hw hc h s) V hv
  have hd : (Module.finrank ℂ V : ℝ) ≤ U.orbitDimension x T ε := by
    rw [← hdim]
    exact Nat.cast_le.mpr (Submodule.finrank_map_le _ _)
  have ht : T / (2 * π / w) ≤ (s.card : ℝ) := by
    simpa [s, n] using (Nat.lt_floor_add_one (T / (2 * π / w))).le
  apply le_of_mul_le_mul_right _ hw
  calc
    _ = T / (2 * π / w) * (ν.real univ - ε ^ 2) * (2 * π) := by
      field_simp
    _ ≤ c * w * U.orbitDimension x T ε * (2 * π) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr ((lt_of_not_ge hm).le))).trans
        (hb.trans (mul_le_mul_of_nonneg_left hd (by positivity)))
    _ = _ := by ring

end ManyBody.UnitaryFlow
