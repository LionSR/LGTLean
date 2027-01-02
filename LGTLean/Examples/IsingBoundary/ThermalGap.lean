/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThermalGap
import LGTLean.Examples.IsingCriticalFlux
import LGTLean.Examples.IsingBoundary.Homogeneity

/-!
# An even gap from the thermal mean in the square-lattice Ising model

The preliminary gap `d` may depend on the circumference. One first
uses nonnegativity of the thermal trace of global spin reversal. A level
other than the ground level closer than `d` must be odd. Combining the trace
and the mean excitation energy shows that at most two levels lie in a
specified smaller energy window.

The polynomial preliminary gap holds for every nonnegative coupling.
The exponentially accurate estimate on the mean energy is an explicit
hypothesis.
-/

open Matrix Finset Filter LGT.FieldResponse LGT.TraceSpectrum
open scoped Matrix.Norms.Operator

noncomputable section

namespace LGT.Ising
open Z2

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {l : ℕ} [NeZero l] {a b d T ε g : ℝ}

/-- Mean excitation energy at inverse temperature `T` bounded by `ε`.
The parameter `a` is the coupling of neighbouring spins and `b` the flip rate. -/
def HasMeanExcessLE (l : ℕ) [NeZero l] (a b T ε : ℝ) : Prop :=
  let hM := isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b
  ∀ i₀, (∀ i, hM.eigenvalues i ≤ hM.eigenvalues i₀) →
    meanExcess (periodicMatrix l a b) (hM.eigenvalues i₀) T ≤ ε

/-- At most one odd level can accompany the even ground level in the
smaller spectral window. No assumption on the parity of `l` is needed. -/
theorem HasEvenGap.isolate (h : HasEvenGap l a b d) (hb : 0 < b)
    (hT : 0 ≤ T) (hg : 0 ≤ g) (hd : 0 < d) (he : 0 ≤ ε)
    (he₁ : 16 * ε ≤ d * Real.exp (-(T * g)))
    (he₂ : 16 * T * ε ≤ Real.exp (-(T * g)))
    (hmean : HasMeanExcessLE l a b T ε) :
    let hM := isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b
    ∀ i₀, (∀ i, hM.eigenvalues i ≤ hM.eigenvalues i₀) →
      (∀ i, hM.eigenvalues i₀ - hM.eigenvalues i < g →
        hM.eigenvalues i₀ - hM.eigenvalues i < d ∧
        hM.eigenvalues i₀ - hM.eigenvalues i ≤ 3 * ε * Real.exp (T * g)) ∧
      (univ.filter fun i ↦ hM.eigenvalues i₀ - hM.eigenvalues i < g).card ≤ 2 := by
  intro hM i₀ hi₀
  refine thermalIsolation_of_perm hM flipAll (twistedMatrix_nonneg _ a hb.le) hi₀ hT hg
    hd he he₁ he₂ ?_ (hmean i₀ hi₀)
  intro i hi hsmall
  let f := hM.eigenfunction i
  have hp : ∀ U, f (flipAll U) + f (flipAll (flipAll U)) = f U + f (flipAll U) :=
    fun U ↦ by rw [flipAll_flipAll, add_comm]
  have hev : ∀ U, (fun V ↦ f V + f (flipAll V)) (flipAll U) =
      (fun V ↦ f V + f (flipAll V)) U := hp
  have hzero : hM.realCoefficient (fun V ↦ f V + f (flipAll V)) i = 0 := by
    refine (h.coefficient_eq_zero_or hb hi₀ hev hi).resolve_right ?_
    change ¬ hM.eigenvalues i ≤ hM.eigenvalues i₀ - d
    linarith
  rw [Matrix.IsHermitian.realCoefficient] at hzero
  simp only [f, mul_add, sum_add_distrib, hM.sum_eigenfunction_mul, ite_true] at hzero
  unfold permutationMean
  linarith

/-- Upgrade a preliminary even gap to `g` by one thermal estimate. -/
theorem HasEvenGap.improve (h : HasEvenGap l a b d) (hb : 0 < b)
    (hT : 0 ≤ T) (hg : 0 ≤ g) (hd : 0 < d) (he : 0 ≤ ε)
    (he₁ : 16 * ε ≤ d * Real.exp (-(T * g)))
    (he₂ : 16 * T * ε ≤ Real.exp (-(T * g)))
    (hmean : HasMeanExcessLE l a b T ε) : HasEvenGap l a b g := by
  intro i₀ hi₀ f hf horth
  have hM := isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b
  have hiso := (h.isolate hb hT hg hd he he₁ he₂ hmean i₀ hi₀).1
  rw [form, hM.sum_mul_mulVec, hM.sum_sq, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hi : i = i₀
  · subst i
    simp [horth]
  rcases h.coefficient_eq_zero_or hb hi₀ hf hi with hzero | hup
  · simp [hzero]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have heig : hM.eigenvalues i ≤ hM.eigenvalues i₀ - d := hup
  by_contra! hbad
  have hsmall := (hiso i (by linarith)).1
  linarith

/-- A polynomial preliminary gap and exponentially accurate thermal energy
density on a time circle of length `L` imply a fixed even gap on all
sufficiently large tori. Any positive rate smaller than `c` works. -/
theorem eventually_evenGap_of_meanExcess {C c : ℝ} (m : ℕ)
    (hb : 0 < b) (hd : 0 < d) (hC : 0 < C) (hg : 0 < g) (hgc : g < c) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
      HasEvenGap L a b (d / (L : ℝ) ^ m) →
      HasMeanExcessLE L a b L (C * (L : ℝ) ^ 2 * Real.exp (-(c * L))) →
      HasEvenGap L a b g := by
  filter_upwards [eventually_gt_atTop 0,
    eventually_pow_mul_exp_lt (m + 2) (sub_pos.mpr hgc)
      (show 0 < d / (16 * C) by positivity),
    eventually_pow_mul_exp_lt 3 (sub_pos.mpr hgc)
      (show 0 < 1 / (16 * C) by positivity)] with L hL h₁ h₂
  intro _ h hmean
  have hL' : 0 < (L : ℝ) := by positivity
  have he : Real.exp (-(c * L)) =
      Real.exp (-((c - g) * L)) * Real.exp (-((L : ℝ) * g)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  refine h.improve hb hL'.le hg.le (by positivity) (ε := C * (L : ℝ) ^ 2 *
    Real.exp (-(c * L))) (by positivity) ?_ ?_ hmean
  · rw [he, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [le_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity), pow_add] at h₁
    linarith
  · rw [he, ← mul_assoc, ← mul_assoc]
    refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
    rw [lt_div_iff₀ (by positivity)] at h₂
    linarith

/-- At every ferromagnetic coupling, control of the mean excitation
energy at inverse temperature `L` alone suffices. The polynomial preliminary
spacing follows from `Boundary.uniform_even`. -/
theorem eventually_evenGap_of_thermal {C c : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) (hC : 0 < C) (hg : 0 < g) (hgc : g < c) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
      HasMeanExcessLE L a b L (C * (L : ℝ) ^ 2 * Real.exp (-(c * L))) →
      HasEvenGap L a b g := by
  obtain ⟨d, hd, h⟩ := Boundary.uniform_even
  filter_upwards [eventually_evenGap_of_meanExcess (a := a) 38 hb (mul_pos hd hb) hC hg hgc]
    with L H
  intro _ hmean
  exact H (h L a b ha hb) hmean

end LGT.Ising
