/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThermalGap
import LGTLean.Examples.IsingCriticalFlux
import LGTLean.Examples.IsingBoundary.Homogeneity

/-!
# An even gap from the mean excitation energy at positive temperature

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue. `HasEvenGap L a b d` means that `⟨f, M f⟩ ≤ (Λ − d) ‖f‖²` for every real
function `f` that is even, i.e. invariant under the flip `Z2.flipAll` of all spins, and orthogonal
to an eigenvector for the largest eigenvalue `Λ` of `M`.

`HasMeanExcessLE L a b T ε` says that the thermal expectation of `H` at inverse temperature `T`
exceeds the ground state energy by at most `ε`. Suppose that `ε` is exponentially small for `T` of
the order of `L`, and that an even gap `d`, possibly small, is already known. Then the even gap is
at least a fixed `g`: under `16 ε ≤ d e^{−Tg}` and `16 T ε ≤ e^{−Tg}` there are at most two levels
with an excitation energy less than `g`, and the second one is odd, since the even levels lie at
least `d` above the ground state and this level is closer. Here the thermal trace of the flip of all
spins, which is nonnegative, excludes further odd levels.

The initial gap `c b/L³⁸` is known for all `a ≥ 0` and `b > 0`. So a bound `C L² e^{−cL}` on the
mean excitation energy at inverse temperature `L` implies an even gap at least `g` on all large
squares, for each `g < c`. The bound on the mean excitation energy is a hypothesis.

## Main definitions

* `LGT.Ising.HasMeanExcessLE`: a bound on the mean excitation energy.

## Main results

* `LGT.Ising.HasEvenGap.isolate`: at most two levels below `g`.
* `LGT.Ising.HasEvenGap.improve`: the improved even gap on one square.
* `LGT.Ising.eventually_evenGap_of_meanExcess`, `LGT.Ising.eventually_evenGap_of_thermal`: a gap
  uniform in `L`.
-/

open Matrix Finset Filter LGT.FieldResponse LGT.TraceSpectrum
open scoped Matrix.Norms.Operator

noncomputable section

namespace LGT.Ising
open Z2

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {l : ℕ} [NeZero l] {a b d T ε g : ℝ}

/-- At inverse temperature `T` the thermal expectation of the Hamiltonian `H = −M` exceeds its
lowest eigenvalue by at most `ε`. Here `a` is the coupling of neighbouring spins and `b` the
transverse field. -/
def HasMeanExcessLE (l : ℕ) [NeZero l] (a b T ε : ℝ) : Prop :=
  let hM := isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b
  ∀ i₀, (∀ i, hM.eigenvalues i ≤ hM.eigenvalues i₀) →
    meanExcess (periodicMatrix l a b) (hM.eigenvalues i₀) T ≤ ε

/-- Let `b, d > 0` and `T, g, ε ≥ 0`, let the even gap be at least `d`, and let the mean excitation
energy at inverse temperature `T` be at most `ε`. If `16 ε ≤ d e^{−Tg}` and `16 T ε ≤ e^{−Tg}`, then
every level with an excitation energy less than `g` has an excitation energy less than `d` and at
most `3 ε e^{Tg}`, and there are at most two such levels, including the ground state. -/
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

/-- Let `b, d > 0` and `T, g, ε ≥ 0`, let the even gap be at least `d`, and let the mean excitation
energy at inverse temperature `T` be at most `ε`. If `16 ε ≤ d e^{−Tg}` and `16 T ε ≤ e^{−Tg}`, then
the even gap is at least `g`. -/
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

/-- Let `b, d, C > 0` and `0 < g < c`. For all sufficiently large `L`, if the even gap is at least
`d/L^m` and the mean excitation energy at inverse temperature `L` is at most `C L² e^{−cL}`, then
the even gap is at least `g`. -/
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

/-- **An even gap from the mean energy.** Let `a ≥ 0`, `b, C > 0` and `0 < g < c`. For all
sufficiently large `L`, if the mean excitation energy at inverse temperature `L` is at most
`C L² e^{−cL}`, then the even gap is at least `g`. -/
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
