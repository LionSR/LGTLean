/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.CoherentFlow
import LGTLean.Net.SpectralFlow.Adaptive
import LGTLean.Net.SpectralFlow.PairBound

/-!
# Uniform spatial summation with a minimum of two weights

Admissible weights are closed under pointwise minimum. At each centre take the
estimate corresponding to the smaller weight there. The strength is the larger
of two constants, with no sum of rates. Splitting the minimum by the geometric mean
then pays for distance with the variable exponent and for summation with a fixed one.

This belongs with spectral flow in QICLean once the local net interface settles.
-/

open Finset Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

variable {V A : Type*} [Fintype V] [DecidableEq V] [CStarAlgebra A]
  {p m : ℕ} {D s M : ℝ} {g : Geometry V D m} {ω η : V → ℝ} {J L : ℝ}

omit [Fintype V] in
/-- The smaller of two weights still propagates. The decision is made anew at each
centre, without any comparison of the two profiles at different sites. -/
theorem HasStrength.min {ι : Type*} [Fintype ι] {S : ι → Finset V} {T : ι → A}
    (h : HasStrength ω J S T) (h' : HasStrength η L S T)
    (hn : ∀ x, 0 ≤ ω x) (hn' : ∀ x, 0 ≤ η x) :
    HasStrength (fun x ↦ min (ω x) (η x)) (max J L) S T := by
  intro x
  dsimp only
  rcases le_total (ω x) (η x) with hle | hle
  · rw [min_eq_left hle]
    refine le_trans ?_ ((h x).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (hn x)))
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (sum_le_sum fun y _ ↦ min_le_left _ _) (norm_nonneg _)
  · rw [min_eq_right hle]
    refine le_trans ?_ ((h' x).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (hn' x)))
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (sum_le_sum fun y _ ↦ min_le_right _ _) (norm_nonneg _)

theorem IsShellWeight.min (h : IsShellWeight A g p s M ω J)
    (h' : IsShellWeight A g p s M η L) :
    IsShellWeight A g p s M (fun x ↦ min (ω x) (η x)) (max J L) :=
  ⟨fun x ↦ le_min (h.nonneg x) (h'.nonneg x), h.strength_nonneg.trans (le_max_left ..),
    fun N T hT ↦ (h.bound N T hT).min (h'.bound N T hT) h.nonneg h'.nonneg⟩

/-- A single weight adapted both to the filter index and to summation. -/
def mixedWeight (ρ : V → ℕ) (p : ℕ) (s D : ℝ) (m : ℕ) (M : ℝ) (y : V) : ℝ :=
  min (weight ρ (rate p s D m M) (kernelExponent p) y)
    (weight ρ (rateBase s D m M / 2) (kernelExponent 1) y)

/-- Strength used for all mixed weights, independent of the order of the filter. -/
def mixedStrength (s D : ℝ) (m : ℕ) (M : ℝ) : ℝ :=
  max (generatorStrength s D m M) (coarseStrength s D m M)

theorem mixedStrength_nonneg (hs : 0 < s) (hD : 0 ≤ D) (m : ℕ) (hM : 0 ≤ M) :
    0 ≤ mixedStrength s D m M :=
  (generatorStrength_nonneg hs hD m hM).trans (le_max_left ..)

theorem Geometry.IsDistance.mixed (A : Type*) [CStarAlgebra A]
    (hp : 1 ≤ p) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M) {ρ : V → ℕ}
    (hρ : g.IsDistance ρ) :
    IsShellWeight A g p s M (mixedWeight ρ p s D m M) (mixedStrength s D m M) :=
  (hρ.isShellWeight A hp hs hD hM).min (hρ.isShellWeight_coarse A hp hs hD hM)

omit [DecidableEq V] in
theorem mixedWeight_self (g : Geometry V D m) (hp : 1 ≤ p) (s M : ℝ) (x : V) :
    mixedWeight (g.dist x) p s D m M x = 1 := by
  simp [mixedWeight, weight, g.refl, Real.zero_rpow (kernelExponent_pos hp).ne',
    Real.zero_rpow (kernelExponent_pos le_rfl).ne']

/-- Fixed summation cost per centre. -/
def mixedMass (s D : ℝ) (m : ℕ) (M : ℝ) : ℝ :=
  weightMass D m (rateBase s D m M / 4) (kernelExponent 1)

theorem mixedMass_nonneg (s : ℝ) (hD : 0 ≤ D) (m : ℕ) (M : ℝ) :
    0 ≤ mixedMass s D m M :=
  mul_nonneg hD (tsum_nonneg fun _ ↦ by positivity)

omit [DecidableEq V] in
/-- **No polynomial cost in the index.** The same constant works from zero
distance to infinity and for all choices of the filter. -/
theorem Geometry.sum_mixedWeight_le (g : Geometry V D m)
    (hp : 1 ≤ p) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M)
    {r : ℝ} (hr : 0 ≤ r) (x : V) (K : Finset V) (hsep : ∀ y ∈ K, r ≤ g.dist x y) :
    ∑ y ∈ K, mixedWeight (g.dist x) p s D m M y ≤
      mixedMass s D m M * Real.exp (-(rate p s D m M / 2 * r ^ kernelExponent p)) := by
  have ha := rate_pos hp hs D m hM
  have hb := rateBase_pos hs D m hM
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (g.sum_weight_le hD (show 0 < rateBase s D m M / 4 by positivity)
      (kernelExponent_pos le_rfl) x) (Real.exp_pos _).le)
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ K)
    (fun _ _ _ ↦ mul_nonneg (weight_nonneg ..) (Real.exp_pos _).le))
  refine sum_le_sum fun y hy ↦ ?_
  rw [mixedWeight, weight, weight, weight, ← Real.exp_add]
  have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr (hsep y hy)
    (kernelExponent_pos hp).le) ha.le
  rcases le_total (-rate p s D m M * (g.dist x y : ℝ) ^ kernelExponent p)
      (-(rateBase s D m M / 2) * (g.dist x y : ℝ) ^ kernelExponent 1) with h | h
  · exact min_le_of_left_le (Real.exp_le_exp.2 (by linarith))
  · exact min_le_of_right_le (Real.exp_le_exp.2 (by linarith))

omit [DecidableEq V] in
/-- **Adaptive summed tail.** The rate is the same as in the pointwise comparison,
and the amplitude is just a fixed square-root exponential sum. -/
theorem Geometry.sum_mixedWeight_adaptive (g : Geometry V D m)
    (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M) {r : ℝ} (hr : 0 ≤ r)
    (x : V) (K : Finset V) (hsep : ∀ y ∈ K, r ≤ g.dist x y) :
    ∑ y ∈ K, mixedWeight (g.dist x) (adaptiveIndex r) s D m M y ≤
      mixedMass s D m M * Real.exp (-(adaptiveRate (rateBase s D m M) * nearLinear r)) := by
  refine (g.sum_mixedWeight_le (adaptiveIndex_pos r) hs hD hM hr x K hsep).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mixedMass_nonneg s hD m M)
  rw [Real.exp_le_exp, rate]
  linarith [nearLinear_le_adaptive (rateBase_pos hs D m hM) hr]

end ManyBody.SpectralFlow

end
