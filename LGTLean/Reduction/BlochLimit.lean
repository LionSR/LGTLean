/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochNearest
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Fourier sums on larger and larger two-dimensional tori

Let `s_i(z)`, `z ∈ ℤ²`, be numbers with `|s_i(z)| ≤ C e^{-|z|_1 / 8}` that converge to `s(z)` for
every `z`, and let `P_i → ∞`. Then the sums `∑_z e^{i k · z} s_i(z)` over the representatives of the
torus of period `P_i` with the smallest absolute values converge to `∑_{z ∈ ℤ²} e^{i k · z} s(z)`,
uniformly on the strip `|Im k_1| + |Im k_2| ≤ 1 / 16` (`LGT.eventually_norm_torusSum_sub_le`). The
limit is holomorphic in the open strip (`LGT.differentiableOn_latticeSum`).

If the quotients of two such sums are numbers `ε_i(k)` at the momenta `k` of the tori, and the
denominators are bounded from below, then `ε_i` converges, uniformly on these momenta, to one
function that is holomorphic in the open strip (`LGT.exists_dispersion_limit`). These momenta are
dense in the limit, so relations between the values at real momenta pass to the limit
(`LGT.exists_tendsto_of_uniform`).
-/

open Finset Filter Topology

noncomputable section

namespace LGT

/-- The norm `|z_1| + |z_2|` of a point of `ℤ²`. -/
def intNorm (z : Fin 2 → ℤ) : ℝ := |(z 0 : ℝ)| + |(z 1 : ℝ)|

theorem intNorm_nonneg (z : Fin 2 → ℤ) : 0 ≤ intNorm z := by
  rw [intNorm]
  positivity

/-- The exponential of the norm is summable. -/
theorem summable_exp_neg_intNorm {c : ℝ} (hc : 0 < c) :
    Summable fun z : Fin 2 → ℤ ↦ Real.exp (-(c * intNorm z)) := by
  have h1 : Summable fun n : ℤ ↦ Real.exp (-(c * |(n : ℝ)|)) := by
    have h2 : Summable fun n : ℕ ↦ Real.exp (-(c * (n : ℝ))) := by
      have h3 := Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hc)
      exact h3.congr fun n ↦ by congr 1; ring
    refine Summable.of_nat_of_neg ?_ ?_
    · exact h2.congr fun n ↦ by simp
    · exact h2.congr fun n ↦ by simp
  have h2 := h1.mul_of_nonneg h1 (fun n ↦ (Real.exp_pos _).le) fun n ↦ (Real.exp_pos _).le
  refine ((finTwoArrowEquiv ℤ).summable_iff.2 h2).congr fun z ↦ ?_
  change Real.exp (-(c * |((z 0 : ℤ) : ℝ)|)) * Real.exp (-(c * |((z 1 : ℤ) : ℝ)|)) = _
  rw [← Real.exp_add, intNorm]
  congr 1
  ring

/-- The scalar product `k · z`. -/
def intPairing (k : Fin 2 → ℂ) (z : Fin 2 → ℤ) : ℂ := k 0 * z 0 + k 1 * z 1

theorem norm_exp_intPairing_le {k : Fin 2 → ℂ} {r : ℝ} (hk : ∑ μ, |(k μ).im| ≤ r)
    (z : Fin 2 → ℤ) : ‖Complex.exp (Complex.I * intPairing k z)‖ ≤ Real.exp (r * intNorm z) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  rw [Fin.sum_univ_two] at hk
  have h1 : (Complex.I * intPairing k z).re = -((k 0).im * z 0 + (k 1).im * z 1) := by
    simp [intPairing, Complex.mul_im]
  have h2 : ∀ x y : ℝ, -(x * y) ≤ |x| * |y| := fun x y ↦ by
    rw [← abs_mul]
    exact neg_le_abs _
  rw [h1, intNorm]
  have h3 := h2 (k 0).im (z 0)
  have h4 := h2 (k 1).im (z 1)
  nlinarith [abs_nonneg (k 0).im, abs_nonneg (k 1).im, abs_nonneg (z 0 : ℝ), abs_nonneg (z 1 : ℝ)]

/-- **The Fourier series on `ℤ²`.** -/
def latticeSum (s : (Fin 2 → ℤ) → ℂ) (k : Fin 2 → ℂ) : ℂ :=
  ∑' z, Complex.exp (Complex.I * intPairing k z) * s z

/-- The representative with the smallest absolute values of a point of the torus. -/
def minRep {P : ℕ} (w : Fin 2 → ZMod P) : Fin 2 → ℤ := fun j ↦ (w j).valMinAbs

/-- **The Fourier sum on the torus.** -/
def torusSum {P : ℕ} [NeZero P] (s : (Fin 2 → ℤ) → ℂ) (k : Fin 2 → ℂ) : ℂ :=
  ∑ w : Fin 2 → ZMod P, Complex.exp (Complex.I * momentumPairing k w) * s (minRep w)

theorem minRep_injective {P : ℕ} : Function.Injective (minRep (P := P)) := fun _ _ h ↦
  funext fun j ↦ ZMod.injective_valMinAbs (congrFun h j)

/-- Every point of `ℤ²` is a representative for all large tori. -/
theorem eventually_mem_range_minRep {I : Type*} {l : Filter I} {P : I → ℕ} (hP : Tendsto P l atTop)
    (z : Fin 2 → ℤ) : ∀ᶠ i in l, z ∈ Set.range (minRep (P := P i)) := by
  filter_upwards [hP.eventually_ge_atTop (2 * ((z 0).natAbs + (z 1).natAbs) + 1)] with i hi
  have : NeZero (P i) := ⟨by omega⟩
  refine ⟨fun j ↦ (z j : ZMod (P i)), funext fun j ↦ ?_⟩
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
  have h1 : (z j).natAbs ≤ (z 0).natAbs + (z 1).natAbs := by
    fin_cases j
    exacts [Nat.le_add_right _ _, Nat.le_add_left _ _]
  constructor <;> omega

section Limit

variable {I : Type*} {l : Filter I} {P : I → ℕ} [∀ i, NeZero (P i)] {s : I → (Fin 2 → ℤ) → ℂ}
  {s₀ : (Fin 2 → ℤ) → ℂ} {C : ℝ}

omit [∀ i, NeZero (P i)] in
/-- The bound passes to the limit. -/
theorem norm_le_of_tendsto_decay [l.NeBot] (hP : Tendsto P l atTop)
    (hs : ∀ i (w : Fin 2 → ZMod (P i)),
      ‖s i (minRep w)‖ ≤ C * Real.exp (-(1 / 8 * intNorm (minRep w))))
    (hlim : ∀ z, Tendsto (fun i ↦ s i z) l (𝓝 (s₀ z))) (z : Fin 2 → ℤ) :
    ‖s₀ z‖ ≤ C * Real.exp (-(1 / 8 * intNorm z)) := by
  refine le_of_tendsto (hlim z).norm ((eventually_mem_range_minRep hP z).mono ?_)
  rintro i ⟨w, rfl⟩
  exact hs i w

theorem summable_latticeSum (hs₀ : ∀ z, ‖s₀ z‖ ≤ C * Real.exp (-(1 / 8 * intNorm z)))
    {k : Fin 2 → ℂ} (hk : ∑ μ, |(k μ).im| ≤ 1 / 16) :
    Summable fun z ↦ Complex.exp (Complex.I * intPairing k z) * s₀ z := by
  refine Summable.of_norm_bounded ((summable_exp_neg_intNorm (by norm_num : (0 : ℝ) < 1 / 16)
    ).mul_left C) fun z ↦ ?_
  rw [norm_mul]
  refine (mul_le_mul (norm_exp_intPairing_le hk z) (hs₀ z) (norm_nonneg _)
    (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- **The Fourier sums on the tori converge uniformly on a strip.** -/
theorem eventually_norm_torusSum_sub_le [l.NeBot] (hP : Tendsto P l atTop)
    (hs : ∀ i (w : Fin 2 → ZMod (P i)),
      ‖s i (minRep w)‖ ≤ C * Real.exp (-(1 / 8 * intNorm (minRep w))))
    (hlim : ∀ z, Tendsto (fun i ↦ s i z) l (𝓝 (s₀ z))) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ k : Fin 2 → ℂ, ∑ μ, |(k μ).im| ≤ 1 / 16 →
      ‖torusSum (P := P i) (s i) k - latticeSum s₀ k‖ ≤ δ := by
  classical
  have hs₀ := norm_le_of_tendsto_decay hP hs hlim
  let u : I → (Fin 2 → ℤ) → ℂ := fun i ↦ (Set.range (minRep (P := P i))).indicator (s i)
  have hu : ∀ i z, ‖u i z‖ ≤ C * Real.exp (-(1 / 8 * intNorm z)) := fun i z ↦ by
    by_cases hz : z ∈ Set.range (minRep (P := P i))
    · obtain ⟨w, rfl⟩ := hz
      rw [show u i (minRep w) = s i (minRep w) from Set.indicator_of_mem (Set.mem_range_self w) _]
      exact hs i w
    · rw [show u i z = 0 from Set.indicator_of_notMem hz _, norm_zero]
      exact (norm_nonneg _).trans (hs₀ z)
  -- the error, without the momentum
  have hexp : ∀ z, Real.exp (1 / 16 * intNorm z) * (C * Real.exp (-(1 / 8 * intNorm z))) =
      C * Real.exp (-(1 / 16 * intNorm z)) := fun z ↦ by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hbd : ∀ i z, ‖Real.exp (1 / 16 * intNorm z) * ‖u i z - s₀ z‖‖ ≤
      2 * (C * Real.exp (-(1 / 16 * intNorm z))) := fun i z ↦ by
    rw [Real.norm_of_nonneg (by positivity), ← hexp]
    have h1 := (norm_sub_le (u i z) (s₀ z)).trans (add_le_add (hu i z) (hs₀ z))
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 16 * intNorm z)).le
    linarith
  have hsum := ((summable_exp_neg_intNorm (by norm_num : (0 : ℝ) < 1 / 16)).mul_left C).mul_left 2
  have h0 : Tendsto (fun i ↦ ∑' z, Real.exp (1 / 16 * intNorm z) * ‖u i z - s₀ z‖) l (𝓝 0) := by
    have h1 := tendsto_tsum_of_dominated_convergence (𝓕 := l)
      (f := fun i z ↦ Real.exp (1 / 16 * intNorm z) * ‖u i z - s₀ z‖) (g := fun _ ↦ (0 : ℝ)) hsum
      (fun z ↦ ?_) (.of_forall hbd)
    · simpa using h1
    · have h2 : Tendsto (fun i ↦ u i z) l (𝓝 (s₀ z)) :=
        (hlim z).congr' ((eventually_mem_range_minRep hP z).mono fun i hi ↦
          (Set.indicator_of_mem hi _).symm)
      have h3 := ((h2.sub_const (s₀ z)).norm).const_mul (Real.exp (1 / 16 * intNorm z))
      simpa using h3
  filter_upwards [h0.eventually_le_const hδ] with i hi k hk
  refine le_trans ?_ hi
  have h1 : torusSum (P := P i) (s i) k =
      ∑' z, Complex.exp (Complex.I * intPairing k z) * u i z := by
    have h2 : Function.support (fun z ↦ Complex.exp (Complex.I * intPairing k z) * u i z) ⊆
        Set.range (minRep (P := P i)) := fun z hz ↦ by
      by_contra h
      refine hz ?_
      change _ * u i z = 0
      rw [show u i z = 0 from Set.indicator_of_notMem h _, mul_zero]
    rw [← minRep_injective.tsum_eq h2, tsum_fintype, torusSum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [show u i (minRep w) = s i (minRep w) from Set.indicator_of_mem (Set.mem_range_self w) _]
    congr 3
    rw [momentumPairing, Fin.sum_univ_two]
    rfl
  have h3 := summable_latticeSum (hu i) hk
  have h4 := summable_latticeSum hs₀ hk
  rw [h1, latticeSum, ← h3.tsum_sub h4]
  have h5 : Summable fun z ↦ Real.exp (1 / 16 * intNorm z) * ‖u i z - s₀ z‖ :=
    Summable.of_norm_bounded hsum (hbd i)
  refine tsum_of_norm_bounded h5.hasSum fun z ↦ ?_
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_exp_intPairing_le hk z) (norm_nonneg _)

end Limit

/-- The scalar product `k ↦ k · z` as a continuous linear map. -/
def intPairingCLM (z : Fin 2 → ℤ) : (Fin 2 → ℂ) →L[ℂ] ℂ :=
  (z 0 : ℂ) • ContinuousLinearMap.proj 0 + (z 1 : ℂ) • ContinuousLinearMap.proj 1

theorem intPairingCLM_apply (z : Fin 2 → ℤ) (k : Fin 2 → ℂ) :
    intPairingCLM z k = intPairing k z := by
  simp [intPairingCLM, intPairing, mul_comm]

theorem norm_intPairingCLM_le (z : Fin 2 → ℤ) : ‖intPairingCLM z‖ ≤ intNorm z := by
  refine ContinuousLinearMap.opNorm_le_bound _ (intNorm_nonneg z) fun k ↦ ?_
  rw [intPairingCLM_apply, intPairing, intNorm, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, mul_comm, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm k 0) (abs_nonneg _)
  · rw [norm_mul, mul_comm, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm k 1) (abs_nonneg _)

/-- The open strip around the real momenta. -/
def momentumStrip (r : ℝ) : Set (Fin 2 → ℂ) := {k | ∑ μ, |(k μ).im| < r}

theorem isOpen_momentumStrip (r : ℝ) : IsOpen (momentumStrip r) :=
  isOpen_lt (by fun_prop) continuous_const

theorem convex_momentumStrip (r : ℝ) : Convex ℝ (momentumStrip r) := by
  intro x hx y hy a b ha hb hab
  simp only [momentumStrip, Set.mem_ofPred_eq, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
    Complex.add_im, Complex.smul_im, smul_eq_mul] at hx hy ⊢
  have h1 : ∀ u v : ℝ, |a * u + b * v| ≤ a * |u| + b * |v| := fun u v ↦ by
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 := h1 (x 0).im (y 0).im
  have h3 := h1 (x 1).im (y 1).im
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    linarith
  · have h4 := mul_lt_mul_of_pos_left hx ha'
    have h5 := mul_le_mul_of_nonneg_left hy.le hb
    have h6 : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
    linarith

/-- **The Fourier series of numbers with exponential decay is holomorphic in a strip.** -/
theorem differentiableOn_latticeSum {s₀ : (Fin 2 → ℤ) → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hs₀ : ∀ z, ‖s₀ z‖ ≤ C * Real.exp (-(1 / 8 * intNorm z))) :
    DifferentiableOn ℂ (latticeSum s₀) (momentumStrip (1 / 16)) := by
  intro k hk
  have h0 : (0 : Fin 2 → ℂ) ∈ momentumStrip (1 / 16) := by
    simp [momentumStrip]
  have hu := ((summable_exp_neg_intNorm (by norm_num : (0 : ℝ) < 1 / 32)).mul_left (C * 32))
  have hf : ∀ (z : Fin 2 → ℤ) (k : Fin 2 → ℂ), k ∈ momentumStrip (1 / 16) →
      HasFDerivAt (fun k ↦ Complex.exp (Complex.I * intPairing k z) * s₀ z)
        ((s₀ z * (Complex.exp (Complex.I * intPairing k z) * Complex.I)) • intPairingCLM z) k := by
    intro z k _
    have h1 : HasFDerivAt (fun k ↦ intPairing k z) (intPairingCLM z) k := by
      rw [show (fun k ↦ intPairing k z) = intPairingCLM z from
        funext fun k ↦ (intPairingCLM_apply z k).symm]
      exact (intPairingCLM z).hasFDerivAt
    refine ((h1.const_mul Complex.I).cexp.mul_const (s₀ z)).congr_fderiv ?_
    simp only [smul_smul]
  have hf' : ∀ (z : Fin 2 → ℤ) (k : Fin 2 → ℂ), k ∈ momentumStrip (1 / 16) →
      ‖(s₀ z * (Complex.exp (Complex.I * intPairing k z) * Complex.I)) • intPairingCLM z‖ ≤
        C * 32 * Real.exp (-(1 / 32 * intNorm z)) := by
    intro z k hk
    have h1 := norm_exp_intPairing_le (le_of_lt hk) z
    have h2 : intNorm z ≤ 32 * Real.exp (1 / 32 * intNorm z) := by
      have := Real.add_one_le_exp (1 / 32 * intNorm z)
      linarith
    rw [norm_smul, norm_mul, norm_mul, Complex.norm_I, mul_one]
    calc ‖s₀ z‖ * ‖Complex.exp (Complex.I * intPairing k z)‖ * ‖intPairingCLM z‖
        ≤ C * Real.exp (-(1 / 8 * intNorm z)) * Real.exp (1 / 16 * intNorm z) *
          (32 * Real.exp (1 / 32 * intNorm z)) := by
          refine mul_le_mul (mul_le_mul (hs₀ z) h1 (norm_nonneg _) (by positivity))
            ((norm_intPairingCLM_le z).trans h2) (norm_nonneg _) (by positivity)
      _ = C * 32 * (Real.exp (-(1 / 8 * intNorm z)) * Real.exp (1 / 16 * intNorm z) *
          Real.exp (1 / 32 * intNorm z)) := by ring
      _ = _ := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
  exact (hasFDerivAt_tsum_of_isPreconnected hu (isOpen_momentumStrip _)
    (convex_momentumStrip _).isPreconnected hf hf' h0
    (summable_latticeSum hs₀ (le_of_lt h0)) hk).differentiableAt.differentiableWithinAt

/-- The Fourier series has the periods `2 π`. -/
theorem latticeSum_add_two_pi (s : (Fin 2 → ℤ) → ℂ) (k : Fin 2 → ℂ) (n : Fin 2 → ℤ) :
    latticeSum s (fun μ ↦ k μ + 2 * Real.pi * n μ) = latticeSum s k := by
  refine tsum_congr fun z ↦ ?_
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n 0 * z 0 + n 1 * z 1, ?_⟩
  simp only [intPairing]
  push_cast
  ring

/-- The momentum `k` belongs to the torus of period `P`: `e^{i k_μ}` is the value of a character of
the torus at the unit vector of the direction `μ`. -/
def IsTorusMomentum (P : ℕ) (k : Fin 2 → ℂ) : Prop :=
  ∃ χ : AddChar (Fin 2 → ZMod P) ℂ, ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)

theorem isTorusMomentum_zero (P : ℕ) : IsTorusMomentum P 0 := ⟨1, fun μ ↦ by simp⟩

/-- The momenta of the torus are dense, with distances of at most `2 π / P`. -/
theorem exists_isTorusMomentum_near (P : ℕ) [NeZero P] (k : Fin 2 → ℝ) :
    ∃ k' : Fin 2 → ℝ, IsTorusMomentum P (fun μ ↦ k' μ) ∧
      ∀ μ, |k' μ - k μ| ≤ 2 * Real.pi / P := by
  classical
  have hP : (0 : ℝ) < P := Nat.cast_pos.2 (NeZero.pos P)
  let n : Fin 2 → ℤ := fun μ ↦ ⌊k μ * P / (2 * Real.pi)⌋
  let φ : (Fin 2 → ZMod P) →+ ZMod P :=
    { toFun := fun z ↦ ∑ μ, n μ * z μ
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib, mul_add] }
  refine ⟨fun μ ↦ 2 * Real.pi * n μ / P, ⟨(ZMod.stdAddChar (N := P)).compAddMonoidHom φ,
    fun μ ↦ ?_⟩, fun μ ↦ ?_⟩
  · have h1 : φ (Pi.single μ 1) = ((n μ : ℤ) : ZMod P) := by
      change ∑ ν, (n ν : ZMod P) * (Pi.single μ 1 : Fin 2 → ZMod P) ν = _
      rw [Finset.sum_eq_single μ]
      · simp
      · intro ν _ hν
        simp [Pi.single_eq_of_ne hν]
      · simp
    rw [AddChar.compAddMonoidHom_apply, h1, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  · have h1 := Int.floor_le (k μ * P / (2 * Real.pi))
    have h2 := (Int.lt_floor_add_one (k μ * P / (2 * Real.pi))).le
    have h3 : 2 * Real.pi * n μ / P - k μ =
        2 * Real.pi / P * (n μ - k μ * P / (2 * Real.pi)) := by
      field_simp
    rw [h3, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨?_, ?_⟩)
    · change _ ≤ (⌊_⌋ : ℝ) - _
      linarith
    · change (⌊_⌋ : ℝ) - _ ≤ _
      linarith

/-- Every real momentum is a limit of momenta of the tori. -/
theorem exists_tendsto_isTorusMomentum {I : Type*} {l : Filter I} {P : I → ℕ} [∀ i, NeZero (P i)]
    (hP : Tendsto P l atTop) (k : Fin 2 → ℝ) : ∃ k' : I → Fin 2 → ℝ,
      (∀ i, IsTorusMomentum (P i) (fun μ ↦ k' i μ)) ∧ Tendsto k' l (𝓝 k) := by
  choose k' h1 h2 using fun i ↦ exists_isTorusMomentum_near (P i) k
  refine ⟨k', h1, tendsto_pi_nhds.2 fun μ ↦ ?_⟩
  have h3 : Tendsto (fun i ↦ 2 * Real.pi / (P i : ℝ)) l (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hP).const_div_atTop _
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun i ↦ ?_) h3)
  exact h2 i μ

section Distance

variable {P : ℕ} [NeZero P] [Fact (1 < P)]

theorem intNorm_minRep_le (w : Fin 2 → ZMod P) :
    intNorm (minRep w) ≤ 2 * (hypercubicNeighbours P 2).dist w 0 := by
  have h1 : ∀ μ, |((minRep w μ : ℤ) : ℝ)| ≤ (hypercubicNeighbours P 2).dist w 0 := fun μ ↦ by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast abs_valMinAbs_le_dist w μ
  have h2 := h1 0
  have h3 := h1 1
  rw [intNorm]
  linarith

theorem exp_neg_dist_le (w : Fin 2 → ZMod P) :
    Real.exp (-(1 / 4 * (hypercubicNeighbours P 2).dist w 0)) ≤
      Real.exp (-(1 / 8 * intNorm (minRep w))) :=
  Real.exp_le_exp.2 (by linarith [intNorm_minRep_le w])

/-- Fourier sums of numbers that decay with the distance on the torus. -/
theorem norm_sum_exp_mul_le {u : (Fin 2 → ZMod P) → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ w, ‖u w‖ ≤ C * Real.exp (-(1 / 4 * (hypercubicNeighbours P 2).dist w 0)))
    {k : Fin 2 → ℂ} (hk : ∑ μ, |(k μ).im| ≤ 1 / 16) :
    ‖∑ w, Complex.exp (Complex.I * momentumPairing k w) * u w‖ ≤ C * distanceSum 2 (1 / 8) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun w _ ↦ ?_).trans
    ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left
      (sum_exp_neg_dist_le (by norm_num : (0 : ℝ) < 1 / 8) 0) hC)))
  have h1 : momentumPairing k w = intPairing k (minRep w) := by
    rw [momentumPairing, Fin.sum_univ_two]
    rfl
  rw [norm_mul, h1]
  refine (mul_le_mul (norm_exp_intPairing_le hk _) (hu w) (norm_nonneg _)
    (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add, SimpleGraph.dist_comm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  have h2 := intNorm_minRep_le w
  rw [SimpleGraph.dist_comm] at h2
  linarith

/-- The Fourier sum of numbers that are close to a multiple of the delta function. -/
theorem norm_torusSum_sub_le {f : (Fin 2 → ℤ) → ℂ} {e : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ w : Fin 2 → ZMod P, ‖f (minRep w) - if w = 0 then e else 0‖ ≤
      C * Real.exp (-(1 / 4 * (hypercubicNeighbours P 2).dist w 0)))
    {k : Fin 2 → ℂ} (hk : ∑ μ, |(k μ).im| ≤ 1 / 16) :
    ‖torusSum (P := P) f k - e‖ ≤ C * distanceSum 2 (1 / 8) := by
  have h1 : torusSum (P := P) f k - e = ∑ w : Fin 2 → ZMod P,
      Complex.exp (Complex.I * momentumPairing k w) *
        (f (minRep w) - if w = 0 then e else 0) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, torusSum]
    congr 1
    rw [Finset.sum_eq_single 0]
    · simp [momentumPairing]
    · intro w _ hw
      rw [ite_eq_right hw, mul_zero]
    · simp
  rw [h1]
  exact norm_sum_exp_mul_le hC hf hk

/-- **The bounds for the Fourier sums of two families of vectors** on the torus: `g_x` with almost
orthogonal members and `y_x` with small matrix elements. -/
theorem torusSum_inner_bounds {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {g y : (Fin 2 → ZMod P) → H} {p : (Fin 2 → ℤ) → Fin 2 → ZMod P}
    (hp : ∀ w, p (minRep w) = w + p 0) {ζ : ℂ} {η K : ℝ} (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hζ : 1 / 2 ≤ ‖ζ‖) (hg : ∀ x, ‖g x‖ ≤ 2) (hηN : η * distanceSum 2 (1 / 8) ≤ 1 / 8)
    (h1 : ∀ x x', ‖inner ℂ (g x) (g x') - if x = x' then ((‖ζ‖ ^ 2 : ℝ) : ℂ) else 0‖ ≤
      η * Real.exp (-(1 / 4 * (hypercubicNeighbours P 2).dist x x')))
    (h2 : ∀ x x', ‖inner ℂ (g x) (y x')‖ ≤
      K * Real.exp (-(1 / 4 * (hypercubicNeighbours P 2).dist x x'))) :
    (∀ w : Fin 2 → ZMod P, ‖inner ℂ (g (p 0)) (g (p (minRep w)))‖ ≤
      (4 + η + K) * Real.exp (-(1 / 8 * intNorm (minRep w)))) ∧
    (∀ w : Fin 2 → ZMod P, ‖inner ℂ (g (p 0)) (y (p (minRep w)))‖ ≤
      (4 + η + K) * Real.exp (-(1 / 8 * intNorm (minRep w)))) ∧
    (∀ k : Fin 2 → ℂ, ∑ μ, |(k μ).im| ≤ 1 / 16 →
      1 / 8 ≤ ‖torusSum (P := P) (fun z ↦ inner ℂ (g (p 0)) (g (p z))) k‖) ∧
    ∀ k : Fin 2 → ℂ, ∑ μ, |(k μ).im| ≤ 1 / 16 →
      ‖torusSum (P := P) (fun z ↦ inner ℂ (g (p 0)) (y (p z))) k‖ ≤
        K * distanceSum 2 (1 / 8) := by
  have hd : ∀ w, (hypercubicNeighbours P 2).dist (p 0) (w + p 0) =
      (hypercubicNeighbours P 2).dist w 0 := fun w ↦ by
    have h := dist_hypercubicNeighbours_add 0 w (p 0)
    rw [zero_add] at h
    rw [h, SimpleGraph.dist_comm]
  have h3 : ∀ w : Fin 2 → ZMod P, ‖inner ℂ (g (p 0)) (g (p (minRep w))) -
      if w = 0 then ((‖ζ‖ ^ 2 : ℝ) : ℂ) else 0‖ ≤
        η * Real.exp (-(1 / 4 * (hypercubicNeighbours P 2).dist w 0)) := fun w ↦ by
    have h := h1 (p 0) (w + p 0)
    rw [hd] at h
    rw [hp]
    have h4 : (p 0 = w + p 0) ↔ w = 0 := by rw [eq_comm, add_eq_right]
    simpa only [h4] using h
  have h4 : ∀ w : Fin 2 → ZMod P, ‖inner ℂ (g (p 0)) (y (p (minRep w))) -
      if w = 0 then (0 : ℂ) else 0‖ ≤
        K * Real.exp (-(1 / 4 * (hypercubicNeighbours P 2).dist w 0)) := fun w ↦ by
    have h := h2 (p 0) (w + p 0)
    rw [hd] at h
    rw [hp, ite_self, sub_zero]
    exact h
  refine ⟨fun w ↦ ?_, fun w ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · by_cases hw : w = 0
    · subst hw
      have h5 : intNorm (minRep (0 : Fin 2 → ZMod P)) = 0 := by simp [intNorm, minRep]
      rw [h5, mul_zero, neg_zero, Real.exp_zero, mul_one]
      refine (norm_inner_le_norm _ _).trans
        ((mul_le_mul (hg _) (hg _) (norm_nonneg _) zero_le_two).trans (by linarith))
    · have h5 := h3 w
      rw [ite_eq_right hw, sub_zero] at h5
      exact h5.trans (mul_le_mul (by linarith) (exp_neg_dist_le w) (Real.exp_pos _).le
        (by linarith))
  · have h5 := h4 w
    rw [ite_self, sub_zero] at h5
    exact h5.trans (mul_le_mul (by linarith) (exp_neg_dist_le w) (Real.exp_pos _).le
      (by linarith))
  · have h5 := norm_torusSum_sub_le (P := P) (f := fun z ↦ inner ℂ (g (p 0)) (g (p z))) hη h3 hk
    have h6 := norm_le_norm_add_norm_sub'
      ((‖ζ‖ ^ 2 : ℝ) : ℂ) (torusSum (P := P) (fun z ↦ inner ℂ (g (p 0)) (g (p z))) k)
    rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h6
    nlinarith
  · have h5 := norm_torusSum_sub_le (P := P) (f := fun z ↦ inner ℂ (g (p 0)) (y (p z))) hK h4 hk
    rwa [sub_zero] at h5

end Distance

section Quotient

variable {I : Type*} {l : Filter I} {P : I → ℕ} [∀ i, NeZero (P i)] {s h : I → (Fin 2 → ℤ) → ℂ}
  {s₀ h₀ : (Fin 2 → ℤ) → ℂ} {C M : ℝ} {ε : I → (Fin 2 → ℂ) → ℂ}

/-- **The quotients of the Fourier sums converge uniformly on the momenta of the tori** to a
holomorphic function on the strip. -/
theorem exists_dispersion_limit [l.NeBot] (hP : Tendsto P l atTop) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hs : ∀ i (w : Fin 2 → ZMod (P i)),
      ‖s i (minRep w)‖ ≤ C * Real.exp (-(1 / 8 * intNorm (minRep w))))
    (hh : ∀ i (w : Fin 2 → ZMod (P i)),
      ‖h i (minRep w)‖ ≤ C * Real.exp (-(1 / 8 * intNorm (minRep w))))
    (hs₀ : ∀ z, Tendsto (fun i ↦ s i z) l (𝓝 (s₀ z)))
    (hh₀ : ∀ z, Tendsto (fun i ↦ h i z) l (𝓝 (h₀ z)))
    (hlow : ∀ i k, ∑ μ, |(k μ).im| ≤ 1 / 16 → 1 / 8 ≤ ‖torusSum (P := P i) (s i) k‖)
    (hup : ∀ i k, ∑ μ, |(k μ).im| ≤ 1 / 16 → ‖torusSum (P := P i) (h i) k‖ ≤ M)
    (hε : ∀ i k, IsTorusMomentum (P i) k →
      torusSum (P := P i) (h i) k = ε i k * torusSum (P := P i) (s i) k) :
    ∃ F : (Fin 2 → ℂ) → ℂ, DifferentiableOn ℂ F (momentumStrip (1 / 16)) ∧
      (∀ k (n : Fin 2 → ℤ), F (fun μ ↦ k μ + 2 * Real.pi * n μ) = F k) ∧
      (∀ k ∈ momentumStrip (1 / 16), ‖F k‖ ≤ 8 * M) ∧
      ∀ δ > 0, ∀ᶠ i in l, ∀ k ∈ momentumStrip (1 / 16), IsTorusMomentum (P i) k →
        ‖ε i k - F k‖ ≤ δ := by
  have us := fun (δ : ℝ) (hδ : 0 < δ) ↦ eventually_norm_torusSum_sub_le hP hs hs₀ hδ
  have uh := fun (δ : ℝ) (hδ : 0 < δ) ↦ eventually_norm_torusSum_sub_le hP hh hh₀ hδ
  have hlow₀ : ∀ k ∈ momentumStrip (1 / 16), 1 / 8 ≤ ‖latticeSum s₀ k‖ := fun k hk ↦ by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨i, hi⟩ := (us δ hδ).exists
    have h1 := norm_le_norm_add_norm_sub (latticeSum s₀ k) (torusSum (P := P i) (s i) k)
    have h2 := hi k (le_of_lt hk)
    have h3 := hlow i k (le_of_lt hk)
    rw [norm_sub_rev] at h1
    linarith
  have hup₀ : ∀ k ∈ momentumStrip (1 / 16), ‖latticeSum h₀ k‖ ≤ M := fun k hk ↦ by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨i, hi⟩ := (uh δ hδ).exists
    have h1 := norm_le_norm_add_norm_sub' (latticeSum h₀ k) (torusSum (P := P i) (h i) k)
    have h2 := hi k (le_of_lt hk)
    have h3 := hup i k (le_of_lt hk)
    rw [norm_sub_rev] at h1
    linarith
  refine ⟨fun k ↦ latticeSum h₀ k / latticeSum s₀ k, ?_, fun k n ↦ ?_, fun k hk ↦ ?_,
    fun δ hδ ↦ ?_⟩
  · simp only [div_eq_mul_inv]
    refine (differentiableOn_latticeSum hC (norm_le_of_tendsto_decay hP hh hh₀)).fun_mul
      ((differentiableOn_latticeSum hC (norm_le_of_tendsto_decay hP hs hs₀)).fun_inv
        fun k hk h0 ↦ ?_)
    have h1 := hlow₀ k hk
    rw [h0, norm_zero] at h1
    norm_num at h1
  · dsimp only
    rw [latticeSum_add_two_pi, latticeSum_add_two_pi]
  · have h1 := hlow₀ k hk
    rw [norm_div, div_le_iff₀ (by linarith)]
    nlinarith [hup₀ k hk]
  · have hδ' : 0 < δ / (8 * (8 * M + 1)) := by positivity
    filter_upwards [us _ hδ', uh _ hδ'] with i h1 h2 k hk hk'
    have h3 := h1 k (le_of_lt hk)
    have h4 := h2 k (le_of_lt hk)
    have h5 := hlow i k (le_of_lt hk)
    have h6 := hup i k (le_of_lt hk)
    have h7 := hlow₀ k hk
    rw [hε i k hk'] at h4 h6
    generalize torusSum (P := P i) (s i) k = a at *
    generalize latticeSum s₀ k = a₀ at *
    generalize latticeSum h₀ k = b₀ at *
    generalize ε i k = x at *
    have h8 : ‖x‖ ≤ 8 * M := by
      rw [norm_mul] at h6
      nlinarith [norm_nonneg x]
    have h9 : a₀ ≠ 0 := by
      rintro rfl
      rw [norm_zero] at h7
      norm_num at h7
    have h10 : x - b₀ / a₀ = ((x * a - b₀) - x * (a - a₀)) / a₀ := by
      field_simp
      ring
    rw [h10, norm_div, div_le_iff₀ (by linarith)]
    have h11 := norm_sub_le (x * a - b₀) (x * (a - a₀))
    rw [norm_mul x (a - a₀)] at h11
    have h12 := mul_le_mul h8 h3 (norm_nonneg _) (by positivity)
    have h13 : (8 * M + 1) * (δ / (8 * (8 * M + 1))) = δ * (1 / 8) := by
      field_simp
    have h14 := mul_le_mul_of_nonneg_left h7 hδ.le
    linarith

theorem ofReal_mem_momentumStrip (k : Fin 2 → ℝ) :
    (fun μ ↦ (k μ : ℂ)) ∈ momentumStrip (1 / 16) := by
  simp [momentumStrip]

/-- The limit at a real momentum is the limit of the values at momenta of the tori. -/
theorem exists_tendsto_of_uniform (hP : Tendsto P l atTop) {F : (Fin 2 → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (momentumStrip (1 / 16)))
    (hε : ∀ δ > 0, ∀ᶠ i in l, ∀ k ∈ momentumStrip (1 / 16), IsTorusMomentum (P i) k →
      ‖ε i k - F k‖ ≤ δ) (k : Fin 2 → ℝ) :
    ∃ k' : I → Fin 2 → ℝ, (∀ i, IsTorusMomentum (P i) (fun μ ↦ k' i μ)) ∧ Tendsto k' l (𝓝 k) ∧
      Tendsto (fun i ↦ ε i fun μ ↦ k' i μ) l (𝓝 (F fun μ ↦ k μ)) := by
  obtain ⟨k', h1, h2⟩ := exists_tendsto_isTorusMomentum hP k
  refine ⟨k', h1, h2, ?_⟩
  have h3 : Continuous fun (k : Fin 2 → ℝ) (μ : Fin 2) ↦ (k μ : ℂ) := by fun_prop
  have h4 : Tendsto (fun i ↦ F fun μ ↦ k' i μ) l (𝓝 (F fun μ ↦ k μ)) :=
    ((hF.continuousOn.continuousAt ((isOpen_momentumStrip _).mem_nhds
      (ofReal_mem_momentumStrip k))).tendsto).comp ((h3.tendsto k).comp h2)
  have h5 : Tendsto (fun i ↦ (ε i fun μ ↦ k' i μ) - F fun μ ↦ k' i μ) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
    filter_upwards [hε (δ / 2) (by positivity)] with i hi
    rw [dist_zero_right]
    exact (hi _ (ofReal_mem_momentumStrip _) (h1 i)).trans_lt (by linarith)
  simpa using h5.add h4

end Quotient

end LGT

end
