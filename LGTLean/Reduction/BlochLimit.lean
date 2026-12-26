/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochNearest
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Fourier sums on larger and larger tori

Let `s_i(z)`, `z ∈ ℤ^D`, be numbers with `|s_i(z)| ≤ C e^{-|z| / 8}`, `|z| = max_μ |z_μ|`,
that converge to `s(z)` for every `z`, and let `P_i → ∞`. Then the sums `∑_z e^{i k · z} s_i(z)`
over the representatives of the torus of period `P_i` with the smallest absolute values converge to
`∑_{z ∈ ℤ^D} e^{i k · z} s(z)`, uniformly on the strip `∑_μ |Im k_μ| ≤ 1 / 16`
(`LGT.eventually_norm_torusSum_sub_le`). The limit is holomorphic in the open strip
(`LGT.differentiableOn_latticeSum`).

If the quotients of two such sums are numbers `ε_i(k)` at the momenta `k` of the tori, and the
denominators are bounded from below, then `ε_i` converges, uniformly on these momenta, to one
function that is holomorphic in the open strip (`LGT.exists_dispersion_limit`). These momenta are
dense in the limit, so relations between the values at real momenta pass to the limit
(`LGT.exists_tendsto_of_uniform`).
-/

open Finset Filter Topology

noncomputable section

namespace LGT

variable {D : ℕ}

/-- The norm `max_μ |z_μ|` of a point of `ℤ^D`. -/
def intNorm (z : Fin D → ℤ) : ℝ := ‖z‖

theorem intNorm_nonneg (z : Fin D → ℤ) : 0 ≤ intNorm z := norm_nonneg z

theorem abs_le_intNorm (z : Fin D → ℤ) (μ : Fin D) : |(z μ : ℝ)| ≤ intNorm z := by
  rw [← Int.norm_eq_abs]
  exact norm_le_pi_norm z μ

/-- A product of summable functions of the components is summable. -/
private theorem summable_prod_components {f : ℤ → ℝ} (h0 : ∀ n, 0 ≤ f n) (hf : Summable f) :
    ∀ D : ℕ, Summable fun z : Fin D → ℤ ↦ ∏ μ, f (z μ)
  | 0 => (hasSum_fintype _).summable
  | D + 1 => by
    refine ((Fin.consEquiv fun _ : Fin (D + 1) ↦ ℤ).summable_iff).1 ?_
    refine (hf.mul_of_nonneg (summable_prod_components h0 hf D) h0
      fun z ↦ Finset.prod_nonneg fun μ _ ↦ h0 _).congr fun z ↦ ?_
    rw [Function.comp_apply, Fin.prod_univ_succ]
    rfl

/-- The exponential of the norm is summable. -/
theorem summable_exp_neg_intNorm {c : ℝ} (hc : 0 < c) :
    Summable fun z : Fin D → ℤ ↦ Real.exp (-(c * intNorm z)) := by
  have h1 : ∀ {c : ℝ}, 0 < c → Summable fun n : ℤ ↦ Real.exp (-(c * |(n : ℝ)|)) := fun {c} hc ↦ by
    have h2 : Summable fun n : ℕ ↦ Real.exp (-(c * (n : ℝ))) := by
      have h3 := Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hc)
      exact h3.congr fun n ↦ by congr 1; ring
    refine Summable.of_nat_of_neg ?_ ?_
    · exact h2.congr fun n ↦ by simp
    · exact h2.congr fun n ↦ by simp
  have h2 := summable_prod_components (fun n ↦ (Real.exp_pos _).le)
    (h1 (div_pos hc (Nat.cast_add_one_pos D))) D
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun z ↦ ?_) h2
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.2 ?_
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_le_neg_iff]
  have h3 : ∑ μ, |(z μ : ℝ)| ≤ (D + 1) * intNorm z := by
    refine (Finset.sum_le_sum fun μ _ ↦ abs_le_intNorm z μ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith [intNorm_nonneg z]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- The scalar product `k · z`. -/
def intPairing (k : Fin D → ℂ) (z : Fin D → ℤ) : ℂ := ∑ μ, k μ * z μ

theorem norm_exp_intPairing_le {k : Fin D → ℂ} {r : ℝ} (hk : ∑ μ, |(k μ).im| ≤ r)
    (z : Fin D → ℤ) : ‖Complex.exp (Complex.I * intPairing k z)‖ ≤ Real.exp (r * intNorm z) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have h1 : (Complex.I * intPairing k z).re = -∑ μ, (k μ).im * z μ := by
    rw [Complex.I_mul_re, intPairing, Complex.im_sum]
    simp [Complex.mul_im]
  rw [h1]
  refine (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right hk (intNorm_nonneg z))))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun μ _ ↦ ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le_intNorm z μ) (abs_nonneg _)

/-- **The Fourier series on `ℤ^D`.** -/
def latticeSum (s : (Fin D → ℤ) → ℂ) (k : Fin D → ℂ) : ℂ :=
  ∑' z, Complex.exp (Complex.I * intPairing k z) * s z

/-- The representative with the smallest absolute values of a point of the torus. -/
def minRep {P : ℕ} (w : Fin D → ZMod P) : Fin D → ℤ := fun j ↦ (w j).valMinAbs

/-- **The Fourier sum on the torus.** -/
def torusSum {P : ℕ} [NeZero P] (s : (Fin D → ℤ) → ℂ) (k : Fin D → ℂ) : ℂ :=
  ∑ w : Fin D → ZMod P, Complex.exp (Complex.I * momentumPairing k w) * s (minRep w)

theorem minRep_injective {P : ℕ} : Function.Injective (minRep (P := P) (D := D)) := fun _ _ h ↦
  funext fun j ↦ ZMod.injective_valMinAbs (congrFun h j)

/-- Every point of `ℤ^D` is a representative for all large tori. -/
theorem eventually_mem_range_minRep {I : Type*} {l : Filter I} {P : I → ℕ} (hP : Tendsto P l atTop)
    (z : Fin D → ℤ) : ∀ᶠ i in l, z ∈ Set.range (minRep (P := P i)) := by
  filter_upwards [hP.eventually_ge_atTop (2 * (Finset.univ.sup fun j ↦ (z j).natAbs) + 1)]
    with i hi
  have : NeZero (P i) := ⟨by omega⟩
  refine ⟨fun j ↦ (z j : ZMod (P i)), funext fun j ↦ ?_⟩
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
  have h1 : (z j).natAbs ≤ Finset.univ.sup fun j ↦ (z j).natAbs :=
    Finset.le_sup (f := fun j ↦ (z j).natAbs) (Finset.mem_univ j)
  constructor <;> omega

section Limit

variable {I : Type*} {l : Filter I} {P : I → ℕ} [∀ i, NeZero (P i)] {s : I → (Fin D → ℤ) → ℂ}
  {s₀ : (Fin D → ℤ) → ℂ} {C : ℝ}

omit [∀ i, NeZero (P i)] in
/-- The bound passes to the limit. -/
theorem norm_le_of_tendsto_decay [l.NeBot] (hP : Tendsto P l atTop)
    (hs : ∀ i (w : Fin D → ZMod (P i)),
      ‖s i (minRep w)‖ ≤ C * Real.exp (-(1 / 8 * intNorm (minRep w))))
    (hlim : ∀ z, Tendsto (fun i ↦ s i z) l (𝓝 (s₀ z))) (z : Fin D → ℤ) :
    ‖s₀ z‖ ≤ C * Real.exp (-(1 / 8 * intNorm z)) := by
  refine le_of_tendsto (hlim z).norm ((eventually_mem_range_minRep hP z).mono ?_)
  rintro i ⟨w, rfl⟩
  exact hs i w

theorem summable_latticeSum (hs₀ : ∀ z, ‖s₀ z‖ ≤ C * Real.exp (-(1 / 8 * intNorm z)))
    {k : Fin D → ℂ} (hk : ∑ μ, |(k μ).im| ≤ 1 / 16) :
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
    (hs : ∀ i (w : Fin D → ZMod (P i)),
      ‖s i (minRep w)‖ ≤ C * Real.exp (-(1 / 8 * intNorm (minRep w))))
    (hlim : ∀ z, Tendsto (fun i ↦ s i z) l (𝓝 (s₀ z))) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ k : Fin D → ℂ, ∑ μ, |(k μ).im| ≤ 1 / 16 →
      ‖torusSum (P := P i) (s i) k - latticeSum s₀ k‖ ≤ δ := by
  classical
  have hs₀ := norm_le_of_tendsto_decay hP hs hlim
  let u : I → (Fin D → ℤ) → ℂ := fun i ↦ (Set.range (minRep (P := P i))).indicator (s i)
  have hu : ∀ i z, ‖u i z‖ ≤ C * Real.exp (-(1 / 8 * intNorm z)) := fun i z ↦ by
    by_cases hz : z ∈ Set.range (minRep (P := P i))
    · obtain ⟨w, rfl⟩ := hz
      rw [show u i (minRep w) = s i (minRep w) from Set.indicator_of_mem (Set.mem_range_self w) _]
      exact hs i w
    · rw [show u i z = 0 from Set.indicator_of_notMem hz _, norm_zero]
      exact (norm_nonneg _).trans (hs₀ z)
  -- the error, without the momentum
  have hexp : ∀ z : Fin D → ℤ,
      Real.exp (1 / 16 * intNorm z) * (C * Real.exp (-(1 / 8 * intNorm z))) =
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
  have hsum := ((summable_exp_neg_intNorm (D := D)
    (by norm_num : (0 : ℝ) < 1 / 16)).mul_left C).mul_left 2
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
def intPairingCLM (z : Fin D → ℤ) : (Fin D → ℂ) →L[ℂ] ℂ :=
  ∑ μ, (z μ : ℂ) • ContinuousLinearMap.proj μ

theorem intPairingCLM_apply (z : Fin D → ℤ) (k : Fin D → ℂ) :
    intPairingCLM z k = intPairing k z := by
  simp [intPairingCLM, intPairing, mul_comm]

theorem norm_intPairingCLM_le (z : Fin D → ℤ) : ‖intPairingCLM z‖ ≤ D * intNorm z := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg _) (intNorm_nonneg z))
    fun k ↦ ?_
  rw [intPairingCLM_apply, intPairing]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ intNorm z * ‖k‖)
    fun μ _ ↦ ?_).trans_eq ?_)
  · rw [norm_mul, mul_comm, Complex.norm_intCast]
    exact mul_le_mul (abs_le_intNorm z μ) (norm_le_pi_norm k μ) (norm_nonneg _) (intNorm_nonneg z)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- The open strip around the real momenta. -/
def momentumStrip (r : ℝ) : Set (Fin D → ℂ) := {k | ∑ μ, |(k μ).im| < r}

theorem isOpen_momentumStrip (r : ℝ) : IsOpen (momentumStrip (D := D) r) :=
  isOpen_lt (by fun_prop) continuous_const

theorem convex_momentumStrip (r : ℝ) : Convex ℝ (momentumStrip (D := D) r) := by
  have h1 : ConvexOn ℝ Set.univ fun k : Fin D → ℂ ↦ ∑ μ, |(k μ).im| := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
      Complex.add_im, Complex.smul_im]
    refine Finset.sum_le_sum fun μ _ ↦ (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  simpa [momentumStrip] using h1.convex_lt r

/-- **The Fourier series of numbers with exponential decay is holomorphic in a strip.** -/
theorem differentiableOn_latticeSum {s₀ : (Fin D → ℤ) → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hs₀ : ∀ z, ‖s₀ z‖ ≤ C * Real.exp (-(1 / 8 * intNorm z))) :
    DifferentiableOn ℂ (latticeSum s₀) (momentumStrip (1 / 16)) := by
  intro k hk
  have h0 : (0 : Fin D → ℂ) ∈ momentumStrip (1 / 16) := by
    simp [momentumStrip]
  have hu := ((summable_exp_neg_intNorm (D := D)
    (by norm_num : (0 : ℝ) < 1 / 32)).mul_left (C * (D * 32)))
  have hf : ∀ (z : Fin D → ℤ) (k : Fin D → ℂ), k ∈ momentumStrip (1 / 16) →
      HasFDerivAt (fun k ↦ Complex.exp (Complex.I * intPairing k z) * s₀ z)
        ((s₀ z * (Complex.exp (Complex.I * intPairing k z) * Complex.I)) • intPairingCLM z) k := by
    intro z k _
    have h1 : HasFDerivAt (fun k ↦ intPairing k z) (intPairingCLM z) k := by
      rw [show (fun k ↦ intPairing k z) = intPairingCLM z from
        funext fun k ↦ (intPairingCLM_apply z k).symm]
      exact (intPairingCLM z).hasFDerivAt
    refine ((h1.const_mul Complex.I).cexp.mul_const (s₀ z)).congr_fderiv ?_
    simp only [smul_smul]
  have hf' : ∀ (z : Fin D → ℤ) (k : Fin D → ℂ), k ∈ momentumStrip (1 / 16) →
      ‖(s₀ z * (Complex.exp (Complex.I * intPairing k z) * Complex.I)) • intPairingCLM z‖ ≤
        C * (D * 32) * Real.exp (-(1 / 32 * intNorm z)) := by
    intro z k hk
    have h1 := norm_exp_intPairing_le (le_of_lt hk) z
    have h2 : intNorm z ≤ 32 * Real.exp (1 / 32 * intNorm z) := by
      have := Real.add_one_le_exp (1 / 32 * intNorm z)
      linarith
    rw [norm_smul, norm_mul, norm_mul, Complex.norm_I, mul_one]
    calc ‖s₀ z‖ * ‖Complex.exp (Complex.I * intPairing k z)‖ * ‖intPairingCLM z‖
        ≤ C * Real.exp (-(1 / 8 * intNorm z)) * Real.exp (1 / 16 * intNorm z) *
          (D * (32 * Real.exp (1 / 32 * intNorm z))) := by
          refine mul_le_mul (mul_le_mul (hs₀ z) h1 (norm_nonneg _) (by positivity))
            ((norm_intPairingCLM_le z).trans (mul_le_mul_of_nonneg_left h2
              (Nat.cast_nonneg D))) (norm_nonneg _) (by positivity)
      _ = C * (D * 32) * (Real.exp (-(1 / 8 * intNorm z)) * Real.exp (1 / 16 * intNorm z) *
          Real.exp (1 / 32 * intNorm z)) := by ring
      _ = _ := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
  exact (hasFDerivAt_tsum_of_isPreconnected hu (isOpen_momentumStrip _)
    (convex_momentumStrip _).isPreconnected hf hf' h0
    (summable_latticeSum hs₀ (le_of_lt h0)) hk).differentiableAt.differentiableWithinAt

/-- The Fourier series has the periods `2 π`. -/
theorem latticeSum_add_two_pi (s : (Fin D → ℤ) → ℂ) (k : Fin D → ℂ) (n : Fin D → ℤ) :
    latticeSum s (fun μ ↦ k μ + 2 * Real.pi * n μ) = latticeSum s k := by
  refine tsum_congr fun z ↦ ?_
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ μ, n μ * z μ, ?_⟩
  simp only [intPairing]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun μ _ ↦ by ring

/-- The momentum `k` belongs to the torus of period `P`: `e^{i k_μ}` is the value of a character of
the torus at the unit vector of the direction `μ`. -/
def IsTorusMomentum (P : ℕ) (k : Fin D → ℂ) : Prop :=
  ∃ χ : AddChar (Fin D → ZMod P) ℂ, ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)

theorem isTorusMomentum_zero (P : ℕ) : IsTorusMomentum P (0 : Fin D → ℂ) := ⟨1, fun μ ↦ by simp⟩

/-- The momenta of the torus are dense, with distances of at most `2 π / P`. -/
theorem exists_isTorusMomentum_near (P : ℕ) [NeZero P] (k : Fin D → ℝ) :
    ∃ k' : Fin D → ℝ, IsTorusMomentum P (fun μ ↦ k' μ) ∧
      ∀ μ, |k' μ - k μ| ≤ 2 * Real.pi / P := by
  classical
  have hP : (0 : ℝ) < P := Nat.cast_pos.2 (NeZero.pos P)
  let n : Fin D → ℤ := fun μ ↦ ⌊k μ * P / (2 * Real.pi)⌋
  let φ : (Fin D → ZMod P) →+ ZMod P :=
    { toFun := fun z ↦ ∑ μ, n μ * z μ
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib, mul_add] }
  refine ⟨fun μ ↦ 2 * Real.pi * n μ / P, ⟨(ZMod.stdAddChar (N := P)).compAddMonoidHom φ,
    fun μ ↦ ?_⟩, fun μ ↦ ?_⟩
  · have h1 : φ (Pi.single μ 1) = ((n μ : ℤ) : ZMod P) := by
      change ∑ ν, (n ν : ZMod P) * (Pi.single μ 1 : Fin D → ZMod P) ν = _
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
    (hP : Tendsto P l atTop) (k : Fin D → ℝ) : ∃ k' : I → Fin D → ℝ,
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

theorem intNorm_minRep_le (w : Fin D → ZMod P) :
    intNorm (minRep w) ≤ (hypercubicNeighbours P D).dist w 0 := by
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun μ ↦ ?_
  rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast abs_valMinAbs_le_dist w μ

theorem exp_neg_dist_le (w : Fin D → ZMod P) :
    Real.exp (-(1 / 4 * (hypercubicNeighbours P D).dist w 0)) ≤
      Real.exp (-(1 / 8 * intNorm (minRep w))) :=
  Real.exp_le_exp.2 (by
    have h : (0 : ℝ) ≤ (hypercubicNeighbours P D).dist w 0 := Nat.cast_nonneg _
    linarith [intNorm_minRep_le w])

/-- Fourier sums of numbers that decay with the distance on the torus. -/
theorem norm_sum_exp_mul_le {u : (Fin D → ZMod P) → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ w, ‖u w‖ ≤ C * Real.exp (-(1 / 4 * (hypercubicNeighbours P D).dist w 0)))
    {k : Fin D → ℂ} (hk : ∑ μ, |(k μ).im| ≤ 1 / 16) :
    ‖∑ w, Complex.exp (Complex.I * momentumPairing k w) * u w‖ ≤ C * distanceSum D (1 / 8) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun w _ ↦ ?_).trans
    ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left
      (sum_exp_neg_dist_le (by norm_num : (0 : ℝ) < 1 / 8) 0) hC)))
  have h1 : momentumPairing k w = intPairing k (minRep w) := rfl
  rw [norm_mul, h1]
  refine (mul_le_mul (norm_exp_intPairing_le hk _) (hu w) (norm_nonneg _)
    (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add, SimpleGraph.dist_comm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  have h2 := intNorm_minRep_le w
  rw [SimpleGraph.dist_comm] at h2
  have h3 : (0 : ℝ) ≤ (hypercubicNeighbours P D).dist 0 w := Nat.cast_nonneg _
  linarith

/-- The Fourier sum of numbers that are close to a multiple of the delta function. -/
theorem norm_torusSum_sub_le {f : (Fin D → ℤ) → ℂ} {e : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ w : Fin D → ZMod P, ‖f (minRep w) - if w = 0 then e else 0‖ ≤
      C * Real.exp (-(1 / 4 * (hypercubicNeighbours P D).dist w 0)))
    {k : Fin D → ℂ} (hk : ∑ μ, |(k μ).im| ≤ 1 / 16) :
    ‖torusSum (P := P) f k - e‖ ≤ C * distanceSum D (1 / 8) := by
  have h1 : torusSum (P := P) f k - e = ∑ w : Fin D → ZMod P,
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
    {g y : (Fin D → ZMod P) → H} {p : (Fin D → ℤ) → Fin D → ZMod P}
    (hp : ∀ w, p (minRep w) = w + p 0) {ζ : ℂ} {η K : ℝ} (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hζ : 1 / 2 ≤ ‖ζ‖) (hg : ∀ x, ‖g x‖ ≤ 2) (hηN : η * distanceSum D (1 / 8) ≤ 1 / 8)
    (h1 : ∀ x x', ‖inner ℂ (g x) (g x') - if x = x' then ((‖ζ‖ ^ 2 : ℝ) : ℂ) else 0‖ ≤
      η * Real.exp (-(1 / 4 * (hypercubicNeighbours P D).dist x x')))
    (h2 : ∀ x x', ‖inner ℂ (g x) (y x')‖ ≤
      K * Real.exp (-(1 / 4 * (hypercubicNeighbours P D).dist x x'))) :
    (∀ w : Fin D → ZMod P, ‖inner ℂ (g (p 0)) (g (p (minRep w)))‖ ≤
      (4 + η + K) * Real.exp (-(1 / 8 * intNorm (minRep w)))) ∧
    (∀ w : Fin D → ZMod P, ‖inner ℂ (g (p 0)) (y (p (minRep w)))‖ ≤
      (4 + η + K) * Real.exp (-(1 / 8 * intNorm (minRep w)))) ∧
    (∀ k : Fin D → ℂ, ∑ μ, |(k μ).im| ≤ 1 / 16 →
      1 / 8 ≤ ‖torusSum (P := P) (fun z ↦ inner ℂ (g (p 0)) (g (p z))) k‖) ∧
    ∀ k : Fin D → ℂ, ∑ μ, |(k μ).im| ≤ 1 / 16 →
      ‖torusSum (P := P) (fun z ↦ inner ℂ (g (p 0)) (y (p z))) k‖ ≤
        K * distanceSum D (1 / 8) := by
  have hd : ∀ w, (hypercubicNeighbours P D).dist (p 0) (w + p 0) =
      (hypercubicNeighbours P D).dist w 0 := fun w ↦ by
    have h := dist_hypercubicNeighbours_add 0 w (p 0)
    rw [zero_add] at h
    rw [h, SimpleGraph.dist_comm]
  have h3 : ∀ w : Fin D → ZMod P, ‖inner ℂ (g (p 0)) (g (p (minRep w))) -
      if w = 0 then ((‖ζ‖ ^ 2 : ℝ) : ℂ) else 0‖ ≤
        η * Real.exp (-(1 / 4 * (hypercubicNeighbours P D).dist w 0)) := fun w ↦ by
    have h := h1 (p 0) (w + p 0)
    rw [hd] at h
    rw [hp]
    have h4 : (p 0 = w + p 0) ↔ w = 0 := by rw [eq_comm, add_eq_right]
    simpa only [h4] using h
  have h4 : ∀ w : Fin D → ZMod P, ‖inner ℂ (g (p 0)) (y (p (minRep w))) -
      if w = 0 then (0 : ℂ) else 0‖ ≤
        K * Real.exp (-(1 / 4 * (hypercubicNeighbours P D).dist w 0)) := fun w ↦ by
    have h := h2 (p 0) (w + p 0)
    rw [hd] at h
    rw [hp, ite_self, sub_zero]
    exact h
  refine ⟨fun w ↦ ?_, fun w ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · by_cases hw : w = 0
    · subst hw
      have h5 : intNorm (minRep (0 : Fin D → ZMod P)) = 0 := by
        rw [intNorm, norm_eq_zero]
        exact funext fun j ↦ by simp [minRep]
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

variable {I : Type*} {l : Filter I} {P : I → ℕ} [∀ i, NeZero (P i)] {s h : I → (Fin D → ℤ) → ℂ}
  {s₀ h₀ : (Fin D → ℤ) → ℂ} {C M : ℝ} {ε : I → (Fin D → ℂ) → ℂ}

/-- **The quotients of the Fourier sums converge uniformly on the momenta of the tori** to a
holomorphic function on the strip. -/
theorem exists_dispersion_limit [l.NeBot] (hP : Tendsto P l atTop) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hs : ∀ i (w : Fin D → ZMod (P i)),
      ‖s i (minRep w)‖ ≤ C * Real.exp (-(1 / 8 * intNorm (minRep w))))
    (hh : ∀ i (w : Fin D → ZMod (P i)),
      ‖h i (minRep w)‖ ≤ C * Real.exp (-(1 / 8 * intNorm (minRep w))))
    (hs₀ : ∀ z, Tendsto (fun i ↦ s i z) l (𝓝 (s₀ z)))
    (hh₀ : ∀ z, Tendsto (fun i ↦ h i z) l (𝓝 (h₀ z)))
    (hlow : ∀ i k, ∑ μ, |(k μ).im| ≤ 1 / 16 → 1 / 8 ≤ ‖torusSum (P := P i) (s i) k‖)
    (hup : ∀ i k, ∑ μ, |(k μ).im| ≤ 1 / 16 → ‖torusSum (P := P i) (h i) k‖ ≤ M)
    (hε : ∀ i k, IsTorusMomentum (P i) k →
      torusSum (P := P i) (h i) k = ε i k * torusSum (P := P i) (s i) k) :
    ∃ F : (Fin D → ℂ) → ℂ, DifferentiableOn ℂ F (momentumStrip (1 / 16)) ∧
      (∀ k (n : Fin D → ℤ), F (fun μ ↦ k μ + 2 * Real.pi * n μ) = F k) ∧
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

theorem ofReal_mem_momentumStrip (k : Fin D → ℝ) :
    (fun μ ↦ (k μ : ℂ)) ∈ momentumStrip (1 / 16) := by
  simp [momentumStrip]

/-- The limit at a real momentum is the limit of the values at momenta of the tori. -/
theorem exists_tendsto_of_uniform (hP : Tendsto P l atTop) {F : (Fin D → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (momentumStrip (1 / 16)))
    (hε : ∀ δ > 0, ∀ᶠ i in l, ∀ k ∈ momentumStrip (1 / 16), IsTorusMomentum (P i) k →
      ‖ε i k - F k‖ ≤ δ) (k : Fin D → ℝ) :
    ∃ k' : I → Fin D → ℝ, (∀ i, IsTorusMomentum (P i) (fun μ ↦ k' i μ)) ∧ Tendsto k' l (𝓝 k) ∧
      Tendsto (fun i ↦ ε i fun μ ↦ k' i μ) l (𝓝 (F fun μ ↦ k μ)) := by
  obtain ⟨k', h1, h2⟩ := exists_tendsto_isTorusMomentum hP k
  refine ⟨k', h1, h2, ?_⟩
  have h3 : Continuous fun (k : Fin D → ℝ) (μ : Fin D) ↦ (k μ : ℂ) := by fun_prop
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
