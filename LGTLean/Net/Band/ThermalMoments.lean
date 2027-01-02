/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PottsLocal
import LGTLean.Net.TwistRatio

/-!
# Transport of Gibbs moments by estimates at two times

Write `M = -H` for a real symmetric Hamiltonian `H`, and `p i` for the eigenvalues
of its Gibbs state at inverse temperature `T = 2 u`. Along an affine path in `M` of
direction `O`, the derivative of `∑ i, p i ^ k` is `k T` times the quantity

`∑ i, p i ^ k * (Oᵢᵢ - ⟨O⟩)`.

For `k ≥ 1` its square is bounded by the variance of the diagonal entries in the
Gibbs state. The latter is at most the connected correlation of `O` and `Oᵀ` at
separation `u` on the time circle of length `2 u`.

In particular a single estimate at the midpoint controls all positive integral
moments. The argument does not require an a priori spectral gap or a lower bound
on the largest Gibbs weight. The last part of the file gives a way to initialize
the transport when trace estimates are available only at `u`, `2 u` and `3 u`.
-/

open Finset Matrix
open scoped Matrix.Norms.Operator

noncomputable section

namespace LGT.TraceSpectrum

variable {n : Type*} [Fintype n] [DecidableEq n] {M A B : Matrix n n ℝ}

/-- The trace of the `k`-th power of the normalized Gibbs operator. -/
def thermalMoment (M : Matrix n n ℝ) (T : ℝ) (k : ℕ) : ℝ :=
  (NormedSpace.exp (((k : ℝ) * T) • M)).trace / (NormedSpace.exp (T • M)).trace ^ k

/-- The first variation of the `k`-th Gibbs moment with the factor `k T` removed. -/
def thermalVariation (M : Matrix n n ℝ) (T : ℝ) (k : ℕ) : Matrix n n ℝ →ₗ[ℝ] ℝ where
  toFun O := thermalMoment M T k *
    ((O * NormedSpace.exp (((k : ℝ) * T) • M)).trace /
        (NormedSpace.exp (((k : ℝ) * T) • M)).trace -
      (O * NormedSpace.exp (T • M)).trace / (NormedSpace.exp (T • M)).trace)
  map_add' X Y := by
    simp only [add_mul, trace_add, add_div]
    ring
  map_smul' c X := by
    simp only [smul_mul_assoc, trace_smul, RingHom.id_apply, smul_eq_mul]
    ring

/-- Expand a Gibbs moment in the eigenbasis. -/
theorem thermalMoment_eq_sum (hM : M.IsHermitian) (T : ℝ) (k : ℕ) :
    thermalMoment M T k =
      ∑ i, (Real.exp (T * hM.eigenvalues i) / (NormedSpace.exp (T • M)).trace) ^ k := by
  rw [thermalMoment, hM.trace_exp_smul, sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, Real.exp_natCast_mul, div_pow]

variable [Nonempty n]

@[simp] theorem thermalVariation_one (hM : M.IsHermitian) (T : ℝ) (k : ℕ) :
    thermalVariation M T k 1 = 0 := by
  simp only [thermalVariation, LinearMap.coe_mk, AddHom.coe_mk, one_mul,
    div_self ((hM.smul (IsSelfAdjoint.all _)).trace_exp_pos.ne'), sub_self, mul_zero]

/-- The derivative of the logarithm of the partition function along an affine path. -/
theorem hasDerivAt_log_trace_exp (hA : A.IsHermitian) (hB : B.IsHermitian) (T s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (NormedSpace.exp (T • (A + t • B))).trace)
      (T * perturbedMean A B T s) s := by
  let F := fun t : ℝ ↦ Real.log (NormedSpace.exp (T • (A + t • B))).trace
  let d := T * perturbedMean A B T s
  have ha := SpaceTime.analytic_trace_exp_affine 1 A B T s
  simp only [one_mul] at ha
  have hd : HasDerivAt F (deriv F s) s :=
    (ha.differentiableAt.log
      ((isHermitian_perturbed hA hB s).smul (IsSelfAdjoint.all T)).trace_exp_pos.ne').hasDerivAt
  have hm : IsLocalMin (fun t ↦ F t - t * d) s := by
    filter_upwards with t
    have ht : F s + (t - s) * d ≤ F t := log_trace_tangent hA hB T s t
    change F s - s * d ≤ F t - t * d
    linarith
  have he := hm.hasDerivAt_eq_zero (hd.sub ((hasDerivAt_id' s).mul_const d))
  exact hd.congr_deriv (show deriv F s = d by linarith)

/-- Differentiate the normalized trace without differentiating eigenvectors. -/
theorem hasDerivAt_thermalMoment (hA : A.IsHermitian) (hB : B.IsHermitian) (T s : ℝ)
    (k : ℕ) : HasDerivAt (fun t : ℝ ↦ thermalMoment (A + t • B) T k)
      ((k : ℝ) * T * thermalVariation (A + s • B) T k B) s := by
  have hp (t U : ℝ) := ((isHermitian_perturbed hA hB t).smul (IsSelfAdjoint.all U)).trace_exp_pos
  have h := ((hasDerivAt_log_trace_exp hA hB (k * T) s).sub
    ((hasDerivAt_log_trace_exp hA hB T s).const_mul (k : ℝ))).exp
  simp only [Pi.sub_apply, Real.exp_sub, Real.exp_natCast_mul, Real.exp_log (hp _ _)] at h
  refine h.congr_deriv ?_
  simp only [perturbedMean, thermalVariation, thermalMoment, LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-- The diagonal formula for the first variation. The constant subtracted
from each diagonal entry is the ordinary thermal mean at time `T`. -/
theorem thermalVariation_eq_sum (hM : M.IsHermitian) (T : ℝ) (k : ℕ) (O : Matrix n n ℝ) :
    thermalVariation M T k O =
      ∑ i, (Real.exp (T * hM.eigenvalues i) / (NormedSpace.exp (T • M)).trace) ^ k *
        (hM.element O i i - (O * NormedSpace.exp (T • M)).trace /
          (NormedSpace.exp (T • M)).trace) := by
  have hp := (hM.smul (IsSelfAdjoint.all (k * T))).trace_exp_pos
  simp only [thermalVariation, LinearMap.coe_mk, AddHom.coe_mk, mul_sub,
    sum_sub_distrib, ← sum_mul, ← thermalMoment_eq_sum hM]
  congr 1
  rw [thermalMoment, mul_comm, div_mul_div_cancel₀ hp.ne', hM.trace_mul_exp_smul, sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, Real.exp_natCast_mul, div_pow, div_mul_eq_mul_div]

/-- A bound for the variance at two times controls the variance of all diagonal
entries in the energy basis, with the Gibbs weights. -/
theorem diagonal_variance_le (hM : M.IsHermitian) (O : Matrix n n ℝ) (u : ℝ) :
    ∑ i, Real.exp (2 * u * hM.eigenvalues i) / (NormedSpace.exp ((2 * u) • M)).trace *
      (hM.element O i i - (O * NormedSpace.exp ((2 * u) • M)).trace /
        (NormedSpace.exp ((2 * u) • M)).trace) ^ 2 ≤
    (O * NormedSpace.exp (u • M) * Oᵀ * NormedSpace.exp (u • M)).trace /
        (NormedSpace.exp (u • M) * NormedSpace.exp (u • M)).trace -
      ((O * (NormedSpace.exp (u • M) * NormedSpace.exp (u • M))).trace /
        (NormedSpace.exp (u • M) * NormedSpace.exp (u • M)).trace) ^ 2 := by
  let Z := (NormedSpace.exp ((2 * u) • M)).trace
  let c := (O * NormedSpace.exp ((2 * u) • M)).trace / Z
  have hZ : 0 < Z := (hM.smul (IsSelfAdjoint.all (2 * u))).trace_exp_pos
  have hc : (O * NormedSpace.exp ((2 * u) • M)).trace = c * Z :=
    (div_mul_cancel₀ _ hZ.ne').symm
  have he : NormedSpace.exp (u • M) * NormedSpace.exp (u • M) =
      NormedSpace.exp ((2 * u) • M) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, ← two_mul]
  rw [he]
  simp only [div_mul_eq_mul_div, ← sum_div]
  rw [div_le_iff₀ hZ, sub_mul, div_mul_cancel₀ _ hZ.ne']
  have h := hM.sum_sq_element O c u
  rw [he, hc] at h
  refine le_trans ?_ (h.trans_le ?_)
  · refine sum_le_sum fun i _ ↦ ?_
    have hi := single_le_sum (f := fun j ↦ Real.exp (u * hM.eigenvalues i) *
      Real.exp (u * hM.eigenvalues j) *
        (hM.element O i j - if i = j then c else 0) ^ 2)
      (fun j _ ↦ by positivity) (mem_univ i)
    rw [ite_eq_left rfl, ← Real.exp_add, ← two_mul, ← mul_assoc] at hi
    exact hi
  · change _ ≤ _ - c ^ 2 * Z
    unfold Z
    exact le_of_eq (by ring)

/-- **Every positive integral Gibbs moment is stable under a small midpoint
variance.** There is no factor depending on the matrix size. -/
theorem abs_thermalVariation_le (hM : M.IsHermitian) (O : Matrix n n ℝ) {u r : ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hr : 0 ≤ r)
    (h : (O * NormedSpace.exp (u • M) * Oᵀ * NormedSpace.exp (u • M)).trace /
          (NormedSpace.exp (u • M) * NormedSpace.exp (u • M)).trace -
        ((O * (NormedSpace.exp (u • M) * NormedSpace.exp (u • M))).trace /
          (NormedSpace.exp (u • M) * NormedSpace.exp (u • M)).trace) ^ 2 ≤ r ^ 2) :
    |thermalVariation M (2 * u) k O| ≤ r := by
  let Z := (NormedSpace.exp ((2 * u) • M)).trace
  let p := fun i ↦ Real.exp (2 * u * hM.eigenvalues i) / Z
  let x := fun i ↦ hM.element O i i - (O * NormedSpace.exp ((2 * u) • M)).trace / Z
  have hZ : 0 < Z := (hM.smul (IsSelfAdjoint.all (2 * u))).trace_exp_pos
  have hp (i : n) : 0 ≤ p i := (div_pos (Real.exp_pos _) hZ).le
  have hs : ∑ i, p i = 1 := by
    unfold p
    rw [← sum_div, ← hM.trace_exp_smul, div_self hZ.ne']
  rw [thermalVariation_eq_sum hM]
  apply le_of_sq_le_sq _ hr
  rw [sq_abs]
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul univ (f := p) (g := fun i ↦ p i * x i ^ 2)
    (fun i _ ↦ hp i) (fun i _ ↦ mul_nonneg (hp i) (sq_nonneg _)) ?_).trans ?_
  · intro i _
    have hi : p i ≤ 1 := (single_le_sum (fun j _ ↦ hp j) (mem_univ i)).trans_eq hs
    have hpow := pow_le_of_le_one (hp i) hi (by omega : k ≠ 0)
    change (p i ^ k * x i) ^ 2 ≤ _
    rw [mul_pow, ← mul_assoc, ← sq]
    gcongr
  · rw [hs, one_mul]
    exact (diagonal_variance_le hM O u).trans h

/-- Transport a moment along the whole segment. A scalar shift of the
perturbation drops out, and contributions in different directions can be
estimated separately by linearity of `thermalVariation`. -/
theorem abs_thermalMoment_sub_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    {T r : ℝ} {k : ℕ} (hT : 0 ≤ T)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, |thermalVariation (A + t • B) T k B| ≤ r) :
    |thermalMoment (A + B) T k - thermalMoment A T k| ≤ k * T * r := by
  have hb : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖(k : ℝ) * T * thermalVariation (A + t • B) T k B‖ ≤ k * T * r := by
    intro t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) * T)]
    exact mul_le_mul_of_nonneg_left (h t (Set.Ico_subset_Icc_self ht)) (by positivity)
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ ↦ (hasDerivAt_thermalMoment hA hB T t k).hasDerivWithinAt) hb
  simpa only [Real.norm_eq_abs, one_smul, zero_smul, add_zero] using he

/-! ## Passing from traces at time `T` to moments at time `2 T` -/

private theorem weighted_abs_sub_one_le {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {R ε : ℝ} (hR : 1 ≤ R) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → |∑ i, w i ^ j - R| ≤ ε ^ 2) :
    ∑ i, w i * |w i - 1| ≤ 2 * (R + 2) * ε := by
  have h1 := abs_le.mp (h 1 le_rfl (by norm_num))
  simp only [pow_one] at h1
  have h2 := abs_le.mp (h 2 (by norm_num) (by norm_num))
  have h3 := abs_le.mp (h 3 (by norm_num) le_rfl)
  -- The three traces control the defect of idempotence in the weighted second moment.
  have he : ∑ i, w i * (w i - 1) ^ 2 ≤ 4 * ε ^ 2 := by
    have hid (i : ι) : w i * (w i - 1) ^ 2 = w i ^ 3 - 2 * w i ^ 2 + w i := by ring
    simp only [hid, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    linarith
  have hR0 : 0 < R := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul univ (f := w)
    (g := fun i ↦ w i * (w i - 1) ^ 2)
    (fun i _ ↦ hw i) (fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)) ?_).trans ?_
  · intro i _
    rw [mul_pow, sq_abs, sq, mul_assoc]
  · have hs : ∑ i, w i ≤ (R + 2) ^ 2 := by nlinarith
    refine (mul_le_mul hs he (sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _))
      (sq_nonneg _)).trans_eq ?_
    ring

private theorem abs_rescaled_moments_le {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {R ε : ℝ} (hR : 1 ≤ R) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → |∑ i, w i ^ j - R| ≤ ε ^ 2)
    {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 3) :
    |∑ i, (R / (∑ j, w j ^ 2) * w i ^ 2) ^ k - R| ≤ 12 * (R + 2) ^ 4 * ε := by
  let Z := ∑ j, w j ^ 2
  let D := R + 2
  let y := fun i ↦ R / Z * w i ^ 2
  have hD : 1 ≤ D := by unfold D; linarith
  have hR0 : 0 < R := by linarith
  have hD0 : 0 < D := by linarith
  have h1 := abs_le.mp (h 1 le_rfl (by norm_num))
  simp only [pow_one] at h1
  have hs : ∑ i, w i ≤ D := by unfold D; nlinarith
  have h2 : |Z - R| ≤ ε ^ 2 := h 2 (by norm_num) (by norm_num)
  have hZ : 1 / 2 ≤ Z := by nlinarith [abs_le.mp h2]
  have hZ0 : 0 < Z := by linarith
  have hZ1 : R / Z ≤ 2 := (div_le_iff₀ hZ0).mpr (by nlinarith [abs_le.mp h2])
  have hZ2 : |R / Z - 1| ≤ 2 * ε := by
    rw [div_sub_one hZ0.ne', abs_div, abs_of_pos hZ0, abs_sub_comm, div_le_iff₀ hZ0]
    nlinarith
  have hwD (i) : w i + 1 ≤ D := by
    have hi := single_le_sum (fun j _ ↦ hw j) (mem_univ i)
    unfold D
    nlinarith
  have hy (i) : 0 ≤ y i := by unfold y; positivity
  have hys : ∑ i, y i = R := by
    unfold y
    rw [← mul_sum, div_mul_cancel₀ _ hZ0.ne']
  have hyD (i) : y i + 1 ≤ D := by
    have hi := (single_le_sum (fun j _ ↦ hy j) (mem_univ i)).trans_eq hys
    unfold D
    linarith
  -- It suffices to control the defect of idempotence after normalization and squaring.
  have ha (i) : |y i ^ k - y i| ≤ D * (y i * |y i - 1|) := by
    have hi := hy i
    interval_cases k
    · simp [mul_nonneg, hi, hD0.le]
    · rw [show y i ^ 2 - y i = y i * (y i - 1) by ring, abs_mul, abs_of_nonneg hi]
      exact le_mul_of_one_le_left (by positivity) hD
    · rw [show y i ^ 3 - y i = (y i + 1) * (y i * (y i - 1)) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ y i + 1), abs_mul, abs_of_nonneg hi]
      exact mul_le_mul_of_nonneg_right (hyD i) (by positivity)
  have hb (i) : y i * |y i - 1| ≤ 4 * D ^ 2 * (w i * |w i - 1|) + 4 * D * ε * w i := by
    have hi := hw i
    have hwi : w i ≤ D := by linarith [hwD i]
    have hiy : y i ≤ 2 * D * w i := by
      unfold y
      rw [sq, ← mul_assoc]
      gcongr
    have hie : |y i - 1| ≤ 2 * D * |w i - 1| + 2 * ε := by
      rw [show y i - 1 = R / Z * (w i + 1) * (w i - 1) + (R / Z - 1) by unfold y; ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ hZ2)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ R / Z * (w i + 1))]
      have := hwD i
      gcongr
    refine (mul_le_mul hiy hie (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hc : ∑ i, y i * |y i - 1| ≤ 12 * D ^ 3 * ε := by
    refine (sum_le_sum (s := univ) (fun i _ ↦ hb i)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have he : ∑ i, w i * |w i - 1| ≤ 2 * D * ε :=
      weighted_abs_sub_one_le hw hR hε hε' h
    calc
      _ ≤ 4 * D ^ 2 * (2 * D * ε) + 4 * D * ε * D := by gcongr
      _ ≤ 4 * D ^ 2 * (2 * D * ε) + 4 * D * ε * (D ^ 2) := by
        have : D ≤ D ^ 2 := by nlinarith
        gcongr
      _ = _ := by ring
  change |∑ i, y i ^ k - R| ≤ 12 * D ^ 4 * ε
  rw [← hys, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ ↦ ha i)).trans ?_)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hc hD0.le).trans_eq (by ring)

/-- **Doubling the time.** If the unnormalized weights at the first time have
the first three power sums within `ε²` of `R ≥ 1`, then the Gibbs moments at
twice the time, rescaled by `R^k`, are within `12 (R + 2)^4 ε` of `R`. This
allows the time of a given trace estimate to differ from the circumference
used for the covariance estimate. -/
theorem abs_thermalMoment_double_le (hM : M.IsHermitian) {R ε T Λ : ℝ}
    (hR : 1 ≤ R) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |∑ i, Real.exp (j * T * (hM.eigenvalues i - Λ)) - R| ≤ ε ^ 2)
    {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 3) :
    |R ^ k * thermalMoment M (2 * T) k - R| ≤ 12 * (R + 2) ^ 4 * ε := by
  let w := fun i ↦ Real.exp (T * (hM.eigenvalues i - Λ))
  have hw (i) : 0 ≤ w i := (Real.exp_pos _).le
  have hh (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 3) : |∑ i, w i ^ j - R| ≤ ε ^ 2 := by
    simpa only [w, mul_assoc, Real.exp_natCast_mul] using h j hj hj'
  have he (i) : w i ^ 2 = Real.exp (2 * T * hM.eigenvalues i) / Real.exp (2 * T * Λ) := by
    unfold w
    rw [sq, ← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  have hs : ∑ i, w i ^ 2 = (NormedSpace.exp ((2 * T) • M)).trace / Real.exp (2 * T * Λ) := by
    simp only [he, ← sum_div, hM.trace_exp_smul]
  have hZ := (hM.smul (IsSelfAdjoint.all (2 * T))).trace_exp_pos
  refine le_trans (le_of_eq ?_) (abs_rescaled_moments_le hw hR hε hε' hh hk hk')
  rw [thermalMoment_eq_sum hM, mul_sum]
  congr 2
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_pow, he, hs]
  congr 1
  field_simp

end LGT.TraceSpectrum
