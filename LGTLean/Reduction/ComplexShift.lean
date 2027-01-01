/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ReflectionPositivity
import LGTLean.Reduction.Digital.ZNGaugeMatter
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import QICLean.Analysis.Exponential.TraceExponentialPerturbation
import QICLean.Analysis.TraceInequality.TraceHolderSchatten

/-!
# Complex shifts of a Gibbs operator

* `Matrix.norm_trace_exp_add_I_smul_mul_le`: `|Tr (e^{X + iY} O)| ≤ ‖O‖ Tr e^X` for Hermitian `X`
  and `Y`.
* `ManyBody.norm_trace_gibbs_mul_le_of_shift`: let `H = u + ∑_k T_k` with a diagonal `u`, and let
  `θ` be a function of the configuration that every `T_k` changes by `± δ_k`. An operator `O` that
  raises `θ` by `c` satisfies

  `|Tr (P e^{-βH} O)| ≤ ‖O‖ e^{-c + β ∑_k ‖T_k‖ (cosh δ_k - 1)} Tr (P e^{-βH})`

  for every projection `P` that commutes with `H` and with `θ`.

*Proof.* Conjugate with `e^{-θ}`. The Hermitian part of `e^{-θ} H e^θ` is `u + ∑_k cosh (δ_k) T_k`.
This is the method of McBryan and Spencer, used for quantum systems by Koma and Tasaki,
arXiv:cond-mat/9709068v1.

The file mentions no gauge theory and belongs in QICLean.
-/

open Finset Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The trace norm of an exponential** is at most the trace of that of the Hermitian part. -/
theorem norm_trace_exp_add_I_smul_mul_le {X Y : Matrix n n ℂ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) (O : Matrix n n ℂ) :
    ‖(exp (X + Complex.I • Y) * O).trace‖ ≤ ‖O‖ * (exp X).trace.re := by
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Matrix.trace]
  have hZ := hX.re_trace_exp_nonneg
  have hbound : ∀ k : ℕ, ‖(((exp (((k + 1 : ℕ) : ℂ)⁻¹ • (Complex.I • Y)) *
      exp (((k + 1 : ℕ) : ℂ)⁻¹ • X)) ^ (k + 1)) * O).trace‖ ≤ ‖O‖ * (exp X).trace.re := fun k ↦ by
    set c : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹ with hc
    have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcc : (((k + 1 : ℕ) : ℂ)⁻¹) = (c : ℂ) := by rw [hc]; push_cast; rfl
    set U := exp ((c : ℂ) • (Complex.I • Y)) with hU
    have hUn : ‖U‖ ≤ 1 := by
      have h1 : U ∈ unitary (Matrix n n ℂ) := by
        refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.2 ?_)
        rw [star_smul, star_smul, star_eq_conjTranspose Y, hY.eq]
        simp [smul_smul]
      exact (CStarRing.norm_of_mem_unitary h1).le
    have hE : exp ((c : ℂ) • X) = exp (c • X) := by rw [Complex.coe_smul]
    have h2 := norm_trace_list_prod_mul_exp_smul_le (m := k + 1)
      (Fin.cons (O * U) fun _ ↦ U) (fun _ ↦ X) (fun _ ↦ hX) (fun _ ↦ c) (fun _ ↦ by positivity)
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hc, mul_inv_cancel₀ hk0])
    rw [List.ofFn_succ, List.prod_cons] at h2
    simp only [Fin.cons_zero, Fin.cons_succ, List.ofFn_const, List.prod_replicate] at h2
    rw [mul_assoc O, mul_assoc O, ← pow_succ'] at h2
    rw [hcc, hE, trace_mul_comm]
    refine h2.trans ?_
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, prod_const, card_univ, Fintype.card_fin]
    have h3 : ((exp X).trace.re ^ c) ^ (k + 1) = (exp X).trace.re := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hZ, hc, inv_mul_cancel₀ hk0, Real.rpow_one]
    rw [h3]
    refine mul_le_mul_of_nonneg_right ?_ hZ
    calc ‖O * U‖ * ‖U‖ ^ k ≤ (‖O‖ * 1) * 1 := by
          refine mul_le_mul
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hUn (norm_nonneg _)))
            (pow_le_one₀ (norm_nonneg _) hUn) (by positivity) (by positivity)
      _ = ‖O‖ := by ring
  have hlim := LGT.IsReflectionPositive.tendsto_trotter (Complex.I • Y) X
  have hcont : Continuous fun M : Matrix n n ℂ ↦ ‖(M * O).trace‖ :=
    (continuous_id.mul continuous_const).matrix_trace.norm
  rw [add_comm X]
  exact le_of_tendsto ((hcont.tendsto _).comp hlim) (Eventually.of_forall hbound)

/-- **A projection as a limit of a large energy**: `Tr (e^{Z - s (1 - P)} B) → Tr (P e^Z B)`. -/
theorem tendsto_trace_exp_sub_smul {P : Matrix n n ℂ} (hP2 : P * P = P) {Z : Matrix n n ℂ}
    (hZ : Commute P Z) (B : Matrix n n ℂ) :
    Tendsto (fun s : ℝ ↦ (exp (Z + (-s) • (1 - P)) * B).trace) atTop
      (𝓝 (P * exp Z * B).trace) := by
  -- the exponential of a large negative multiple of `1 - P`
  have hexp : ∀ (s : ℝ) (Z : Matrix n n ℂ), Commute P Z →
      exp (Z + (-s) • (1 - P)) = P * exp Z + Real.exp (-s) • ((1 - P) * exp Z) := fun s Z hZ ↦ by
    have h1 : exp ((-s) • (1 - P)) = P + Real.exp (-s) • (1 - P) := by
      have hQ : IsIdempotentElem (1 - P) := (show IsIdempotentElem P from hP2).one_sub
      have h2 := LGT.Digital.exp_smul_of_isIdempotentElem hQ ((-s : ℝ) : ℂ)
      rw [Complex.coe_smul, ← Complex.ofReal_exp] at h2
      rw [h2, sub_smul, one_smul, Complex.coe_smul]
      abel
    have h2 : Commute Z ((-s) • (1 - P)) := ((Commute.one_right Z).sub_right hZ.symm).smul_right _
    rw [Matrix.exp_add_of_commute _ _ h2, h2.exp.eq, h1, add_mul, smul_mul_assoc]
  simp only [hexp _ Z hZ]
  have h1 : Tendsto (fun s : ℝ ↦ Real.exp (-s)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have h2 : Continuous fun c : ℝ ↦ ((P * exp Z + c • ((1 - P) * exp Z)) * B).trace := by
    fun_prop
  have h3 := (h2.tendsto 0).comp h1
  rw [zero_smul, add_zero] at h3
  exact h3

/-- The same with a projection that commutes with the exponent. -/
theorem norm_trace_mul_exp_add_I_smul_mul_le {X Y P : Matrix n n ℂ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) (hP : P.IsHermitian) (hP2 : P * P = P) (hPX : Commute P X)
    (hPY : Commute P Y) (O : Matrix n n ℂ) :
    ‖(P * exp (X + Complex.I • Y) * O).trace‖ ≤ ‖O‖ * (P * exp X).trace.re := by
  have hX' : ∀ s : ℝ, (X + (-s) • (1 - P)).IsHermitian := fun s ↦
    hX.add ((isHermitian_one.sub hP).smul (IsSelfAdjoint.all _))
  have hle : ∀ s : ℝ, ‖(exp ((X + Complex.I • Y) + (-s) • (1 - P)) * O).trace‖ ≤
      ‖O‖ * (exp (X + (-s) • (1 - P)) * 1).trace.re := fun s ↦ by
    have h1 := norm_trace_exp_add_I_smul_mul_le (hX' s) hY O
    rwa [add_right_comm, mul_one]
  have hPXY : Commute P (X + Complex.I • Y) := hPX.add_right (hPY.smul_right _)
  have h1 := le_of_tendsto_of_tendsto (tendsto_trace_exp_sub_smul hP2 hPXY O).norm
    (((Complex.continuous_re.tendsto _).comp (tendsto_trace_exp_sub_smul hP2 hPX 1)).const_mul ‖O‖)
      (Eventually.of_forall hle)
  rwa [mul_one] at h1

/-- A Hermitian perturbation, with a projection. -/
theorem re_trace_mul_exp_add_le {X K P : Matrix n n ℂ} (hX : X.IsHermitian)
    (hK : K.IsHermitian) (hP : P.IsHermitian) (hP2 : P * P = P) (hPX : Commute P X)
    (hPK : Commute P K) :
    (P * exp (X + K)).trace.re ≤ Real.exp ‖K‖ * (P * exp X).trace.re := by
  have h0 := fun s : ℝ ↦ IsHermitian.re_trace_exp_add_le (X := X + (-s) • (1 - P))
    (hX.add ((isHermitian_one.sub hP).smul (IsSelfAdjoint.all _))) hK
  have h1 := le_of_tendsto_of_tendsto
    ((Complex.continuous_re.tendsto _).comp
      (tendsto_trace_exp_sub_smul hP2 (hPX.add_right hPK) 1))
    (((Complex.continuous_re.tendsto _).comp
      (tendsto_trace_exp_sub_smul hP2 hPX 1)).const_mul (Real.exp ‖K‖))
    (Eventually.of_forall fun s ↦ by
      have h2 := h0 s
      rw [add_right_comm] at h2
      simpa only [Function.comp_apply, mul_one] using h2)
  simpa only [mul_one] using h1

end Matrix

namespace ManyBody

open Matrix

variable {A ι : Type*} [Fintype A] [DecidableEq A] [Fintype ι]

/-- **The complex shift.** -/
theorem norm_trace_gibbs_mul_le_of_shift {u θ : A → ℝ} {T : ι → Matrix A A ℂ} {P O : Matrix A A ℂ}
    {δ : ι → ℝ} {β c : ℝ} (hβ : 0 ≤ β) (hT : ∀ k, (T k).IsHermitian)
    (hTθ : ∀ k x y, T k x y ≠ 0 → |θ x - θ y| = δ k) (hP : P.IsHermitian) (hP2 : P * P = P)
    (hPu : ∀ x y, P x y ≠ 0 → u x = u y) (hPT : ∀ k, Commute P (T k))
    (hPθ : ∀ x y, P x y ≠ 0 → θ x = θ y) (hO : ∀ x y, O x y ≠ 0 → θ x - θ y = c) :
    ‖(P * exp (-(β • (Matrix.diagonal (fun x ↦ (u x : ℂ)) + ∑ k, T k))) * O).trace‖ ≤
      ‖O‖ * Real.exp (-c + β * ∑ k, ‖T k‖ * (Real.cosh (δ k) - 1)) *
        (P * exp (-(β • (Matrix.diagonal (fun x ↦ (u x : ℂ)) + ∑ k, T k)))).trace.re := by
  classical
  set H := diagonal (fun x ↦ (u x : ℂ)) + ∑ k, T k with hH
  set U : Matrix A A ℂ := diagonal fun x ↦ (Real.exp (-θ x) : ℂ) with hU
  set V : Matrix A A ℂ := diagonal fun x ↦ (Real.exp (θ x) : ℂ) with hV
  have hUV : U * V = 1 := by
    rw [hU, hV, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  have hVU : V * U = 1 := mul_eq_one_comm.1 hUV
  have hent : ∀ M : Matrix A A ℂ, ∀ x y, (U * M * V) x y =
      (Real.exp (-(θ x - θ y)) : ℂ) * M x y := fun M x y ↦ by
    rw [hU, hV, mul_diagonal, diagonal_mul, neg_sub, sub_eq_add_neg, Real.exp_add]
    push_cast
    ring
  have hUPV : U * P * V = P := by
    ext x y
    rw [hent]
    by_cases h : P x y = 0
    · rw [h, mul_zero]
    · rw [hPθ x y h, sub_self, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
  have hUOV : U * O * V = (Real.exp (-c) : ℂ) • O := by
    ext x y
    rw [hent, Matrix.smul_apply, smul_eq_mul]
    by_cases h : O x y = 0
    · rw [h, mul_zero, mul_zero]
    · rw [hO x y h]
  have hPH : Commute P H := by
    refine Commute.add_right ?_ (Commute.sum_right _ _ _ fun k _ ↦ hPT k)
    ext x y
    rw [mul_diagonal, diagonal_mul]
    by_cases h : P x y = 0
    · rw [h, zero_mul, mul_zero]
    · rw [hPu x y h, mul_comm]
  have hUh : ∀ g : A → ℝ, (diagonal fun x ↦ (g x : ℂ)).IsHermitian := fun g ↦ by
    rw [IsHermitian, diagonal_conjTranspose]
    congr 1
    funext x
    exact Complex.conj_ofReal _
  -- the Hermitian and the antihermitian part of the shifted Hamiltonian
  set K := ∑ k, (Real.cosh (δ k) - 1) • T k with hK
  have hKh : K.IsHermitian := (isSelfAdjoint_sum _ fun k _ ↦
    ((hT k).smul (IsSelfAdjoint.all _)).isSelfAdjoint).isHermitian
  have hHh : H.IsHermitian := (hUh u).add (isSelfAdjoint_sum _ fun k _ ↦
    (hT k).isSelfAdjoint).isHermitian
  set W := U * H * V - (H + K) with hW
  have hWe : ∀ x y, W x y = -∑ k, (Real.sinh (θ x - θ y) : ℂ) * T k x y := fun x y ↦ by
    rw [hW, Matrix.sub_apply, Matrix.add_apply, hent, hH, hK, Matrix.add_apply, Matrix.sum_apply,
      Matrix.sum_apply, diagonal_apply]
    have h1 : ∀ k, ((Real.cosh (δ k) - 1) • T k) x y =
        (Real.cosh (θ x - θ y) : ℂ) * T k x y - T k x y := fun k ↦ by
      rw [Matrix.smul_apply, Complex.real_smul]
      by_cases h : T k x y = 0
      · rw [h, mul_zero, mul_zero, sub_zero]
      · rw [← hTθ k x y h, Real.cosh_abs]
        push_cast
        ring
    have h2 : (Real.exp (-(θ x - θ y)) : ℂ) * (if x = y then (u x : ℂ) else 0) =
        if x = y then (u x : ℂ) else 0 := by
      split_ifs with h
      · rw [h, sub_self, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
      · rw [mul_zero]
    have h3 : Real.exp (-(θ x - θ y)) = Real.cosh (θ x - θ y) - Real.sinh (θ x - θ y) := by
      rw [Real.cosh_sub_sinh]
    rw [sum_congr rfl fun k _ ↦ h1 k, mul_add, h2, sum_sub_distrib, ← mul_sum, ← mul_sum, h3]
    push_cast
    ring
  have hWh : Wᴴ = -W := by
    ext x y
    rw [conjTranspose_apply, Matrix.neg_apply, hWe, hWe, neg_neg, star_neg, star_sum,
      ← sum_neg_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    have h1 : star (T k y x) = T k x y := by rw [← conjTranspose_apply, (hT k).eq]
    rw [star_mul', h1, Complex.star_def, Complex.conj_ofReal, ← neg_sub (θ x), Real.sinh_neg]
    push_cast
    ring
  set Y := (Complex.I * β) • W with hY
  have hYh : Y.IsHermitian := by
    rw [IsHermitian, hY, conjTranspose_smul, hWh, smul_neg, ← neg_smul]
    congr 1
    simp
  have hexpo : U * -(β • H) * V = -(β • (H + K)) + Complex.I • Y := by
    have h1 : U * H * V = H + K + W := by rw [hW]; abel
    rw [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, h1, hY, smul_smul, ← mul_assoc,
      Complex.I_mul_I, neg_one_mul, neg_smul, Complex.coe_smul, smul_add β (H + K), neg_add]
  have hPK : Commute P K := Commute.sum_right _ _ _ fun k _ ↦ (hPT k).smul_right _
  have hPW : Commute P W := by
    refine Commute.sub_right ?_ (hPH.add_right hPK)
    calc P * (U * H * V) = U * P * V * (U * H * V) := by rw [hUPV]
      _ = U * P * (V * U) * H * V := by simp only [mul_assoc]
      _ = U * (P * H) * V := by rw [hVU]; simp only [mul_assoc, mul_one]
      _ = U * H * (V * U) * P * V := by rw [hPH.eq, hVU]; simp only [mul_assoc, mul_one]
      _ = U * H * V * (U * P * V) := by simp only [mul_assoc]
      _ = _ := by rw [hUPV]
  have hexp : U * exp (-(β • H)) * V = exp (-(β • (H + K)) + Complex.I • Y) := by
    rw [← hexpo]
    exact (Matrix.exp_units_conj ⟨U, V, hUV, hVU⟩ (-(β • H))).symm
  have htr : (P * exp (-(β • H)) * O).trace =
      (Real.exp (-c) : ℂ) * (P * exp (-(β • (H + K)) + Complex.I • Y) * O).trace := by
    calc _ = (V * U * (P * exp (-(β • H)) * O)).trace := by rw [hVU, one_mul]
      _ = (U * (P * exp (-(β • H)) * O) * V).trace := by
          rw [mul_assoc V, trace_mul_comm V]
      _ = (U * P * (V * U) * exp (-(β • H)) * (V * U) * O * V).trace := by
          rw [hVU]; simp only [mul_assoc, one_mul]
      _ = ((U * P * V) * (U * exp (-(β • H)) * V) * (U * O * V)).trace := by
          simp only [mul_assoc]
      _ = _ := by rw [hUPV, hexp, hUOV, mul_smul_comm, trace_smul, smul_eq_mul]
  have hXh : (-(β • H)).IsHermitian := (hHh.smul (IsSelfAdjoint.all β)).neg
  have hβKh : (-(β • K)).IsHermitian := (hKh.smul (IsSelfAdjoint.all β)).neg
  have hsplit : -(β • (H + K)) = -(β • H) + -(β • K) := by rw [smul_add, neg_add]
  have b1 := Matrix.norm_trace_mul_exp_add_I_smul_mul_le (X := -(β • (H + K))) (Y := Y)
    (by rw [hsplit]; exact hXh.add hβKh) hYh hP hP2 ((hPH.add_right hPK).smul_right β).neg_right
    (hPW.smul_right _) O
  have b2 := Matrix.re_trace_mul_exp_add_le hXh hβKh hP hP2 (hPH.smul_right β).neg_right
    (hPK.smul_right β).neg_right
  rw [← hsplit] at b2
  have b0 : 0 ≤ (P * exp (-(β • H))).trace.re := by
    have h1 := Matrix.norm_trace_mul_exp_add_I_smul_mul_le hXh isHermitian_zero hP hP2
      (hPH.smul_right β).neg_right (Commute.zero_right P) 1
    rw [smul_zero, add_zero, mul_one] at h1
    by_contra! h2
    have h3 := h1.trans (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) h2.le)
    rw [norm_le_zero_iff.1 h3, Complex.zero_re] at h2
    exact lt_irrefl _ h2
  have hKn : ‖-(β • K)‖ ≤ β * ∑ k, ‖T k‖ * (Real.cosh (δ k) - 1) := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hβ]
    refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun k _ ↦ ?_) hβ
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (Real.one_le_cosh _)), mul_comm]
  rw [htr, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_add]
  calc _ ≤ Real.exp (-c) * (‖O‖ * (Real.exp (β * ∑ k, ‖T k‖ * (Real.cosh (δ k) - 1)) *
        (P * exp (-(β • H))).trace.re)) := by
        gcongr
        refine b1.trans (mul_le_mul_of_nonneg_left (b2.trans ?_) (norm_nonneg _))
        gcongr
    _ = _ := by ring

end ManyBody

end
