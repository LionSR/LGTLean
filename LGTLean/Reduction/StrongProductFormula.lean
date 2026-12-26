/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PositiveResolvent

/-!
# The product formula for a semigroup, in the strong topology

Let `H = u + T` be a Hamiltonian on the square-summable functions on a set `Z`, with a diagonal
`u ≥ 0`, in general unbounded, and a bounded `T`, that has a basis of eigenvectors. Let
`A(h) = e^{-h u}`, and let `B(h)` be bounded operators with `‖B(h)‖ ≤ e^{h M}` and
`‖B(h) - 1 + h T‖ = O(h²)`, for example `e^{-h T}`. Then for `h = t / (n + 1)`

`(A(h) B(h))^n A(h) f → e^{-t H} f`

for every `f` (`LGT.tendsto_product_formula`). No commutator is used and no rate is proved.

*Proof.* On an eigenvector `ψ` of `H` the function `u ψ = λ ψ - T ψ` is square summable, so
`A(h) B(h) ψ = e^{-h λ} ψ + o(h)`. The errors of `n` steps add up to `o(1)`. The products are
bounded uniformly in `n`, and the span of the eigenvectors is dense.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Filter Topology LGT.FluxTail
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

/-- Multiplication by bounded functions that tend to zero pointwise. -/
theorem tendsto_zero_of_multiplier {Z : Type*} {R : ℕ → ℓ²(Z, ℂ)} {f : ℓ²(Z, ℂ)} {m : ℕ → Z → ℝ}
    (hm : ∀ n x, |m n x| ≤ 1) (h0 : ∀ x, Tendsto (fun n ↦ m n x) atTop (𝓝 0))
    (hR : ∀ n x, R n x = m n x * f x) : Tendsto R atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : ∀ n, ‖R n‖ ^ 2 = ∑' x, m n x ^ 2 * ‖f x‖ ^ 2 := fun n ↦ by
    rw [← tsum_norm_sq]
    refine tsum_congr fun x ↦ ?_
    rw [hR, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : Tendsto (fun n ↦ ∑' x, m n x ^ 2 * ‖f x‖ ^ 2) atTop (𝓝 0) := by
    have h3 := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun n x ↦ m n x ^ 2 * ‖f x‖ ^ 2) (g := fun _ ↦ 0)
      (bound := fun x ↦ ‖f x‖ ^ 2) (FluxTail.summable_norm_sq _)
      (fun x ↦ ?_) (.of_forall fun n x ↦ ?_)
    · simpa using h3
    · simpa using ((h0 x).pow 2).mul_const (‖f x‖ ^ 2)
    · rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_of_le_one_left (sq_nonneg _) ?_
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hm n x)
  simp only [← h1] at h2
  simpa using h2.sqrt

theorem norm_clm_pow_le {𝓗 : Type*} [NormedAddCommGroup 𝓗] [NormedSpace ℂ 𝓗] {C : 𝓗 →L[ℂ] 𝓗}
    {K : ℝ} (hC : ‖C‖ ≤ K) (n : ℕ) : ‖C ^ n‖ ≤ K ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans
      (mul_le_mul ih hC (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans hC) n))

/-- The errors of the steps add up. -/
theorem norm_pow_apply_sub_le {𝓗 : Type*} [NormedAddCommGroup 𝓗] [NormedSpace ℂ 𝓗]
    {C : 𝓗 →L[ℂ] 𝓗} {q : ℂ} {K : ℝ} (hK : 1 ≤ K) (hC : ‖C‖ ≤ K) (hq : ‖q‖ ≤ K) (x : 𝓗) (n : ℕ) :
    ‖(C ^ n) x - q ^ n • x‖ ≤ n * K ^ n * ‖C x - q • x‖ := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (C ^ (n + 1)) x - q ^ (n + 1) • x =
        (C ^ n) (C x - q • x) + q • ((C ^ n) x - q ^ n • x) := by
      rw [pow_succ C n, mul_apply_eq_comp, map_sub, map_smul, smul_sub, smul_smul,
        ← pow_succ' q]
      abel
    have h2 : ‖(C ^ n) (C x - q • x)‖ ≤ K ^ n * ‖C x - q • x‖ :=
      ((C ^ n).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (norm_clm_pow_le hC n) (norm_nonneg _))
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have h3 := mul_le_mul hq ih (norm_nonneg _) hK0
    have h4 : K ^ n * ‖C x - q • x‖ ≤ K ^ (n + 1) * ‖C x - q • x‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (Nat.le_succ n)) (norm_nonneg _)
    calc _ ≤ K ^ (n + 1) * ‖C x - q • x‖ + K * (n * K ^ n * ‖C x - q • x‖) := by linarith
      _ = _ := by push_cast; ring

/-- Strong convergence of a bounded sequence of operators is a closed condition. -/
theorem isClosed_setOf_tendsto_apply {𝓗 : Type*} [NormedAddCommGroup 𝓗] [NormedSpace ℂ 𝓗]
    {Q : ℕ → 𝓗 →L[ℂ] 𝓗} {W : 𝓗 →L[ℂ] 𝓗} {K : ℝ} (hQ : ∀ n, ‖Q n‖ ≤ K) :
    IsClosed {f | Tendsto (fun n ↦ Q n f) atTop (𝓝 (W f))} := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hQ 0)
  refine isClosed_of_closure_subset fun f hf ↦ ?_
  rw [Set.mem_ofPred_eq, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf (ε / (2 * (K + ‖W‖ + 1))) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hg (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  rw [dist_eq_norm] at h1 hfg ⊢
  have h2 : Q n f - W f = Q n (f - g) + (Q n g - W g) - W (f - g) := by
    rw [map_sub, map_sub]
    abel
  have h3 : ‖Q n (f - g)‖ ≤ K * ‖f - g‖ :=
    ((Q n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hQ n) (norm_nonneg _))
  have h4 := W.le_opNorm (f - g)
  rw [lt_div_iff₀ (by positivity)] at hfg
  rw [h2]
  have h5 := norm_sub_le (Q n (f - g) + (Q n g - W g)) (W (f - g))
  have h6 := norm_add_le (Q n (f - g)) (Q n g - W g)
  nlinarith [norm_nonneg (f - g)]

section Formula

variable {Z η : Type*} {u : Z → ℝ} {T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {v : HilbertBasis η ℂ ℓ²(Z, ℂ)}
  {lam : η → ℝ} {A B : ℝ → ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {M K h₀ : ℝ}

/-- The part `A(h) = e^{-h u}` converges strongly to the identity. -/
theorem tendsto_diagonal (hu : ∀ x, 0 ≤ u x)
    (hA : ∀ h, 0 < h → ∀ f x, A h f x = Real.exp (-(h * u x)) * f x)
    {s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n) (hs : Tendsto s atTop (𝓝 0)) (f : ℓ²(Z, ℂ)) :
    Tendsto (fun n ↦ A (s n) f) atTop (𝓝 f) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine tendsto_zero_of_multiplier (f := f) (m := fun n x ↦ Real.exp (-(s n * u x)) - 1)
    (fun n x ↦ ?_) (fun x ↦ ?_) fun n x ↦ ?_
  · have h1 : Real.exp (-(s n * u x)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_nonneg (hs0 n).le (hu x)
      linarith)
    rw [abs_le]
    constructor <;> linarith [Real.exp_pos (-(s n * u x))]
  · have h1 : Continuous fun h : ℝ ↦ Real.exp (-(h * u x)) - 1 := by fun_prop
    have h2 := (h1.tendsto 0).comp hs
    simpa [Function.comp_def] using h2
  · change A (s n) f x - f x = _
    rw [hA _ (hs0 n)]
    push_cast
    ring

/-- `|(e^{-x} - 1 + x) / x|` is at most one, and tends to zero. -/
theorem abs_exp_quotient_le {x : ℝ} (hx : 0 ≤ x) : |(Real.exp (-x) - 1 + x) / x| ≤ 1 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 := Real.add_one_le_exp (-x)
  rw [abs_of_nonneg (div_nonneg (by linarith) hx.le), div_le_one hx]
  linarith

theorem tendsto_exp_quotient {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) (c : ℝ) :
    Tendsto (fun n ↦ (Real.exp (-(s n * c)) - 1 + s n * c) / (s n * c)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n ↦ s n * c) atTop (𝓝 0) := by simpa using hs.mul_const c
  have h2 : ∀ᶠ n in atTop, |s n * c| ≤ 1 :=
    (h1.abs.eventually (Iic_mem_nhds (by simp : |(0 : ℝ)| < 1)))
  refine squeeze_zero_norm' (a := fun n ↦ |s n * c|) ?_ (by simpa using h1.abs)
  filter_upwards [h2] with n hn
  have h3 := Real.abs_exp_sub_one_sub_id_le (x := -(s n * c)) (by rwa [abs_neg])
  rw [Real.norm_eq_abs, abs_div (_ + _) (s n * c)]
  refine div_le_of_le_mul₀ (abs_nonneg _) (abs_nonneg (s n * c)) ?_
  rw [show Real.exp (-(s n * c)) - 1 + s n * c = Real.exp (-(s n * c)) - 1 - -(s n * c) by ring]
  refine h3.trans_eq ?_
  rw [neg_sq, ← sq_abs, sq]

variable (hu : ∀ x, 0 ≤ u x) (hv : ∀ k x, (u x : ℂ) * v k x + T (v k) x = lam k * v k x)
  (hA : ∀ h, 0 < h → ∀ f x, A h f x = Real.exp (-(h * u x)) * f x)
  (hBn : ∀ h, 0 < h → ‖B h‖ ≤ Real.exp (h * M))
  (hh₀ : 0 < h₀) (hB : ∀ h, 0 < h → h ≤ h₀ → ∀ f, ‖B h f - f + (h : ℂ) • T f‖ ≤ K * h ^ 2 * ‖f‖)

include hu hA in
theorem norm_diagonal_le {h : ℝ} (hh : 0 < h) : ‖A h‖ ≤ 1 := by
  have h1 : ∀ x, |Real.exp (-(h * u x))| ≤ 1 := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have := mul_nonneg hh.le (hu x)
    linarith
  have h2 : A h = mulOp (fun x ↦ Real.exp (-(h * u x))) 1 h1 :=
    ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun x ↦ by rw [hA h hh, mulOp_apply])
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [h2]
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [one_mul, ← tsum_norm_sq, ← tsum_norm_sq]
  refine Summable.tsum_le_tsum (fun x ↦ ?_) (FluxTail.summable_norm_sq _)
    (FluxTail.summable_norm_sq _)
  rw [mulOp_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (h1 x))

include hu hv hA hB hh₀ in
/-- **One step on an eigenvector**: `A(h) B(h) ψ = e^{-h λ} ψ + o(h)`. -/
theorem tendsto_step (k : η) {s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n) (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n ↦ (s n)⁻¹ *
      ‖A (s n) (B (s n) (v k)) - (Real.exp (-(s n * lam k)) : ℂ) • v k‖) atTop (𝓝 0) := by
  set ψ := v k with hψ
  set w := (lam k : ℂ) • ψ - T ψ with hw
  have hwx : ∀ x, w x = u x * ψ x := fun x ↦ by
    change (lam k : ℂ) * ψ x - T ψ x = _
    linear_combination -hv k x
  -- the four terms
  have t1 : Tendsto (fun n ↦ K * s n * ‖ψ‖) atTop (𝓝 0) := by
    simpa using (hs.const_mul K).mul_const ‖ψ‖
  set R : ℕ → ℓ²(Z, ℂ) := fun n ↦ ((s n)⁻¹ : ℂ) • (A (s n) ψ - ψ + (s n : ℂ) • w) with hR
  have t2 : Tendsto (fun n ↦ ‖R n‖) atTop (𝓝 0) := by
    rw [← tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_zero_of_multiplier (f := w)
      (m := fun n x ↦ (Real.exp (-(s n * u x)) - 1 + s n * u x) / (s n * u x))
      (fun n x ↦ abs_exp_quotient_le (mul_nonneg (hs0 n).le (hu x)))
      (fun x ↦ tendsto_exp_quotient hs (u x)) fun n x ↦ ?_
    change ((s n)⁻¹ : ℂ) * (A (s n) ψ x - ψ x + (s n : ℂ) * w x) = _
    rw [hA _ (hs0 n), hwx]
    have hsn : (s n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hs0 n).ne'
    rcases (hu x).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · have hux : (u x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
      push_cast
      field_simp
  have t3 : Tendsto (fun n ↦ ‖A (s n) (T ψ) - T ψ‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_diagonal hu hA hs0 hs (T ψ))
  have t4 : Tendsto (fun n ↦ |(Real.exp (-(s n * lam k)) - 1 + s n * lam k) / (s n * lam k)| *
      (|lam k| * ‖ψ‖)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_quotient hs (lam k)).abs.mul_const (|lam k| * ‖ψ‖)
  have t5 := ((t1.add t2).add t3).add t4
  simp only [add_zero] at t5
  have h1 : ∀ᶠ n in atTop, s n ≤ h₀ := hs.eventually (Iic_mem_nhds hh₀)
  refine squeeze_zero' (.of_forall fun n ↦ mul_nonneg (inv_nonneg.2 (hs0 n).le) (norm_nonneg _))
    ?_ t5
  filter_upwards [h1] with n hn
  have hsn : (s n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hs0 n).ne'
  have e1 : A (s n) (B (s n) ψ) - (Real.exp (-(s n * lam k)) : ℂ) • ψ =
      A (s n) (B (s n) ψ - ψ + (s n : ℂ) • T ψ) + (A (s n) ψ - ψ + (s n : ℂ) • w) -
        (s n : ℂ) • (A (s n) (T ψ) - T ψ) -
          ((Real.exp (-(s n * lam k)) - 1 + s n * lam k : ℝ) : ℂ) • ψ := by
    rw [map_add, map_sub, map_smul, hw]
    push_cast
    module
  have e2 : ‖A (s n) (B (s n) ψ - ψ + (s n : ℂ) • T ψ)‖ ≤ K * s n ^ 2 * ‖ψ‖ :=
    ((A (s n)).le_of_opNorm_le (norm_diagonal_le hu hA (hs0 n)) _).trans
      ((one_mul _).trans_le (hB _ (hs0 n) hn ψ))
  have e3 : ‖A (s n) ψ - ψ + (s n : ℂ) • w‖ = s n * ‖R n‖ := by
    rw [hR]
    dsimp only
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hs0 n).le,
      mul_inv_cancel_left₀ (hs0 n).ne']
  have e4 : ‖(s n : ℂ) • (A (s n) (T ψ) - T ψ)‖ = s n * ‖A (s n) (T ψ) - T ψ‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hs0 n).le]
  have e5 : ‖((Real.exp (-(s n * lam k)) - 1 + s n * lam k : ℝ) : ℂ) • ψ‖ =
      s n * (|(Real.exp (-(s n * lam k)) - 1 + s n * lam k) / (s n * lam k)| *
        (|lam k| * ‖ψ‖)) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rcases eq_or_ne (lam k) 0 with h0 | h0
    · simp [h0]
    · rw [abs_div, abs_mul, abs_of_pos (hs0 n)]
      have h2 := (hs0 n).ne'
      have h3 := abs_ne_zero.2 h0
      field_simp
  rw [inv_mul_le_iff₀ (hs0 n), e1]
  refine (norm_sub_le _ _).trans ?_
  have e6 := norm_sub_le (A (s n) (B (s n) ψ - ψ + (s n : ℂ) • T ψ) +
    (A (s n) ψ - ψ + (s n : ℂ) • w)) ((s n : ℂ) • (A (s n) (T ψ) - T ψ))
  have e7 := norm_add_le (A (s n) (B (s n) ψ - ψ + (s n : ℂ) • T ψ))
    (A (s n) ψ - ψ + (s n : ℂ) • w)
  rw [e3] at e7
  rw [e4] at e6
  rw [e5]
  linarith

include hu hv hA hBn hB hh₀ in
/-- **The product formula** in the strong topology:
`(A(h) B(h))^n A(h) f → e^{-t H} f`, `h = t / (n + 1)`, for `H = u + T` with a basis of
eigenvectors, `A(h) = e^{-h u}` and `B(h) = 1 - h T + O(h²)`. -/
theorem tendsto_product_formula (hM : 0 ≤ M) {t : ℝ} (ht : 0 < t) {W : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}
    (hW : ∀ k, W (v k) = (Real.exp (-(t * lam k)) : ℂ) • v k) (f : ℓ²(Z, ℂ)) :
    Tendsto (fun n : ℕ ↦ ((A (t / (n + 1 : ℕ)) * B (t / (n + 1 : ℕ))) ^ n * A (t / (n + 1 : ℕ))) f)
      atTop (𝓝 (W f)) := by
  set s : ℕ → ℝ := fun n ↦ t / (n + 1 : ℕ) with hsdef
  have hs0 : ∀ n, 0 < s n := fun n ↦ div_pos ht (by positivity)
  have hs : Tendsto s atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 1)
  have hns : ∀ n : ℕ, n * s n ≤ t := fun n ↦ by
    rw [hsdef]
    dsimp only
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  have hns' : Tendsto (fun n : ℕ ↦ n * s n) atTop (𝓝 t) := by
    have h1 : ∀ n : ℕ, (n : ℝ) * s n = t - s n := fun n ↦ by
      rw [hsdef]
      dsimp only
      push_cast
      field_simp
      ring
    simp only [h1]
    simpa using hs.const_sub t
  have hAB : ∀ n, ‖A (s n) * B (s n)‖ ≤ Real.exp (s n * M) := fun n ↦
    (norm_mul_le _ _).trans ((mul_le_mul (norm_diagonal_le hu hA (hs0 n)) (hBn _ (hs0 n))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hpow : ∀ n, ‖(A (s n) * B (s n)) ^ n‖ ≤ Real.exp (t * M) := fun n ↦ by
    refine (norm_clm_pow_le (hAB n) n).trans ?_
    rw [← Real.exp_natCast_mul, ← mul_assoc]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hns n) hM)
  have hcl := isClosed_setOf_tendsto_apply (W := W)
    (Q := fun n ↦ (A (s n) * B (s n)) ^ n * A (s n)) (K := Real.exp (t * M)) fun n ↦
      (norm_mul_le _ _).trans ((mul_le_mul (hpow n) (norm_diagonal_le hu hA (hs0 n))
        (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_one _))
  -- the eigenvectors
  have key : ∀ k, Tendsto (fun n ↦ ((A (s n) * B (s n)) ^ n * A (s n)) (v k)) atTop
      (𝓝 (W (v k))) := fun k ↦ by
    have h1 : Tendsto (fun n ↦ ((A (s n) * B (s n)) ^ n) (A (s n) (v k) - v k)) atTop (𝓝 0) := by
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.1
        (tendsto_diagonal hu hA hs0 hs (v k))).const_mul (Real.exp (t * M))
      rw [mul_zero] at h2
      exact squeeze_zero_norm (fun n ↦ ContinuousLinearMap.le_of_opNorm_le _ (hpow n) _) h2
    set L := M + |lam k| with hL
    have hL0 : 0 ≤ L := by positivity
    have h3 : Tendsto (fun n ↦ ((A (s n) * B (s n)) ^ n) (v k) -
        (Real.exp (-(s n * lam k)) : ℂ) ^ n • v k) atTop (𝓝 0) := by
      have h4 := (tendsto_step hu hv hA hh₀ hB k hs0 hs).const_mul (t * Real.exp (t * L))
      rw [mul_zero] at h4
      refine squeeze_zero_norm (fun n ↦ ?_) h4
      have h5 := norm_pow_apply_sub_le (C := A (s n) * B (s n))
        (q := (Real.exp (-(s n * lam k)) : ℂ)) (K := Real.exp (s n * L))
        (Real.one_le_exp (mul_nonneg (hs0 n).le hL0))
        ((hAB n).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (abs_nonneg _)) (hs0 n).le))) (by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          refine Real.exp_le_exp.2 ?_
          rw [← mul_neg]
          refine mul_le_mul_of_nonneg_left ?_ (hs0 n).le
          linarith [neg_le_abs (lam k)]) (v k) n
      refine h5.trans ?_
      have h6 : Real.exp (s n * L) ^ n ≤ Real.exp (t * L) := by
        rw [← Real.exp_natCast_mul, ← mul_assoc]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hns n) hL0)
      change _ * ‖A (s n) (B (s n) (v k)) - _‖ ≤ _
      set δ := ‖A (s n) (B (s n) (v k)) - (Real.exp (-(s n * lam k)) : ℂ) • v k‖ with hδ
      have h7 : (n : ℝ) * Real.exp (s n * L) ^ n * δ =
          (n * s n) * Real.exp (s n * L) ^ n * ((s n)⁻¹ * δ) := by
        have := (hs0 n).ne'
        field_simp
      rw [h7]
      have h8 : 0 ≤ (s n)⁻¹ * δ := mul_nonneg (inv_nonneg.2 (hs0 n).le) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hns n) h6 (by positivity) ht.le) h8
    have h4 : Tendsto (fun n ↦ (Real.exp (-(s n * lam k)) : ℂ) ^ n • v k) atTop (𝓝 (W (v k))) := by
      rw [hW]
      refine Tendsto.smul_const ?_ _
      have h5 : ∀ n : ℕ, (Real.exp (-(s n * lam k)) : ℂ) ^ n =
          (Real.exp (-(n * s n * lam k)) : ℂ) := fun n ↦ by
        rw [← Complex.ofReal_pow, ← Real.exp_natCast_mul]
        congr 2
        ring
      simp only [h5]
      exact (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
        ((hns'.mul_const (lam k)).neg))
    have h5 := (h1.add h3).add h4
    rw [zero_add, zero_add] at h5
    refine h5.congr fun n ↦ ?_
    change _ = ((A (s n) * B (s n)) ^ n) (A (s n) (v k))
    rw [map_sub]
    abel
  refine hcl.mem_of_tendsto (v.hasSum_repr f) (.of_forall fun F ↦ ?_)
  change Tendsto (fun n ↦ ((A (s n) * B (s n)) ^ n * A (s n)) (∑ k ∈ F, v.repr f k • v k)) atTop
    (𝓝 (W (∑ k ∈ F, v.repr f k • v k)))
  simp only [map_sum, map_smul]
  exact tendsto_finsetSum _ fun k _ ↦ (key k).const_smul _

end Formula

end LGT

end
