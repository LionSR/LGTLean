/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.HeavyDense.TraceMoments
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The hopping expansion at `β = 0` to fourth order

For a set of links in which `r` links end at every site, `N ≥ 2` and every `m`,
`ln ∫ det (1 - κ A)^m dU = -|V| (m r N / 2) κ² - |V| (m (2 r² - r) N / 4) κ⁴ + O(κ⁵)`
(`log_hoppingIntegral`). On the cubic lattice with `L ≥ 3` and `m = 2 N_f` the coefficients per site
are `-6 N_f N_c` and `-33 N_f N_c` (`log_hoppingIntegral_cubic`).

*Proof.* The eigenvalues of `A` are bounded by a constant, so the expansion of the logarithm of the
determinant has a uniform remainder. The averages of the traces are in
`LGTLean/Models/HeavyDense/TraceMoments.lean`.
-/

open Matrix MeasureTheory Finset Asymptotics Filter Topology LGT.DualWeights

namespace LGT.HeavyDense

/-! ### Eigenvalues -/

section Eigenvalues

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian)

include hA

theorem trace_pow_eq (k : ℕ) : (A ^ k).trace = ((∑ i, hA.eigenvalues i ^ k : ℝ) : ℂ) := by
  have h : A ^ k = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
      (diagonal (RCLike.ofReal ∘ hA.eigenvalues) ^ k) := by
    rw [map_pow, ← hA.spectral_theorem]
  rw [h, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
    diagonal_pow, trace_diagonal]
  push_cast
  rfl

theorem det_one_sub_smul (κ : ℝ) :
    (1 - (κ : ℂ) • A).det = ((∏ i, (1 - κ * hA.eigenvalues i) : ℝ) : ℂ) := by
  have h : 1 - (κ : ℂ) • A = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
      (diagonal fun i ↦ ((1 - κ * hA.eigenvalues i : ℝ) : ℂ)) := by
    have : (diagonal fun i ↦ ((1 - κ * hA.eigenvalues i : ℝ) : ℂ)) =
        1 - (κ : ℂ) • diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [this, map_sub, map_one, map_smul, ← hA.spectral_theorem]
  rw [h, Unitary.conjStarAlgAut_apply, det_mul_right_comm,
    mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2, one_mul, det_diagonal]
  push_cast
  rfl

end Eigenvalues

/-- The expansion of the logarithm of a product of factors `1 - κ x_i`. -/
theorem prod_eq_exp {ι : Type*} [Fintype ι] {x : ι → ℝ} {R κ : ℝ} (hx : ∀ i, |x i| ≤ R)
    (hκ : |κ| * R ≤ 1 / 2) : ∃ ρ : ℝ, |ρ| ≤ 2 * Fintype.card ι * R ^ 5 * |κ| ^ 5 ∧
      ∏ i, (1 - κ * x i) = Real.exp (-(κ * ∑ i, x i + κ ^ 2 * (∑ i, x i ^ 2) / 2 +
        κ ^ 3 * (∑ i, x i ^ 3) / 3 + κ ^ 4 * (∑ i, x i ^ 4) / 4) + ρ) := by
  have hy (i : ι) : |κ * x i| ≤ |κ| * R := by rw [abs_mul]; gcongr; exact hx i
  have hlt (i : ι) : |κ * x i| < 1 := (hy i).trans_lt (hκ.trans_lt (by norm_num))
  have hpos (i : ι) : 0 < 1 - κ * x i := by linarith [(abs_lt.mp (hlt i)).2]
  let ρ (i : ι) : ℝ := (∑ k ∈ range 4, (κ * x i) ^ (k + 1) / (k + 1)) + Real.log (1 - κ * x i)
  have hρ (i : ι) : |ρ i| ≤ 2 * R ^ 5 * |κ| ^ 5 := by
    refine (Real.abs_log_sub_add_sum_range_le (hlt i) 4).trans ?_
    have h1 : 1 / 2 ≤ 1 - |κ * x i| := by linarith [hy i]
    rw [div_le_iff₀ (by linarith)]
    have h2 : |κ * x i| ^ (4 + 1) ≤ (|κ| * R) ^ 5 := by gcongr; exact hy i
    have h3 : 0 ≤ (|κ| * R) ^ 5 := (by positivity : (0 : ℝ) ≤ |κ * x i| ^ (4 + 1)).trans h2
    have h4 : 2 * R ^ 5 * |κ| ^ 5 = 2 * (|κ| * R) ^ 5 := by ring
    rw [h4]
    nlinarith
  refine ⟨∑ i, ρ i, ?_, ?_⟩
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ ↦ hρ i).trans (le_of_eq ?_))
    rw [sum_const, card_univ, nsmul_eq_mul]; ring
  · have h : ∏ i, (1 - κ * x i) = Real.exp (∑ i, Real.log (1 - κ * x i)) := by
      rw [Real.exp_sum]
      exact prod_congr rfl fun i _ ↦ (Real.exp_log (hpos i)).symm
    rw [h]
    congr 1
    simp only [ρ, sum_range_succ, sum_range_zero, mul_sum, sum_div, ← sum_neg_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring

/-- **The logarithm of an average of exponentials**, to fourth order in `κ`. -/
theorem log_integral_exp {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {W : ℝ → Ω → ℝ} {p q : Ω → ℝ} (hW : ∀ κ, Integrable (W κ) ν) (hp : Integrable p ν)
    (hq : Integrable q ν) {a K δ : ℝ} (hδ : 0 < δ) (hpK : ∀ ω, |p ω| ≤ K) (hqK : ∀ ω, |q ω| ≤ K)
    (h : ∀ κ, |κ| ≤ δ → ∀ ω, ∃ ρ : ℝ, |ρ| ≤ K * |κ| ^ 5 ∧
      W κ ω = Real.exp (-(κ ^ 2 * a) - κ ^ 3 * p ω - κ ^ 4 * q ω + ρ))
    (hp0 : ∫ ω, p ω ∂ν = 0) :
    (fun κ ↦ Real.log (∫ ω, W κ ω ∂ν) + κ ^ 2 * a + κ ^ 4 * ∫ ω, q ω ∂ν) =O[𝓝 0]
      fun κ : ℝ ↦ κ ^ 5 := by
  have hK : 0 ≤ K := by
    obtain ⟨ω⟩ : Nonempty Ω := ν.nonempty_of_neZero
    exact (abs_nonneg _).trans (hpK ω)
  set e := ∫ ω, q ω ∂ν with he
  have heK : |e| ≤ K := by
    have := norm_integral_le_of_norm_le_const (μ := ν) (f := q) (C := K) (Eventually.of_forall hqK)
    simpa using this
  -- the average without the constant factor
  have key : ∀ κ : ℝ, |κ| ≤ δ → |κ| ≤ 1 → 3 * K * |κ| ≤ 1 / 2 →
      |Real.exp (κ ^ 2 * a) * ∫ ω, W κ ω ∂ν - 1 + κ ^ 4 * e| ≤ (K + 9 * K ^ 2) * |κ| ^ 5 := by
    intro κ h1 h2 h3
    have hk0 := abs_nonneg κ
    have hpt (ω : Ω) : |Real.exp (κ ^ 2 * a) * W κ ω - 1 + κ ^ 3 * p ω + κ ^ 4 * q ω| ≤
        (K + 9 * K ^ 2) * |κ| ^ 5 := by
      obtain ⟨ρ, hρ, hw⟩ := h κ h1 ω
      set y := -(κ ^ 3 * p ω) - κ ^ 4 * q ω + ρ with hy
      have hexp : Real.exp (κ ^ 2 * a) * W κ ω = Real.exp y := by
        rw [hw, ← Real.exp_add]; congr 1; rw [hy]; ring
      have hyb : |y| ≤ 3 * K * |κ| ^ 3 := by
        have b1 : |κ ^ 3 * p ω| ≤ K * |κ| ^ 3 := by
          rw [abs_mul, abs_pow, mul_comm]; gcongr; exact hpK ω
        have b2 : |κ ^ 4 * q ω| ≤ K * |κ| ^ 3 := by
          rw [abs_mul, abs_pow, mul_comm]
          exact mul_le_mul (hqK ω) (pow_le_pow_of_le_one hk0 h2 (by norm_num)) (by positivity) hK
        have b3 : |ρ| ≤ K * |κ| ^ 3 :=
          hρ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hk0 h2 (by norm_num)) hK)
        have c1 := abs_le.mp b1
        have c2 := abs_le.mp b2
        have c3 := abs_le.mp b3
        rw [hy, abs_le]; constructor <;> linarith
      have hy1 : |y| ≤ 1 := by
        have : 3 * K * |κ| ^ 3 ≤ 3 * K * |κ| := by
          have := pow_le_of_le_one hk0 h2 (by norm_num : 3 ≠ 0)
          gcongr
        linarith
      have b := Real.abs_exp_sub_one_sub_id_le hy1
      have hy2 : y ^ 2 ≤ 9 * K ^ 2 * |κ| ^ 5 := by
        rw [← sq_abs]
        calc |y| ^ 2 ≤ (3 * K * |κ| ^ 3) ^ 2 := by gcongr
          _ = 9 * K ^ 2 * |κ| ^ 6 := by ring
          _ ≤ 9 * K ^ 2 * |κ| ^ 5 := by
              have := pow_le_pow_of_le_one hk0 h2 (by norm_num : 5 ≤ 6)
              gcongr
      rw [hexp]
      have e1 : Real.exp y - 1 + κ ^ 3 * p ω + κ ^ 4 * q ω = (Real.exp y - 1 - y) + ρ := by
        rw [hy]; ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      linarith
    have hint : Integrable (fun ω ↦
        Real.exp (κ ^ 2 * a) * W κ ω - 1 + κ ^ 3 * p ω + κ ^ 4 * q ω) ν :=
      ((((hW κ).const_mul _).sub (integrable_const 1)).add (hp.const_mul _)).add (hq.const_mul _)
    have e2 : ∫ ω, (Real.exp (κ ^ 2 * a) * W κ ω - 1 + κ ^ 3 * p ω + κ ^ 4 * q ω) ∂ν =
        Real.exp (κ ^ 2 * a) * ∫ ω, W κ ω ∂ν - 1 + κ ^ 4 * e := by
      have f1 := integral_add ((((hW κ).const_mul (Real.exp (κ ^ 2 * a))).sub
        (integrable_const 1)).add (hp.const_mul (κ ^ 3))) (hq.const_mul (κ ^ 4))
      have f2 := integral_add (((hW κ).const_mul (Real.exp (κ ^ 2 * a))).sub
        (integrable_const 1)) (hp.const_mul (κ ^ 3))
      have f3 := integral_sub ((hW κ).const_mul (Real.exp (κ ^ 2 * a)))
        (integrable_const (μ := ν) (1 : ℝ))
      simp only [Pi.add_apply, Pi.sub_apply] at f1 f2 f3
      rw [f1, f2, f3, integral_const_mul, integral_const_mul, integral_const_mul, hp0]
      simp [he]
    rw [← e2]
    have := norm_integral_le_of_norm_le_const (μ := ν)
      (f := fun ω ↦ Real.exp (κ ^ 2 * a) * W κ ω - 1 + κ ^ 3 * p ω + κ ^ 4 * q ω)
      (Eventually.of_forall hpt)
    simpa using this
  -- the logarithm
  refine IsBigO.of_bound ((K + 9 * K ^ 2) + 2 * (K + (K + 9 * K ^ 2)) ^ 2) ?_
  set C := K + 9 * K ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hsmall : ∀ᶠ κ : ℝ in 𝓝 0, |κ| ≤ δ ∧ |κ| ≤ 1 ∧ 3 * K * |κ| ≤ 1 / 2 ∧ (K + C) * |κ| ≤ 1 / 2 :=
      by
    have t : Tendsto (fun κ : ℝ ↦ |κ|) (𝓝 0) (𝓝 0) := by simpa using continuous_abs.tendsto (0 : ℝ)
    have t1 := t.const_mul (3 * K)
    have t2 := t.const_mul (K + C)
    rw [mul_zero] at t1 t2
    filter_upwards [t.eventually_le_const hδ, t.eventually_le_const one_pos,
      t1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
      t2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with κ a b c d using ⟨a, b, c, d⟩
  filter_upwards [hsmall] with κ ⟨h1, h2, h3, h4⟩
  have hk0 := abs_nonneg κ
  have hb := key κ h1 h2 h3
  set E := Real.exp (κ ^ 2 * a) * ∫ ω, W κ ω ∂ν with hE
  have hw : |1 - E| ≤ (K + C) * |κ| ^ 4 := by
    have b1 : |κ ^ 4 * e| ≤ K * |κ| ^ 4 := by
      rw [abs_mul, abs_pow, mul_comm]; gcongr
    have b2 : C * |κ| ^ 5 ≤ C * |κ| ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hk0 h2 (by norm_num)) hC0
    have c1 := abs_le.mp b1
    have c2 := abs_le.mp (hb.trans b2)
    rw [abs_le]; constructor <;> linarith
  have hw2 : |1 - E| ≤ 1 / 2 := by
    refine hw.trans (le_trans ?_ h4)
    have := pow_le_of_le_one hk0 h2 (by norm_num : 4 ≠ 0)
    gcongr
  have hEpos : 0 < E := by linarith [(abs_le.mp hw2).2]
  have hlog : Real.log (∫ ω, W κ ω ∂ν) + κ ^ 2 * a = Real.log E := by
    have hi : ∫ ω, W κ ω ∂ν ≠ 0 := by
      intro h; rw [hE, h, mul_zero] at hEpos; exact lt_irrefl _ hEpos
    rw [hE, Real.log_mul (Real.exp_pos _).ne' hi, Real.log_exp]; ring
  have hl := Real.abs_log_sub_add_sum_range_le (x := 1 - E) (hw2.trans_lt (by norm_num)) 1
  simp only [sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, sub_sub_cancel] at hl
  have hl2 : |1 - E + Real.log E| ≤ 2 * (K + C) ^ 2 * |κ| ^ 5 := by
    refine hl.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have s1 : |1 - E| ^ (1 + 1) ≤ ((K + C) * |κ| ^ 4) ^ 2 := by gcongr
    have s2 : ((K + C) * |κ| ^ 4) ^ 2 ≤ (K + C) ^ 2 * |κ| ^ 5 := by
      have := pow_le_pow_of_le_one hk0 h2 (by norm_num : 5 ≤ 8)
      calc ((K + C) * |κ| ^ 4) ^ 2 = (K + C) ^ 2 * |κ| ^ 8 := by ring
        _ ≤ _ := by gcongr
    have s3 : 0 ≤ (K + C) ^ 2 * |κ| ^ 5 := by positivity
    nlinarith
  rw [hlog, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  have c1 := abs_le.mp hl2
  have c2 := abs_le.mp hb
  rw [abs_le]
  constructor <;> nlinarith

/-! ### The expansion -/

section Expansion

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {r N : ℕ}

/-- `∫ det (1 - κ A)^m dU`, the integral over the links in the Haar measure of `SU(N)`. The
determinant is real, since `A` is Hermitian (`det_one_sub_smul`). -/
noncomputable def hoppingIntegral (G : LinkSet V E r) (N m : ℕ) (κ : ℝ) : ℝ :=
  ∫ u, ((1 - (κ : ℂ) • hopping G u).det.re) ^ m ∂linkHaar E N

/-- `r N |V|`, the value of `Tr A²`. -/
noncomputable def traceSq (V : Type*) [Fintype V] (r N : ℕ) : ℝ := r * Fintype.card V * N

theorem traceSq_nonneg (V : Type*) [Fintype V] (r N : ℕ) : 0 ≤ traceSq V r N := by
  unfold traceSq; positivity

variable [DecidableEq E]

theorem sum_eigenvalues_sq (G : LinkSet V E r) (u : E → SU N) :
    ∑ i, (hopping_isHermitian G u).eigenvalues i ^ 2 = traceSq V r N := by
  have h1 := trace_pow_eq (hopping_isHermitian G u) 2
  rw [trace_hopping_sq] at h1
  refine (Complex.ofReal_injective (Eq.trans ?_ h1)).symm
  unfold traceSq; push_cast; rfl

omit [DecidableEq E] in
theorem sum_eigenvalues (G : LinkSet V E r) (u : E → SU N) :
    ∑ i, (hopping_isHermitian G u).eigenvalues i = 0 := by
  have h1 := trace_pow_eq (hopping_isHermitian G u) 1
  rw [pow_one, trace_hopping] at h1
  simp only [pow_one] at h1
  exact_mod_cast h1.symm

theorem abs_eigenvalues_le (G : LinkSet V E r) (u : E → SU N) (i : V × Fin N) :
    |(hopping_isHermitian G u).eigenvalues i| ≤ 1 + traceSq V r N := by
  have ha := traceSq_nonneg V r N
  have h1 : (hopping_isHermitian G u).eigenvalues i ^ 2 ≤ traceSq V r N := by
    rw [← sum_eigenvalues_sq G u]
    exact single_le_sum (f := fun i ↦ (hopping_isHermitian G u).eigenvalues i ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ i)
  refine abs_le_of_sq_le_sq (h1.trans ?_) (by linarith)
  nlinarith

/-- The bound for the remainder. -/
noncomputable def bound (V : Type*) [Fintype V] (r N m : ℕ) : ℝ :=
  2 * m * (Fintype.card (V × Fin N) * (1 + traceSq V r N) ^ 5)

theorem abs_trace_le (G : LinkSet V E r) (u : E → SU N) (m : ℕ) {k : ℕ} (hk : k ≤ 5) {c : ℝ}
    (hc : 1 ≤ c) : |m * (hopping G u ^ k).trace.re / c| ≤ bound V r N m := by
  have ha := traceSq_nonneg V r N
  have h : |(hopping G u ^ k).trace.re| ≤
      Fintype.card (V × Fin N) * (1 + traceSq V r N) ^ 5 := by
    rw [trace_pow_eq (hopping_isHermitian G u) k, Complex.ofReal_re]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ ↦ (1 + traceSq V r N) ^ 5)
      fun i _ ↦ ?_).trans (le_of_eq (by simp)))
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_eigenvalues_le G u i) k).trans
      (pow_le_pow_right₀ (by linarith) hk)
  have h1 : (m : ℝ) * |(hopping G u ^ k).trace.re| ≤
      m * (Fintype.card (V × Fin N) * (1 + traceSq V r N) ^ 5) := by gcongr
  have h2 : 0 ≤ (m : ℝ) * |(hopping G u ^ k).trace.re| := by positivity
  rw [abs_div, abs_mul, Nat.abs_cast, abs_of_pos (by linarith : 0 < c)]
  refine (div_le_self h2 hc).trans (h1.trans ?_)
  unfold bound
  nlinarith

/-- The determinant of one configuration, with a uniform remainder. -/
theorem det_pow_eq (G : LinkSet V E r) (m : ℕ) {κ : ℝ} (hκ : |κ| ≤ 1 / (2 * (1 + traceSq V r N)))
    (u : E → SU N) : ∃ ρ : ℝ, |ρ| ≤ bound V r N m * |κ| ^ 5 ∧
      ((1 - (κ : ℂ) • hopping G u).det.re) ^ m = Real.exp (-(κ ^ 2 * (m * traceSq V r N / 2)) -
        κ ^ 3 * (m * (hopping G u ^ 3).trace.re / 3) -
        κ ^ 4 * (m * (hopping G u ^ 4).trace.re / 4) + ρ) := by
  have ha := traceSq_nonneg V r N
  obtain ⟨ρ, h1, h2⟩ := prod_eq_exp (abs_eigenvalues_le G u) (κ := κ) (by
    rw [le_div_iff₀ (by positivity)] at hκ; linarith)
  refine ⟨m * ρ, ?_, ?_⟩
  · rw [abs_mul, Nat.abs_cast]
    calc (m : ℝ) * |ρ| ≤ m * (2 * Fintype.card (V × Fin N) * (1 + traceSq V r N) ^ 5 *
          |κ| ^ 5) := by gcongr
      _ = bound V r N m * |κ| ^ 5 := by unfold bound; ring
  · rw [det_one_sub_smul (hopping_isHermitian G u), Complex.ofReal_re, h2, ← Real.exp_nat_mul,
      sum_eigenvalues, sum_eigenvalues_sq, trace_pow_eq (hopping_isHermitian G u) 3,
      trace_pow_eq (hopping_isHermitian G u) 4, Complex.ofReal_re, Complex.ofReal_re]
    congr 1
    ring

omit [DecidableEq E] in
theorem continuous_trace_pow (G : LinkSet V E r) (k : ℕ) :
    Continuous fun u : E → SU N ↦ (hopping G u ^ k).trace :=
  ((continuous_hopping G).pow k).matrix_trace

omit [DecidableEq E] in
theorem integrable_real {f : (E → SU N) → ℝ} (hf : Continuous f) :
    Integrable f (linkHaar E N) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

omit [DecidableEq E] in
theorem integral_trace_re (G : LinkSet V E r) (m k : ℕ) (c : ℝ) :
    ∫ u, m * (hopping G u ^ k).trace.re / c ∂linkHaar E N =
      m * (∫ u, (hopping G u ^ k).trace ∂linkHaar E N).re / c := by
  rw [integral_div, integral_const_mul]
  congr 2
  exact integral_re (integrable_of_continuous (continuous_trace_pow G k))

omit [DecidableEq E] in
theorem continuous_det_pow (G : LinkSet V E r) (m : ℕ) (κ : ℝ) :
    Continuous fun u : E → SU N ↦ ((1 - (κ : ℂ) • hopping G u).det.re) ^ m := by
  have h0 : Continuous fun u : E → SU N ↦ 1 - (κ : ℂ) • hopping G u :=
    continuous_const.sub ((continuous_hopping G).const_smul (κ : ℂ))
  have h : Continuous fun u : E → SU N ↦ (1 - (κ : ℂ) • hopping G u).det := h0.matrix_det
  exact (Complex.continuous_re.comp h).pow m

omit [DecidableEq E] in
/-- **The hopping expansion to fourth order**: for every number of links `r` at a site and `N ≥ 2`,
`ln ∫ det (1 - κ A)^m dU = -|V| (m r N / 2) κ² - |V| (m (2 r² - r) N / 4) κ⁴ + O(κ⁵)`. -/
theorem log_hoppingIntegral (G : LinkSet V E r) (hN : 2 ≤ N) (m : ℕ) :
    (fun κ ↦ Real.log (hoppingIntegral G N m κ) + κ ^ 2 * (m * traceSq V r N / 2) +
      κ ^ 4 * (m * ((2 * r ^ 2 - r) * Fintype.card V * N) / 4)) =O[𝓝 0] fun κ : ℝ ↦ κ ^ 5 := by
  classical
  have ha := traceSq_nonneg V r N
  have h3 : ∫ u, m * (hopping G u ^ 3).trace.re / 3 ∂linkHaar E N = 0 := by
    rw [integral_trace_re, integral_trace_cube G hN]; simp
  have h4 : ∫ u, m * (hopping G u ^ 4).trace.re / 4 ∂linkHaar E N =
      m * ((2 * r ^ 2 - r) * Fintype.card V * N) / 4 := by
    rw [integral_trace_re, integral_trace_fourth G hN]
    have : ((2 * (r : ℂ) ^ 2 - r) * Fintype.card V * N) =
        (((2 * r ^ 2 - r) * Fintype.card V * N : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  have hc (k : ℕ) (c : ℝ) : Continuous fun u : E → SU N ↦ m * (hopping G u ^ k).trace.re / c := by
    have := continuous_trace_pow (N := N) G k
    fun_prop
  have hmain := log_integral_exp (ν := linkHaar E N) (K := bound V r N m)
    (δ := 1 / (2 * (1 + traceSq V r N))) (fun κ ↦ integrable_real (continuous_det_pow G m κ))
    (integrable_real (hc 3 3)) (integrable_real (hc 4 4)) (by positivity)
    (fun u ↦ abs_trace_le G u m (by norm_num) (by norm_num))
    (fun u ↦ abs_trace_le G u m (by norm_num) (by norm_num)) (fun κ hκ u ↦ det_pow_eq G m hκ u) h3
  rw [h4] at hmain
  exact hmain

end Expansion

/-! ### One time slice of the lattice -/

/-- The spatial links of a periodic lattice with `L³` sites, `L ≥ 3`. -/
def cubic (L : ℕ) [NeZero L] (hL : 3 ≤ L) : LinkSet (Fin 3 → ZMod L)
    ((Fin 3 → ZMod L) × Fin 3) 6 where
  src e := e.1
  tgt e := e.1 + Pi.single e.2 1
  ne e h := by
    have : Fact (1 < L) := ⟨by omega⟩
    have := congrFun h e.2
    simp at this
  inj := by
    have : Fact (1 < L) := ⟨by omega⟩
    have h2 : (1 : ZMod L) + 1 ≠ 0 := by
      intro h
      have h3 : ((2 : ℕ) : ZMod L) = 0 := by push_cast; rw [← h]; norm_num
      rw [ZMod.natCast_eq_zero_iff] at h3
      exact absurd (Nat.le_of_dvd (by norm_num) h3) (by omega)
    have hs (i j : Fin 3) (h : (Pi.single i 1 : Fin 3 → ZMod L) = Pi.single j 1) : i = j := by
      by_contra hij
      have := congrFun h i
      simp [Pi.single_eq_of_ne hij] at this
    have ho (i j : Fin 3) (x : Fin 3 → ZMod L) (h : x + Pi.single i 1 + Pi.single j 1 = x) :
        False := by
      have h' := congrFun h i
      by_cases hij : i = j
      · subst hij; simp [add_assoc, h2] at h'
      · simp [Pi.single_eq_of_ne hij] at h'
    rintro ⟨⟨x, i⟩, _ | _⟩ ⟨⟨y, j⟩, _ | _⟩ h h'
    · simp only [Bool.cond_false] at h h'
      subst h'
      rw [hs i j (add_left_cancel h)]
    · simp only [Bool.cond_false, Bool.cond_true] at h h'
      exact (ho i j x (by rw [h, ← h'])).elim
    · simp only [Bool.cond_false, Bool.cond_true] at h h'
      exact (ho i j x (by rw [h', ← h])).elim
    · simp only [Bool.cond_true] at h h'
      subst h
      rw [hs i j (add_left_cancel h')]
  regular x := by
    have : ({d : ((Fin 3 → ZMod L) × Fin 3) × Bool |
        cond d.2 d.1.1 (d.1.1 + Pi.single d.1.2 1) = x} : Finset _) =
        (univ : Finset (Fin 3 × Bool)).image fun d ↦
          ((cond d.2 x (x - Pi.single d.1 1), d.1), d.2) := by
      ext ⟨⟨y, i⟩, b⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, Prod.exists, Prod.mk.injEq]
      constructor
      · intro h
        refine ⟨i, b, ⟨⟨?_, rfl⟩, rfl⟩⟩
        cases b
        · exact (eq_sub_of_add_eq h).symm
        · exact h.symm
      · rintro ⟨i', b', ⟨⟨h1, rfl⟩, rfl⟩⟩
        cases b'
        · rw [← h1]; exact sub_add_cancel _ _
        · exact h1.symm
    rw [this, card_image_of_injective]
    · rfl
    · rintro ⟨i, b⟩ ⟨j, b'⟩ h
      simp only [Prod.mk.injEq] at h
      rw [h.1.2, h.2]

/-- **The exact coefficients on the cubic lattice.** For `SU(N_c)` with `N_c ≥ 2`, `N_f` flavors
and a periodic lattice with `L³` sites, `L ≥ 3`:
`L⁻³ ln ∫ det (1 - κ A)^{2 N_f} dU = -6 N_f N_c κ² - 33 N_f N_c κ⁴ + O(κ⁵)`. -/
theorem log_hoppingIntegral_cubic (L : ℕ) [NeZero L] (hL : 3 ≤ L) {Nc : ℕ} (hN : 2 ≤ Nc)
    (Nf : ℕ) : (fun κ ↦ Real.log (hoppingIntegral (cubic L hL) Nc (2 * Nf) κ) / L ^ 3 -
      (-(6 * Nf * Nc) * κ ^ 2 - 33 * Nf * Nc * κ ^ 4)) =O[𝓝 0] fun κ : ℝ ↦ κ ^ 5 := by
  have h := (log_hoppingIntegral (cubic L hL) hN (2 * Nf)).const_mul_left (((L : ℝ) ^ 3)⁻¹)
  refine h.congr_left fun κ ↦ ?_
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
  have hcard : (Fintype.card (Fin 3 → ZMod L) : ℝ) = L ^ 3 := by simp [ZMod.card]
  rw [traceSq, hcard]
  push_cast
  field_simp
  ring

end LGT.HeavyDense
