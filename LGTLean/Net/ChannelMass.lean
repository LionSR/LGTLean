/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CorrelationFilter

/-!
# The mass in the channel of a vector as the limit of decreasing upper bounds

Let `V t = e^{-itA}` be a unitary group, `v ≠ 0` a vector and `K_v` the closed subspace spanned by
the orbit `V t v` (`ManyBody.UnitaryFlow.orbitSpace`). The **mass in the channel of `v`** is the
largest `D ≥ 0` with `D ‖x‖ ≤ ‖A x‖` for all `x ∈ K_v` in the domain
(`ManyBody.UnitaryFlow.channelMass`). For `A ≥ 0` it is the bottom of the spectrum of `A` on `K_v`,
the lowest energy that occurs in `v`.

For a rate `μ > 0` let `a_n = ‖S^n v‖²` be the averages of the correlation function
`⟨v, V t v⟩` of `LGTLean.Net.CorrelationFilter`, with `S = (1 + iA/μ)⁻¹`, and

`m_n = μ ((a_0 / a_n)^{1/n} - 1)^{1/2}`   (`ManyBody.UnitaryFlow.massBound`).

* `ManyBody.UnitaryFlow.massBound_succ_le`: the numbers `m_n`, `n ≥ 1`, decrease;
* `ManyBody.UnitaryFlow.channelMass_le_massBound`: each of them is an upper bound for the mass in
  the channel of `v`;
* `ManyBody.UnitaryFlow.tendsto_massBound`: they converge to it. **There is no assumption on the
  overlap of `v` with the lowest energies**; only the rate of the convergence depends on it.

*Proof.* The operator `S` is normal, so `‖S x‖² ≤ ‖x‖ ‖S² x‖`, and the sequence `‖S^n x‖²` is
logarithmically convex. Therefore `(a_n / a_0)^{1/n}` increases, to a number `r ≤ 1`, and
`(‖S x‖²/‖x‖²)^n ≤ ‖S^n x‖²/‖x‖²` for every `x`. For a finite combination `x` of the vectors `V t v`
the right side is at most `C a_n ≤ C' r^n`, so `‖S x‖² ≤ r ‖x‖²`, on all of `K_v` by continuity.
This is the bound `‖A x‖² ≥ μ² (1/r - 1) ‖x‖²`. No spectral measure is used.

**The accuracy.** `a_n` decreases exponentially in `n`, so that an approximate value of `a_n` gives
`m_n` only if its error is small against an exponentially small number.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

/-! ### Logarithmically convex sequences -/

section LogConvex

variable {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hc : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2))
include ha hc

/-- `a_n^{n+1} ≤ a_0 a_{n+1}^n` for a logarithmically convex sequence of positive numbers. -/
theorem pow_succ_le_of_logConvex (n : ℕ) : a n ^ (n + 1) ≤ a 0 * a (n + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ha n
    have h2 := ha (n + 1)
    have h3 : a (n + 1) ^ (2 * (n + 1)) ≤ a n ^ (n + 1) * a (n + 2) ^ (n + 1) := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hc n) _
    have h4 : a (n + 1) ^ n * a (n + 1) ^ (n + 1 + 1) ≤
        a (n + 1) ^ n * (a 0 * a (n + 1 + 1) ^ (n + 1)) := by
      calc _ = a (n + 1) ^ (2 * (n + 1)) := by ring
        _ ≤ a n ^ (n + 1) * a (n + 2) ^ (n + 1) := h3
        _ ≤ (a 0 * a (n + 1) ^ n) * a (n + 2) ^ (n + 1) :=
            mul_le_mul_of_nonneg_right ih (pow_nonneg (ha _).le _)
        _ = _ := by ring
    exact le_of_mul_le_mul_left h4 (pow_pos h2 _)

/-- The numbers `(a_n / a_0)^{1/n}` increase. -/
theorem rpow_le_succ_of_logConvex {n : ℕ} (hn : n ≠ 0) :
    (a n / a 0) ^ (1 / n : ℝ) ≤ (a (n + 1) / a 0) ^ (1 / (n + 1 : ℕ) : ℝ) := by
  have h0 := ha 0
  have h1 : 0 < a n / a 0 := div_pos (ha n) h0
  have h2 : 0 < a (n + 1) / a 0 := div_pos (ha _) h0
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h3 : (a n / a 0) ^ (n + 1) ≤ (a (n + 1) / a 0) ^ n := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ a 0 * a (n + 1) ^ n * a 0 ^ n := by
          gcongr
          exact pow_succ_le_of_logConvex ha hc n
      _ = _ := by ring
  have h4 := Real.rpow_le_rpow (by positivity) h3
    (by positivity : (0 : ℝ) ≤ 1 / (n * (n + 1 : ℕ)))
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h1.le, ← Real.rpow_mul h2.le]
    at h4
  convert h4 using 2 <;> · push_cast; field_simp

/-- `(a_1 / a_0)^n ≤ a_n / a_0`. -/
theorem pow_le_of_logConvex (n : ℕ) : (a 1 / a 0) ^ n ≤ a n / a 0 := by
  have h0 := ha 0
  have hq : ∀ n, a 1 / a 0 ≤ a (n + 1) / a n := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      refine ih.trans ?_
      rw [div_le_div_iff₀ (ha _) (ha _)]
      nlinarith [hc n]
  induction n with
  | zero => rw [pow_zero, div_self h0.ne']
  | succ n ih =>
    have h1 := ha n
    have h2 := ha 1
    calc _ = (a 1 / a 0) ^ n * (a 1 / a 0) := pow_succ _ _
      _ ≤ a n / a 0 * (a (n + 1) / a n) :=
          mul_le_mul ih (hq n) (div_pos h2 h0).le (div_pos h1 h0).le
      _ = _ := by field_simp

end LogConvex

namespace UnitaryFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (V : UnitaryFlow E)

/-! ### The iterated averages -/

/-- **The closed subspace spanned by the orbit** of a vector. -/
def orbitSpace (v : E) : Submodule ℂ E :=
  (Submodule.span ℂ (range fun t ↦ V t v)).topologicalClosure

/-- The numbers `D ≥ 0` with `D ‖x‖ ≤ ‖A x‖` on the space of the orbit of `v`. -/
def channelBounds (v : E) : Set ℝ :=
  {D | 0 ≤ D ∧ ∀ x y, (x, y) ∈ V.generator.graph → x ∈ V.orbitSpace v → D * ‖x‖ ≤ ‖y‖}

/-- **The mass in the channel of `v`**: the largest `D ≥ 0` with `D ‖x‖ ≤ ‖A x‖` on the closed
subspace spanned by the orbit of `v`. -/
def channelMass (v : E) : ℝ := sSup (V.channelBounds v)

/-- **The upper bound for the mass** from the average over `n` exponential times of rate `μ`. -/
def massBound (μ : ℝ) (v : E) (n : ℕ) : ℝ :=
  μ * √((‖v‖ ^ 2 / ‖V.average (waitingTime μ n) v‖ ^ 2) ^ (1 / n : ℝ) - 1)

variable {V} {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ} {v : E}

theorem self_mem_orbitSpace (v : E) : v ∈ V.orbitSpace v :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, V.map_zero v⟩)

variable [CompleteSpace E]

omit [CompleteSpace E] in
theorem average_add (x y : E) : V.average ν (x + y) = V.average ν x + V.average ν y := by
  simp only [average, map_add]
  exact integral_add (integrable_orbit x) (integrable_orbit y)

omit [CompleteSpace E] [IsProbabilityMeasure ν] in
theorem average_smul (z : ℂ) (x : E) : V.average ν (z • x) = z • V.average ν x := by
  simp only [average, map_smul]
  exact integral_smul _ _

theorem average_apply_flow (s : ℝ) (x : E) : V.average ν (V s x) = V s (V.average ν x) := by
  rw [average, average]
  refine Eq.trans (integral_congr_ae (.of_forall fun t ↦ ?_))
    ((V s).toContinuousLinearMap.integral_comp_comm (integrable_orbit x))
  change V t (V s x) = V s (V t x)
  rw [← V.map_add, ← V.map_add, add_comm]

/-- The average of a vector of a closed preserved subspace is in this subspace. -/
theorem average_mem {K : Submodule ℂ E} (hK : IsClosed (K : Set E)) (hV : V.Preserves K) {x : E}
    (hx : x ∈ K) : V.average ν x ∈ K := by
  have : CompleteSpace K := hK.completeSpace_coe
  have h1 : K.starProjection (V.average ν x) = V.average ν x := by
    rw [average, ← K.starProjection.integral_comp_comm (integrable_orbit x)]
    exact integral_congr_ae (.of_forall fun t ↦
      Submodule.starProjection_eq_self_iff.2 (hV t x hx))
  exact Submodule.starProjection_eq_self_iff.1 h1

omit [CompleteSpace E] in
theorem preserves_orbitSpace (v : E) : V.Preserves (V.orbitSpace v) := fun s x hx ↦ by
  have h1 : Submodule.span ℂ (range fun t ↦ V t v) ≤
      (V.orbitSpace v).comap (V s).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨t, rfl⟩
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨s + t, ?_⟩)
    exact V.map_add s t v
  exact closure_minimal (s := (Submodule.span ℂ (range fun t ↦ V t v) : Set E)) h1
    ((Submodule.isClosed_topologicalClosure _).preimage (V s).continuous) hx

/-- **`‖S x‖² ≤ ‖x‖ ‖S² x‖`** for the average `S` over an exponential time. -/
theorem norm_average_expMeasure_sq_le (hμ : 0 < μ) (w : E) :
    ‖V.average (expMeasure μ) w‖ ^ 2 ≤
      ‖w‖ * ‖V.average (expMeasure μ) (V.average (expMeasure μ) w)‖ := by
  have key : ∀ w, ∃ y, (V.average (expMeasure μ) w, y) ∈ V.generator.graph ∧
      w = V.average (expMeasure μ) w + (Complex.I * (μ : ℂ)⁻¹) • y := fun w ↦ by
    have hz : 0 < ((μ : ℝ) : ℂ).re := by simpa using hμ
    have hμ0 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ.ne'
    have h1 := V.generator.graph.smul_mem (μ : ℂ) (laplace_mem_graph (V := V) hz w)
    rw [Prod.smul_mk, ← average_expMeasure hμ] at h1
    refine ⟨_, h1, ?_⟩
    have h3 : Complex.I * (μ : ℂ)⁻¹ * μ * Complex.I = -1 := by
      field_simp
      exact Complex.I_sq
    rw [smul_smul, smul_smul, h3, neg_one_smul, neg_sub, add_sub_cancel]
  obtain ⟨y, hy, hw⟩ := key w
  set x := V.average (expMeasure μ) w
  obtain ⟨z, hz, hx⟩ := key x
  set u := V.average (expMeasure μ) x
  set κ : ℂ := Complex.I * (μ : ℂ)⁻¹ with hκ
  have hκc : (starRingEnd ℂ) κ = -κ := by
    rw [hκ, map_mul, Complex.conj_I, map_inv₀, Complex.conj_ofReal, neg_mul]
  -- the vector `(1 - iA/μ) x`
  have h1 : ⟪u, x - κ • y⟫_ℂ = ⟪x, x⟫_ℂ := by
    have h2 : ⟪u, y⟫_ℂ = ⟪z, x⟫_ℂ := (V.inner_generator hz hy).symm
    conv_rhs => rw [show ⟪x, x⟫_ℂ = ⟪u + κ • z, x⟫_ℂ by rw [← hx]]
    rw [inner_sub_right, inner_smul_right, inner_add_left, inner_smul_left, hκc, h2]
    ring
  have h2 : (⟪x, κ • y⟫_ℂ).re = 0 := by
    rw [inner_smul_right, hκ, ← Complex.ofReal_inv, mul_assoc, Complex.I_mul_re,
      Complex.im_ofReal_mul, im_inner_eq_zero hy, mul_zero, neg_zero]
  have h3 : ‖x - κ • y‖ = ‖w‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    conv_rhs => rw [hw]
    rw [@norm_sub_sq ℂ, @norm_add_sq ℂ]
    change _ - 2 * (⟪x, κ • y⟫_ℂ).re + _ = _ + 2 * (⟪x, κ • y⟫_ℂ).re + _
    rw [h2]
    ring
  have h4 : ‖x‖ ^ 2 = ‖⟪u, x - κ • y⟫_ℂ‖ := by
    rw [h1, inner_self_eq_norm_sq_to_K, norm_pow]
    simp
  rw [h4, mul_comm, ← h3]
  exact norm_inner_le_norm _ _

theorem average_waitingTime_succ (hμ : 0 < μ) (n : ℕ) (x : E) :
    V.average (waitingTime μ (n + 1)) x =
      V.average (expMeasure μ) (V.average (waitingTime μ n) x) := by
  have := isProbabilityMeasure_expMeasure hμ
  have := isProbabilityMeasure_waitingTime hμ n
  rw [waitingTime, average_conv]

/-- The averages do not vanish. -/
theorem average_waitingTime_ne_zero (hμ : 0 < μ) (hv : v ≠ 0) (n : ℕ) :
    V.average (waitingTime μ n) v ≠ 0 := by
  induction n with
  | zero => rwa [waitingTime, average_dirac_zero]
  | succ n ih =>
    rw [average_waitingTime_succ hμ]
    intro h0
    obtain ⟨y, hy, h1⟩ := norm_sq_eq_average_expMeasure (V := V) hμ (V.average (waitingTime μ n) v)
    rw [h0] at hy h1
    have h2 : y = 0 := V.generator.graph_fst_eq_zero_snd hy rfl
    rw [h2, norm_zero] at h1
    exact ih (norm_eq_zero.1 (by simpa using h1))

theorem averages_pos (hμ : 0 < μ) (hv : v ≠ 0) (n : ℕ) :
    0 < ‖V.average (waitingTime μ n) v‖ ^ 2 :=
  pow_pos (norm_pos_iff.2 (average_waitingTime_ne_zero hμ hv n)) 2

/-- **The averages of a correlation function are logarithmically convex.** -/
theorem averages_logConvex (hμ : 0 < μ) (v : E) (n : ℕ) :
    (‖V.average (waitingTime μ (n + 1)) v‖ ^ 2) ^ 2 ≤
      ‖V.average (waitingTime μ n) v‖ ^ 2 * ‖V.average (waitingTime μ (n + 2)) v‖ ^ 2 := by
  rw [average_waitingTime_succ hμ (n + 1), average_waitingTime_succ hμ n, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (norm_average_expMeasure_sq_le hμ _) 2

/-! ### The upper bounds -/

private theorem averages_zero (v : E) : ‖V.average (waitingTime μ 0) v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [waitingTime, average_dirac_zero]

/-- The rate `r_n = (a_n / a_0)^{1/n}`. -/
private def decay (V : UnitaryFlow E) (μ : ℝ) (v : E) (n : ℕ) : ℝ :=
  (‖V.average (waitingTime μ n) v‖ ^ 2 / ‖v‖ ^ 2) ^ (1 / n : ℝ)

private theorem decay_pos (hμ : 0 < μ) (hv : v ≠ 0) (n : ℕ) : 0 < V.decay μ v n :=
  Real.rpow_pos_of_pos (div_pos (averages_pos hμ hv n) (pow_pos (norm_pos_iff.2 hv) 2)) _

omit [CompleteSpace E] in
private theorem decay_le_one (hμ : 0 < μ) (v : E) (n : ℕ) : V.decay μ v n ≤ 1 := by
  have := isProbabilityMeasure_waitingTime hμ n
  refine Real.rpow_le_one (by positivity) (div_le_one_of_le₀ ?_ (by positivity)) (by positivity)
  gcongr
  exact norm_average_le v

private theorem decay_le_succ (hμ : 0 < μ) (hv : v ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    V.decay μ v n ≤ V.decay μ v (n + 1) := by
  have h1 := rpow_le_succ_of_logConvex (averages_pos (V := V) hμ hv) (averages_logConvex hμ v) hn
  rwa [averages_zero] at h1

private theorem massBound_eq (hμ : 0 < μ) (hv : v ≠ 0) (n : ℕ) :
    V.massBound μ v n = μ * √((V.decay μ v n)⁻¹ - 1) := by
  have h1 := (averages_pos (V := V) hμ hv n).le
  rw [massBound, decay, ← Real.inv_rpow (by positivity), inv_div]

omit [CompleteSpace E] in
theorem massBound_nonneg (hμ : 0 < μ) (n : ℕ) : 0 ≤ V.massBound μ v n := by
  rw [massBound]; positivity

/-- **The upper bounds decrease.** -/
theorem massBound_succ_le (hμ : 0 < μ) (hv : v ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    V.massBound μ v (n + 1) ≤ V.massBound μ v n := by
  rw [massBound_eq hμ hv, massBound_eq hμ hv]
  have h1 := decay_pos (V := V) hμ hv n
  have h2 := decay_le_succ (V := V) hμ hv hn
  gcongr

/-- `D ≤ m_n` for every bound `D` of the generator on the space of the orbit. -/
theorem le_massBound (hμ : 0 < μ) (hv : v ≠ 0) {D : ℝ} (hD : D ∈ V.channelBounds v) {n : ℕ}
    (hn : n ≠ 0) : D ≤ V.massBound μ v n := by
  obtain ⟨hD0, hD1⟩ := hD
  have hcl : IsClosed (V.orbitSpace v : Set E) := Submodule.isClosed_topologicalClosure _
  have hK := preserves_orbitSpace (V := V) v
  have h1 : ∀ n, ‖V.average (waitingTime μ n) v‖ ^ 2 * (1 + D ^ 2 / μ ^ 2) ^ n ≤ ‖v‖ ^ 2 := by
    intro n
    induction n with
    | zero => rw [averages_zero, pow_zero, mul_one]
    | succ n ih =>
      have := isProbabilityMeasure_expMeasure hμ
      have := isProbabilityMeasure_waitingTime hμ n
      rw [average_waitingTime_succ hμ]
      set w := V.average (waitingTime μ n) v
      have hw : w ∈ V.orbitSpace v := average_mem hcl hK (self_mem_orbitSpace v)
      obtain ⟨y, hy, h1⟩ := norm_sq_eq_average_expMeasure (V := V) hμ w
      have h2 := hD1 _ _ hy (average_mem hcl hK hw)
      set x := V.average (expMeasure μ) w
      have h3 : ‖x‖ ^ 2 * (1 + D ^ 2 / μ ^ 2) ≤ ‖w‖ ^ 2 := by
        rw [h1]
        have h4 : (D * ‖x‖) ^ 2 / μ ^ 2 ≤ ‖y‖ ^ 2 / μ ^ 2 := by gcongr
        calc _ = ‖x‖ ^ 2 + (D * ‖x‖) ^ 2 / μ ^ 2 := by ring
          _ ≤ _ := by gcongr
      calc _ = ‖x‖ ^ 2 * (1 + D ^ 2 / μ ^ 2) * (1 + D ^ 2 / μ ^ 2) ^ n := by ring
        _ ≤ ‖w‖ ^ 2 * (1 + D ^ 2 / μ ^ 2) ^ n := by gcongr
        _ ≤ _ := ih
  have h2 := averages_pos (V := V) hμ hv n
  have h3 : 1 + D ^ 2 / μ ^ 2 ≤
      (‖v‖ ^ 2 / ‖V.average (waitingTime μ n) v‖ ^ 2) ^ (1 / n : ℝ) := by
    have h4 : (1 + D ^ 2 / μ ^ 2) ^ n ≤ ‖v‖ ^ 2 / ‖V.average (waitingTime μ n) v‖ ^ 2 := by
      rw [le_div_iff₀ h2, mul_comm]
      exact h1 n
    have h5 := Real.rpow_le_rpow (by positivity) h4 (by positivity : (0 : ℝ) ≤ 1 / n)
    rwa [one_div, Real.pow_rpow_inv_natCast (by positivity) hn, ← one_div] at h5
  rw [massBound, ← div_le_iff₀' hμ]
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow]
  linarith

/-- **The averages of the vectors of the orbit space**: if `(a_n/a_0)^{1/n} ≤ r` for all `n ≥ 1`,
then `‖S x‖² ≤ r ‖x‖²` on the closed subspace spanned by the orbit. -/
private theorem norm_average_sq_le_of_mem (hμ : 0 < μ) (hv : v ≠ 0) {r : ℝ} (hr : 0 < r)
    (h : ∀ n ≠ 0, V.decay μ v n ≤ r) {x : E} (hx : x ∈ V.orbitSpace v) :
    ‖V.average (expMeasure μ) x‖ ^ 2 ≤ r * ‖x‖ ^ 2 := by
  have hP := isProbabilityMeasure_expMeasure hμ
  have hPn := isProbabilityMeasure_waitingTime hμ
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hr' : ∀ n, ‖V.average (waitingTime μ n) v‖ ^ 2 ≤ r ^ n * ‖v‖ ^ 2 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [averages_zero, pow_zero, one_mul]
    · rw [← div_le_iff₀ (by positivity)]
      have h1 := pow_le_pow_left₀ (decay_pos hμ hv n).le (h n hn) n
      rwa [decay, one_div, Real.rpow_inv_natCast_pow (by positivity) hn] at h1
  -- finite combinations of the orbit
  have hspan : ∀ x ∈ Submodule.span ℂ (range fun t ↦ V t v),
      ‖V.average (expMeasure μ) x‖ ^ 2 ≤ r * ‖x‖ ^ 2 := by
    intro x hx
    obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖V.average (waitingTime μ n) x‖ ≤
        C * ‖V.average (waitingTime μ n) v‖ := by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨t, rfl⟩ := hx
        exact ⟨1, zero_le_one, fun n ↦ by rw [average_apply_flow, (V t).norm_map, one_mul]⟩
      | zero => exact ⟨0, le_rfl, fun n ↦ by simp [average]⟩
      | add x y _ _ hx hy =>
        obtain ⟨C, hC0, hC⟩ := hx
        obtain ⟨C', hC0', hC'⟩ := hy
        refine ⟨C + C', add_nonneg hC0 hC0', fun n ↦ ?_⟩
        rw [average_add, add_mul]
        exact (norm_add_le _ _).trans (add_le_add (hC n) (hC' n))
      | smul z x _ hx =>
        obtain ⟨C, hC0, hC⟩ := hx
        refine ⟨‖z‖ * C, by positivity, fun n ↦ ?_⟩
        rw [average_smul, norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg z)
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [average]
    have hx0' : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hS1 : V.average (waitingTime μ 1) x = V.average (expMeasure μ) x := by
      rw [average_waitingTime_succ hμ, waitingTime, average_dirac_zero]
    rw [← div_le_iff₀ (by positivity)]
    by_contra hlt
    push Not at hlt
    set q := ‖V.average (expMeasure μ) x‖ ^ 2 / ‖x‖ ^ 2 with hq
    have h1 : ∀ n, (q / r) ^ n ≤ C ^ 2 * ‖v‖ ^ 2 / ‖x‖ ^ 2 := fun n ↦ by
      have h2 := pow_le_of_logConvex (averages_pos (V := V) hμ hx0) (averages_logConvex hμ x) n
      rw [averages_zero, hS1] at h2
      rw [div_pow, div_le_iff₀ (by positivity)]
      refine h2.trans ?_
      rw [div_mul_eq_mul_div]
      gcongr
      calc _ ≤ (C * ‖V.average (waitingTime μ n) v‖) ^ 2 := by
            gcongr
            exact hC n
        _ = C ^ 2 * ‖V.average (waitingTime μ n) v‖ ^ 2 := mul_pow _ _ _
        _ ≤ C ^ 2 * (r ^ n * ‖v‖ ^ 2) := by
            gcongr
            exact hr' n
        _ = _ := by ring
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C ^ 2 * ‖v‖ ^ 2 / ‖x‖ ^ 2)
      ((one_lt_div hr).2 hlt)
    exact absurd (h1 n) (not_le.2 hn)
  have hcont : Continuous fun x ↦ V.average (expMeasure μ) x := by
    have hz : 0 < ((μ : ℝ) : ℂ).re := by simpa using hμ
    simp only [average_expMeasure hμ]
    exact (continuous_laplace hz).const_smul _
  exact closure_minimal (s := (Submodule.span ℂ (range fun t ↦ V t v) : Set E))
    (t := {x | ‖V.average (expMeasure μ) x‖ ^ 2 ≤ r * ‖x‖ ^ 2}) (fun x hx ↦ hspan x hx)
    (isClosed_le (by fun_prop) (by fun_prop)) hx

/-- **The upper bounds converge to the largest bound of the generator on the orbit space.** -/
theorem exists_tendsto_massBound (hμ : 0 < μ) (hv : v ≠ 0) :
    ∃ m, IsGreatest (V.channelBounds v) m ∧ Tendsto (V.massBound μ v) atTop (𝓝 m) := by
  have hmono : Monotone fun n ↦ V.decay μ v (n + 1) :=
    monotone_nat_of_le_succ fun n ↦ decay_le_succ hμ hv n.succ_ne_zero
  have hbdd : BddAbove (range fun n ↦ V.decay μ v (n + 1)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact decay_le_one hμ v _⟩
  set r := ⨆ n, V.decay μ v (n + 1) with hr
  have hle : ∀ n ≠ 0, V.decay μ v n ≤ r := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact le_ciSup hbdd k
  have hr0 : 0 < r := (decay_pos hμ hv 1).trans_le (hle 1 one_ne_zero)
  have hr1 : r ≤ 1 := ciSup_le fun n ↦ decay_le_one hμ v _
  have hlim : Tendsto (V.massBound μ v) atTop (𝓝 (μ * √(r⁻¹ - 1))) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simp only [massBound_eq hμ hv]
    exact ((((tendsto_atTop_ciSup hmono hbdd).inv₀ hr0.ne').sub_const 1).sqrt).const_mul μ
  refine ⟨_, ⟨⟨by positivity, fun x y hxy hx ↦ ?_⟩, fun D hD ↦ ?_⟩, hlim⟩
  · -- `x = S w` with `w = x + iy/μ`
    have hz : 0 < ((μ : ℝ) : ℂ).re := by simpa using hμ
    have hμ0 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ.ne'
    have hcl : IsClosed (V.orbitSpace v : Set E) := Submodule.isClosed_topologicalClosure _
    have hyK : y ∈ V.orbitSpace v := by
      have h1 := V.mem_graph_generator.1 hxy
      have h2 := V.mem_generatorGraph.1 h1
      have h3 : -Complex.I • y ∈ V.orbitSpace v := by
        refine hcl.mem_of_tendsto h2.tendsto_slope (.of_forall fun t ↦ ?_)
        rw [slope_def_module]
        have h4 := (V.orbitSpace v).sub_mem (preserves_orbitSpace v t x hx)
          (preserves_orbitSpace v 0 x hx)
        have h5 := (V.orbitSpace v).smul_mem (((t - 0)⁻¹ : ℝ) : ℂ) h4
        rwa [Complex.coe_smul] at h5
      have h4 := (V.orbitSpace v).smul_mem Complex.I h3
      rwa [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] at h4
    set w := x + (Complex.I * (μ : ℂ)⁻¹) • y with hw
    have hwK : w ∈ V.orbitSpace v :=
      (V.orbitSpace v).add_mem hx ((V.orbitSpace v).smul_mem _ hyK)
    have hSw : V.average (expMeasure μ) w = x := by
      have h1 := laplace_apply_of_mem_graph hz hxy
      have h2 : w = (μ : ℂ)⁻¹ • ((μ : ℂ) • x + Complex.I • y) := by
        rw [hw, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hμ0, one_smul, mul_comm]
      rw [h2, average_smul, average_expMeasure hμ, h1, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
    obtain ⟨y', hy', h1⟩ := norm_sq_eq_average_expMeasure (V := V) hμ w
    rw [hSw] at hy' h1
    have hyy : y' = y := V.generator.mem_graph_snd_inj hy' hxy rfl
    rw [hyy] at h1
    have h2 := norm_average_sq_le_of_mem hμ hv hr0 hle hwK
    rw [hSw, h1] at h2
    refine le_of_sq_le_sq ?_ (norm_nonneg y)
    have h3 : 0 ≤ r⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ hr0).2 hr1)
    rw [mul_pow, mul_pow, Real.sq_sqrt h3]
    have h4 : r⁻¹ * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 / μ ^ 2 := by
      rwa [inv_mul_le_iff₀ hr0]
    have h5 : (r⁻¹ - 1) * ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 / μ ^ 2 := by linarith
    rw [le_div_iff₀ (by positivity)] at h5
    linarith
  · exact ge_of_tendsto hlim ((eventually_ne_atTop 0).mono fun n hn ↦ le_massBound hμ hv hD hn)

/-- **The mass in the channel of `v` is the limit of the upper bounds** `m_n`. Nothing is assumed
about the overlap of `v` with the lowest energies. -/
theorem tendsto_massBound (hμ : 0 < μ) (hv : v ≠ 0) :
    Tendsto (V.massBound μ v) atTop (𝓝 (V.channelMass v)) := by
  obtain ⟨m, hm, h⟩ := exists_tendsto_massBound (V := V) hμ hv
  rwa [channelMass, hm.csSup_eq]

/-- The mass in the channel of `v` is itself a bound of the generator on the orbit space. -/
theorem channelMass_mem (hv : v ≠ 0) : V.channelMass v ∈ V.channelBounds v := by
  obtain ⟨m, hm, -⟩ := exists_tendsto_massBound (V := V) one_pos hv
  rw [channelMass, hm.csSup_eq]
  exact hm.1

/-- **Each `m_n` is an upper bound** for the mass in the channel of `v`. -/
theorem channelMass_le_massBound (hμ : 0 < μ) (hv : v ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    V.channelMass v ≤ V.massBound μ v n :=
  le_massBound hμ hv (channelMass_mem hv) hn

/-- **The gap is at most the mass in every channel** of a vector orthogonal to the ground vector. -/
theorem gap_le_channelMass {Ω : E} {D : ℝ} (hgap : IsGappedOperator V.generator 0 D)
    (hΩ : ‖Ω‖ = 1) (hV : ∀ t, V t Ω = Ω) (hv : v ≠ 0) (hvΩ : ⟪Ω, v⟫_ℂ = 0) :
    D ≤ V.channelMass v := by
  obtain ⟨m, hm, -⟩ := exists_tendsto_massBound (V := V) one_pos hv
  rw [channelMass, hm.csSup_eq]
  refine hm.2 ⟨hgap.gap_pos.le, fun x y hxy hx ↦
    hgap.mul_norm_le hΩ (mem_generator_graph_zero_iff.2 hV) hxy ?_⟩
  refine closure_minimal (s := (Submodule.span ℂ (range fun t ↦ V t v) : Set E))
    (t := {x | ⟪Ω, x⟫_ℂ = 0}) (fun x hx ↦ ?_) (isClosed_eq (by fun_prop) continuous_const) hx
  have h1 : Submodule.span ℂ (range fun t ↦ V t v) ≤ (innerSL ℂ Ω).toLinearMap.ker := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨t, rfl⟩
    change ⟪Ω, V t v⟫_ℂ = 0
    rw [← hvΩ, ← (V t).inner_map_map Ω v, hV]
  exact h1 hx

/-! ### The number of times for a vector in the domain -/

/-- **The average over finitely many times for a vector `v` of the domain**, with an explicit error:
`τ ‖A v‖ + ν([Nτ, ∞)) ‖v‖`. -/
theorem norm_average_sub_sum_le_of_mem_graph (hν : ν (Iio 0) = 0) {τ : ℝ} (hτ : 0 ≤ τ) {y : E}
    (hy : (v, y) ∈ V.generator.graph) (N : ℕ) :
    ‖V.average ν v - ∑ i ∈ Finset.range N, (timeWeight ν τ i : ℂ) • V (i * τ) v‖ ≤
      τ * ‖y‖ + ν.real (Ici (N * τ)) * ‖v‖ := by
  refine norm_average_sub_sum_le hν hτ (by positivity) (fun u hu hu' ↦ ?_) N
  have h1 := norm_apply_sub_apply_le (V.mem_graph_generator.1 hy) 0 u
  rw [V.map_zero, norm_smul, norm_neg, Complex.norm_I, one_mul] at h1
  refine h1.trans ?_
  rw [sub_zero, abs_of_nonneg hu, mul_comm]
  gcongr

end UnitaryFlow

end ManyBody

end
