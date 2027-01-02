/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Powers of a positive operator without an eigenvector

Let `T` be a positive bounded operator on a real Hilbert space and `φ` a vector. The moments
`m n = ⟨φ, T^n φ⟩` are logarithmically convex, so their quotients increase.

* `LGT.PowerGrowth.tendsto_ratio`: **if the moments grow faster than `c^n` for every `c < ‖T‖`,
  then `m (n + 1) / m n` tends to `‖T‖`**, whether or not `‖T‖` is an eigenvalue.
* `LGT.PowerGrowth.eventually_abs_inner_le`: then for every bounded operator `X` and large `n`
  `|⟨T^n φ, X T^n φ⟩| ≤ (‖X‖ / ‖T‖^k + ε) ⟨T^n φ, T^k T^n φ⟩`. **So if `X` is a product of `k`
  operators, one for each of `k` slabs of time, the quotient of the two sums over histories is
  bounded by the product of the quotients of the norms**, without a trace or a ground state.
* `LGT.PowerGrowth.exists_growth`: on `L²` of a probability space the constant function `1` has such
  moments for every positive operator that maps functions `≥ 0` to functions `≥ 0`.

*Proof of the last one.* A bounded function `f` with `⟨f, T f⟩ > c ‖f‖²` has moments of at least
`c^n ‖f‖²`, and they are at most `M² ⟨1, T^n 1⟩` for `|f| ≤ M`.

The file mentions no gauge theory.
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LGT.PowerGrowth

/-! ### Logarithmically convex sequences -/

section Sequence

variable {m : ℕ → ℝ} (h0 : ∀ n, 0 < m n) (h1 : ∀ n, m (n + 1) ^ 2 ≤ m n * m (n + 2))
include h0 h1

theorem monotone_ratio : Monotone fun n ↦ m (n + 1) / m n := monotone_nat_of_le_succ fun n ↦ by
  rw [div_le_div_iff₀ (h0 _) (h0 _)]
  linarith [h1 n, sq (m (n + 1))]

/-- A sequence grows at least as fast as its first quotient says. -/
theorem ratio_pow_mul_le (N n : ℕ) : (m (N + 1) / m N) ^ n * m N ≤ m (N + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 := monotone_ratio h0 h1 (Nat.le_add_right N n)
    simp only at h2
    have h3 : 0 ≤ m (N + 1) / m N := (div_pos (h0 _) (h0 _)).le
    calc _ = m (N + 1) / m N * ((m (N + 1) / m N) ^ n * m N) := by ring
      _ ≤ m (N + n + 1) / m (N + n) * m (N + n) :=
          mul_le_mul h2 ih (by have := h0 N; positivity) (h3.trans h2)
      _ = _ := div_mul_cancel₀ _ (h0 _).ne'

/-- **The quotients of a logarithmically convex sequence tend to its rate of growth.** -/
theorem tendsto_ratio_of_growth {l C : ℝ} (hl : 0 < l) (hC : ∀ n, m n ≤ C * l ^ n)
    (hlow : ∀ c, 0 < c → c < l → ∃ D > 0, ∀ n, D * c ^ n ≤ m n) :
    Tendsto (fun n ↦ m (n + 1) / m n) atTop (𝓝 l) := by
  have hmono := monotone_ratio h0 h1
  -- a power with a larger base wins
  have key : ∀ {x y D E : ℝ}, 0 < x → x < y → 0 < D → (∀ n, D * y ^ n ≤ E * x ^ n) → False :=
    fun {x y D E} hx hxy hD h ↦ by
      have h2 : Tendsto (fun n : ℕ ↦ (y / x) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hx).2 hxy)
      obtain ⟨n, hn⟩ := (h2.eventually_gt_atTop (E / D)).exists
      have h3 := h n
      have hxn : 0 < x ^ n := pow_pos hx n
      rw [div_pow, div_lt_div_iff₀ hD hxn] at hn
      linarith
  have hle : ∀ n, m (n + 1) / m n ≤ l := fun N ↦ by
    by_contra! h
    have hmN := h0 N
    refine key (D := m N) (E := C * l ^ N) hl h hmN fun n ↦ ?_
    calc _ = (m (N + 1) / m N) ^ n * m N := mul_comm _ _
      _ ≤ m (N + n) := ratio_pow_mul_le h0 h1 N n
      _ ≤ C * l ^ (N + n) := hC _
      _ = _ := by rw [pow_add]; ring
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ .of_forall fun n ↦ (hle n).trans_lt hc⟩
  by_contra hno
  have h2 : ∀ n, m (n + 1) / m n ≤ c := fun n ↦ by
    by_contra! h
    exact hno ((eventually_ge_atTop n).mono fun k hk ↦ h.trans_le (hmono hk))
  have hc0 : 0 < c := (div_pos (h0 1) (h0 0)).trans_le (h2 0)
  obtain ⟨D, hD, h3⟩ := hlow ((c + l) / 2) (by linarith) (by linarith)
  refine key (x := c) (y := (c + l) / 2) (E := m 0) hc0 (by linarith) hD fun n ↦ (h3 n).trans ?_
  induction n with
  | zero => simp
  | succ n ih =>
    have h4 := (div_le_iff₀ (h0 n)).1 (h2 n)
    calc m (n + 1) ≤ c * m n := h4
      _ ≤ c * (m 0 * c ^ n) := mul_le_mul_of_nonneg_left ih hc0.le
      _ = _ := by ring

omit h1 in
theorem tendsto_ratio_add {l : ℝ} (h : Tendsto (fun n ↦ m (n + 1) / m n) atTop (𝓝 l)) (k : ℕ) :
    Tendsto (fun n ↦ m (n + k) / m n) atTop (𝓝 (l ^ k)) := by
  induction k with
  | zero => simp [(h0 _).ne']
  | succ k ih =>
    rw [pow_succ]
    refine (ih.mul (h.comp (tendsto_add_atTop_nat k))).congr fun n ↦ ?_
    rw [Function.comp_apply, mul_comm, div_mul_div_cancel₀ (h0 _).ne']
    rfl

end Sequence

/-! ### Positive operators -/

section Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H →L[ℝ] H}
  (hT : T.IsPositive)
include hT

theorem inner_symm_apply (x y : H) : ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := hT.inner_left_eq_inner_right x y

omit hT in
private theorem mul_app (A B : H →L[ℝ] H) (x : H) : (A * B) x = A (B x) := rfl

/-- The Cauchy–Schwarz inequality for the form of a positive operator. -/
theorem sq_inner_le (x y : H) : ⟪x, T y⟫_ℝ ^ 2 ≤ ⟪x, T x⟫_ℝ * ⟪y, T y⟫_ℝ := by
  have h1 : ∀ t : ℝ, 0 ≤ ⟪y, T y⟫_ℝ * (t * t) + 2 * ⟪x, T y⟫_ℝ * t + ⟪x, T x⟫_ℝ := fun t ↦ by
    have h2 : 0 ≤ ⟪x + t • y, T (x + t • y)⟫_ℝ := hT.inner_nonneg_right _
    have h3 : ⟪y, T x⟫_ℝ = ⟪x, T y⟫_ℝ := by rw [← inner_symm_apply hT, real_inner_comm]
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_smul_right, h3] at h2
    simp only [conj_trivial] at h2
    linarith
  have h2 := discrim_le_zero h1
  rw [discrim] at h2
  linarith

theorem inner_pow_add (x y : H) (j k : ℕ) : ⟪(T ^ j) x, (T ^ k) y⟫_ℝ = ⟪x, (T ^ (j + k)) y⟫_ℝ := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_app, inner_symm_apply hT,
      ← mul_app, ← pow_succ', ih, add_right_comm, add_assoc]

/-- The moments are logarithmically convex. -/
theorem sq_moment_le (φ : H) (n : ℕ) :
    ⟪φ, (T ^ (n + 1)) φ⟫_ℝ ^ 2 ≤ ⟪φ, (T ^ n) φ⟫_ℝ * ⟪φ, (T ^ (n + 2)) φ⟫_ℝ := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h1 := abs_real_inner_le_norm ((T ^ k) φ) ((T ^ (k + 1)) φ)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_pow_add hT, inner_pow_add hT, inner_pow_add hT] at h2
    convert h2 using 5 <;> ring
  · have h1 := sq_inner_le hT ((T ^ k) φ) ((T ^ (k + 1)) φ)
    rw [← mul_app, ← mul_app,
      ← pow_succ', ← pow_succ', inner_pow_add hT, inner_pow_add hT, inner_pow_add hT] at h1
    convert h1 using 5 <;> ring

omit hT in
theorem moment_le (φ : H) (n : ℕ) : ⟪φ, (T ^ n) φ⟫_ℝ ≤ ‖φ‖ ^ 2 * ‖T‖ ^ n := by
  have h1 := (T ^ n).le_opNorm φ
  have h2 : ‖T ^ n‖ ≤ ‖T‖ ^ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, pow_zero]
      exact ContinuousLinearMap.norm_id_le
    · exact norm_pow_le' T hn
  calc _ ≤ ‖φ‖ * ‖(T ^ n) φ‖ := real_inner_le_norm _ _
    _ ≤ ‖φ‖ * (‖T‖ ^ n * ‖φ‖) := by gcongr; exact h1.trans (by gcongr)
    _ = _ := by ring

/-- If the form of `T` is at most `c ‖x‖²`, then `‖T‖ ≤ c`. -/
theorem norm_le_of_form_le {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ⟪x, T x⟫_ℝ ≤ c * ‖x‖ ^ 2) : ‖T‖ ≤ c := by
  refine T.opNorm_le_bound hc fun x ↦ ?_
  have h1 := sq_inner_le hT (T x) x
  rw [real_inner_self_eq_norm_sq] at h1
  have h2 := h1.trans (mul_le_mul (h (T x)) (h x) (hT.inner_nonneg_right x) (by positivity))
  have h3 : (‖T x‖ ^ 2) ^ 2 ≤ (c * ‖T x‖ * ‖x‖) ^ 2 := by linarith [h2]
  have h4 := (sq_le_sq₀ (by positivity) (by positivity)).1 h3
  rcases (norm_nonneg (T x)).eq_or_lt with h5 | h5
  · rw [← h5]; positivity
  · refine le_of_mul_le_mul_right ?_ h5
    linarith [sq ‖T x‖]

/-- **The rate of growth of the moments.** -/
theorem tendsto_ratio {φ : H} (hT0 : 0 < ‖T‖)
    (hφ : ∀ c, 0 < c → c < ‖T‖ → ∃ D > 0, ∀ n, D * c ^ n ≤ ⟪φ, (T ^ n) φ⟫_ℝ) :
    (∀ n, 0 < ⟪φ, (T ^ n) φ⟫_ℝ) ∧
      Tendsto (fun n ↦ ⟪φ, (T ^ (n + 1)) φ⟫_ℝ / ⟪φ, (T ^ n) φ⟫_ℝ) atTop (𝓝 ‖T‖) := by
  have h0 : ∀ n, 0 < ⟪φ, (T ^ n) φ⟫_ℝ := fun n ↦ by
    obtain ⟨D, hD, h⟩ := hφ (‖T‖ / 2) (by linarith) (by linarith)
    exact lt_of_lt_of_le (by positivity) (h n)
  exact ⟨h0, tendsto_ratio_of_growth (m := fun n ↦ ⟪φ, (T ^ n) φ⟫_ℝ) h0 (sq_moment_le hT φ) hT0
    (moment_le φ) hφ⟩

/-- **Operators between high powers of `T`.** See the module docstring. -/
theorem eventually_abs_inner_le {φ : H} (hT0 : 0 < ‖T‖)
    (hφ : ∀ c, 0 < c → c < ‖T‖ → ∃ D > 0, ∀ n, D * c ^ n ≤ ⟪φ, (T ^ n) φ⟫_ℝ) (X : H →L[ℝ] H)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop,
      |⟪(T ^ n) φ, X ((T ^ n) φ)⟫_ℝ| ≤
        (‖X‖ / ‖T‖ ^ k + ε) * ⟪(T ^ n) φ, (T ^ k) ((T ^ n) φ)⟫_ℝ := by
  obtain ⟨h0, h1⟩ := tendsto_ratio hT hT0 hφ
  have h2 := (tendsto_ratio_add (m := fun n ↦ ⟪φ, (T ^ n) φ⟫_ℝ) h0 h1 k).comp
    (tendsto_atTop_mono (fun n : ℕ ↦ (by omega : n ≤ n + n)) tendsto_id)
  have hk : 0 < ‖T‖ ^ k := pow_pos hT0 k
  have h3 : Tendsto (fun n : ℕ ↦ (‖X‖ / ‖T‖ ^ k + ε) *
      (⟪φ, (T ^ (n + n + k)) φ⟫_ℝ / ⟪φ, (T ^ (n + n)) φ⟫_ℝ)) atTop
        (𝓝 ((‖X‖ / ‖T‖ ^ k + ε) * ‖T‖ ^ k)) := h2.const_mul _
  have h4 : ‖X‖ < (‖X‖ / ‖T‖ ^ k + ε) * ‖T‖ ^ k := by
    rw [add_mul, div_mul_cancel₀ _ hk.ne']
    linarith [mul_pos hε hk]
  filter_upwards [h3.eventually (lt_mem_nhds h4)] with n hn
  have h5 := h0 (n + n)
  have h6 : ⟪(T ^ n) φ, (T ^ k) ((T ^ n) φ)⟫_ℝ = ⟪φ, (T ^ (n + n + k)) φ⟫_ℝ := by
    rw [← mul_app, ← pow_add, inner_pow_add hT]
    congr 3
    omega
  rw [h6]
  have h7 : ‖(T ^ n) φ‖ ^ 2 = ⟪φ, (T ^ (n + n)) φ⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_pow_add hT]
  calc _ ≤ ‖(T ^ n) φ‖ * ‖X ((T ^ n) φ)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖(T ^ n) φ‖ * (‖X‖ * ‖(T ^ n) φ‖) := by gcongr; exact X.le_opNorm _
    _ = ‖X‖ * ⟪φ, (T ^ (n + n)) φ⟫_ℝ := by rw [← h7]; ring
    _ ≤ (‖X‖ / ‖T‖ ^ k + ε) * (⟪φ, (T ^ (n + n + k)) φ⟫_ℝ / ⟪φ, (T ^ (n + n)) φ⟫_ℝ) *
          ⟪φ, (T ^ (n + n)) φ⟫_ℝ := mul_le_mul_of_nonneg_right hn.le h5.le
    _ = _ := by rw [mul_assoc, div_mul_cancel₀ _ h5.ne']

end Operator

/-! ### Operators that preserve positivity -/

section Positivity

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]

variable (π) in
/-- The constant function `1` in `L²`. -/
def oneL2 : Lp ℝ 2 π := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top _ _) 1

theorem coeFn_oneL2 : oneL2 π =ᵐ[π] fun _ ↦ (1 : ℝ) := by
  refine indicatorConstLp_coeFn.trans (.of_forall fun x ↦ ?_)
  rw [Set.indicator_of_mem (Set.mem_univ x)]

omit [IsProbabilityMeasure π] in
theorem inner_nonneg_of_nonneg {f g : Lp ℝ 2 π} (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ ⟪f, g⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [(Lp.coeFn_nonneg f).2 hf, (Lp.coeFn_nonneg g).2 hg] with x hx hy
  exact mul_nonneg hy hx

/-- A bounded function. -/
theorem inner_pow_le {T : Lp ℝ 2 π →L[ℝ] Lp ℝ 2 π} (hpos : ∀ f, 0 ≤ f → 0 ≤ T f) {f : Lp ℝ 2 π}
    {M : ℝ} (h1 : 0 ≤ M • oneL2 π - f) (h2 : 0 ≤ M • oneL2 π + f) (n : ℕ) :
    ⟪f, (T ^ n) f⟫_ℝ ≤ M ^ 2 * ⟪oneL2 π, (T ^ n) (oneL2 π)⟫_ℝ := by
  have h3 : ∀ g, 0 ≤ g → 0 ≤ (T ^ n) g := by
    induction n with
    | zero => exact fun g hg ↦ hg
    | succ n ih => exact fun g hg ↦ by rw [pow_succ]; exact ih _ (hpos g hg)
  have h4 := inner_nonneg_of_nonneg h1 (h3 _ h2)
  have h5 := inner_nonneg_of_nonneg h2 (h3 _ h1)
  rw [map_add, map_smul, inner_sub_left, inner_add_right, inner_add_right, inner_smul_left,
    inner_smul_left, inner_smul_right, inner_smul_right] at h4
  rw [map_sub, map_smul, inner_add_left, inner_sub_right, inner_sub_right, inner_smul_left,
    inner_smul_left, inner_smul_right, inner_smul_right] at h5
  simp only [conj_trivial] at h4 h5
  linarith

/-- **The constant function sees the norm** of a positive operator that preserves positivity. -/
theorem exists_growth {T : Lp ℝ 2 π →L[ℝ] Lp ℝ 2 π} (hT : T.IsPositive)
    (hpos : ∀ f, 0 ≤ f → 0 ≤ T f) {c : ℝ} (hc : 0 < c) (hcT : c < ‖T‖) :
    ∃ D > 0, ∀ n, D * c ^ n ≤ ⟪oneL2 π, (T ^ n) (oneL2 π)⟫_ℝ := by
  -- a function with a large energy, and a bounded one near it
  have h1 : ∃ f, c * ‖f‖ ^ 2 < ⟪f, T f⟫_ℝ := by
    by_contra! h
    exact hcT.not_ge (norm_le_of_form_le hT hc.le h)
  have h2 : IsOpen {f : Lp ℝ 2 π | c * ‖f‖ ^ 2 < ⟪f, T f⟫_ℝ} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨f, hf, hfs⟩ := (Lp.simpleFunc.dense (E := ℝ) (μ := π) (p := 2)
    ENNReal.ofNat_ne_top).inter_open_nonempty _ h2 h1
  obtain ⟨M, hM⟩ := (Lp.simpleFunc.toSimpleFunc ⟨f, hfs⟩).exists_forall_norm_le
  have hfM : ∀ᵐ x ∂π, |f x| ≤ M := by
    filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨f, hfs⟩] with x hx
    rw [← Real.norm_eq_abs, show f x = _ from hx.symm]
    exact hM x
  have h3 : 0 ≤ M • oneL2 π - f := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [hfM, coeFn_oneL2 (π := π), Lp.coeFn_sub (M • oneL2 π) f,
      Lp.coeFn_smul M (oneL2 π)] with x h4 h5 h6 h7
    rw [h6, Pi.sub_apply, h7, Pi.smul_apply, h5, smul_eq_mul, mul_one]
    exact sub_nonneg.2 (abs_le.1 h4).2
  have h3' : 0 ≤ M • oneL2 π + f := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [hfM, coeFn_oneL2 (π := π), Lp.coeFn_add (M • oneL2 π) f,
      Lp.coeFn_smul M (oneL2 π)] with x h4 h5 h6 h7
    rw [h6, Pi.add_apply, h7, Pi.smul_apply, h5, smul_eq_mul, mul_one]
    change (0 : ℝ) ≤ M + f x
    linarith [(abs_le.1 h4).1]
  have hf0 : 0 < ‖f‖ ^ 2 := by
    have : f ≠ 0 := fun h ↦ by
      have hf' : c * ‖f‖ ^ 2 < ⟪f, T f⟫_ℝ := hf
      simp [h] at hf'
    positivity
  -- the moments of this function
  have h4 : ∀ n, ‖f‖ ^ 2 * c ^ n ≤ ⟪f, (T ^ n) f⟫_ℝ ∧
      c * ⟪f, (T ^ n) f⟫_ℝ ≤ ⟪f, (T ^ (n + 1)) f⟫_ℝ := fun n ↦ by
    induction n with
    | zero =>
      simp only [pow_zero, mul_one, zero_add, pow_one]
      have h5 : ⟪f, (1 : Lp ℝ 2 π →L[ℝ] Lp ℝ 2 π) f⟫_ℝ = ‖f‖ ^ 2 := real_inner_self_eq_norm_sq f
      rw [h5]
      exact ⟨le_rfl, le_of_lt hf⟩
    | succ n ih =>
      have h6 : 0 < ⟪f, (T ^ n) f⟫_ℝ := lt_of_lt_of_le (by positivity) ih.1
      have h7 := sq_moment_le hT f n
      have h8 : 0 < ⟪f, (T ^ (n + 1)) f⟫_ℝ := lt_of_lt_of_le (by positivity) ih.2
      constructor
      · calc _ = c * (‖f‖ ^ 2 * c ^ n) := by ring
          _ ≤ c * ⟪f, (T ^ n) f⟫_ℝ := mul_le_mul_of_nonneg_left ih.1 hc.le
          _ ≤ _ := ih.2
      · refine le_of_mul_le_mul_left ?_ h6
        calc _ = c * ⟪f, (T ^ n) f⟫_ℝ * ⟪f, (T ^ (n + 1)) f⟫_ℝ := by ring
          _ ≤ ⟪f, (T ^ (n + 1)) f⟫_ℝ * ⟪f, (T ^ (n + 1)) f⟫_ℝ :=
              mul_le_mul_of_nonneg_right ih.2 h8.le
          _ ≤ _ := by linarith [sq ⟪f, (T ^ (n + 1)) f⟫_ℝ]
  refine ⟨‖f‖ ^ 2 / (M ^ 2 + 1), by positivity, fun n ↦ ?_⟩
  have h5 := (h4 n).1.trans (inner_pow_le hpos h3 h3' n)
  have h6 : 0 ≤ ⟪oneL2 π, (T ^ n) (oneL2 π)⟫_ℝ := by
    by_contra! h
    have h7 : 0 < ‖f‖ ^ 2 * c ^ n := by positivity
    linarith [mul_nonneg (sq_nonneg M) (neg_nonneg.2 h.le)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

end Positivity

end LGT.PowerGrowth

end
