/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyDensity
import LGTLean.Reduction.GroundStateBox
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Exponential moments of an observable in an eigenstate

Let `H = d + Σ_k (c_k σ_k + h.c.)` on `ℓ²(X)`, `d` a real function, unbounded in general, and `σ_k`
permutations of `X`, let `E₀` be a number and `Φ : X → ℝ` an observable such that for every state
`y` in the domain of `H`

`⟨Φ⟩_y² ≤ κ (⟨y, H y⟩ - E₀)`, `‖y‖ = 1`:

**a large mean value of `Φ` costs energy.** Let every `σ_k` change `Φ` by at most `w_k ≤ 1`, let
`|c_k| ≤ b_k` and `Σ_k b_k w_k² ≤ v`. Then every normalized eigenstate `ψ` of `H` with the
eigenvalue `E = E₀ + ω` satisfies for `s ≥ 0`

`Σ_x e^{2sΦ(x)} |ψ(x)|² ≤ exp(2 √(κω) s + 8 √(κv) (cosh(s/2) - 1))`

(`LGT.FluxTail.tsum_exp_mul_le`), so that large values of `Φ` have a probability that decreases
faster than exponentially. The number of the permutations that do not change `Φ` does not enter.

*The argument.* Let `ψ_s = e^{sΦ} ψ`, with `Φ` cut off at a large value. By the identity for the
form of a weighted eigenstate (`LGT.FluxTail.form_weight`) the energy of `ψ_s` exceeds `E ‖ψ_s‖²` by
at most `Σ_k b_k (2 cosh(s w_k) - 2) ‖ψ_s‖²`, because only the terms that change `Φ` do not commute
with the weight. The assumption bounds the mean of `Φ` in `ψ_s`, which is half the derivative of
`log ‖ψ_s‖²` with respect to `s`, and integration over `s` gives the claim. The integration is
carried out in finite steps, by the inequality of Jensen, which avoids derivatives of infinite sums.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main results

* `LGT.FluxTail.energy_tilted_le` — the energy of a tilted eigenstate.
* `LGT.FluxTail.tsum_exp_mul_le` — **exponential moments from the energy cost of the mean value**.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace FluxTail

open Finset Filter Topology

variable {X K : Type*} [Fintype K]

/-! ### Hyperbolic functions -/

/-- `cosh(w s) - 1 ≤ w² (cosh s - 1)` for `|w| ≤ 1`. -/
theorem cosh_mul_sub_one_le {w : ℝ} (hw : |w| ≤ 1) (s : ℝ) :
    Real.cosh (s * w) - 1 ≤ w ^ 2 * (Real.cosh s - 1) := by
  have hw2 : w ^ 2 ≤ 1 := by rwa [sq_le_one_iff_abs_le_one]
  have h1 := Real.hasSum_cosh (s * w)
  have h2 : HasSum (fun n : ℕ ↦ w ^ 2 * (s ^ (2 * n) / (2 * n).factorial) +
      if n = 0 then 1 - w ^ 2 else 0) (w ^ 2 * Real.cosh s + (1 - w ^ 2)) :=
    ((Real.hasSum_cosh s).mul_left _).add (hasSum_ite_eq 0 _)
  have h3 := hasSum_le (fun n ↦ ?_) h1 h2
  · linarith
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [ite_eq_right hn.ne', add_zero, mul_pow, mul_comm (s ^ (2 * n)), mul_div_assoc]
      refine mul_le_mul_of_nonneg_right ?_
        (div_nonneg (Even.pow_nonneg (even_two_mul n) s) (by positivity))
      rw [pow_mul]
      calc (w ^ 2) ^ n ≤ (w ^ 2) ^ 1 := pow_le_pow_of_le_one (sq_nonneg w) hw2 hn
        _ = w ^ 2 := pow_one _

/-- The tangent of the hyperbolic cosine. -/
theorem mul_sinh_le_cosh_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b * Real.sinh a ≤ Real.cosh (a + b) - Real.cosh a := by
  rw [Real.cosh_add]
  have h1 := Real.one_le_cosh b
  have h2 := Real.self_le_sinh_iff.2 hb
  have h3 := Real.cosh_pos a
  have h4 := Real.sinh_nonneg_iff.2 ha
  nlinarith [mul_le_mul_of_nonneg_left h1 h3.le, mul_le_mul_of_nonneg_left h2 h4]

/-! ### Jensen's inequality for the tilt -/

/-- For a nonnegative weight `q` with the mean of `m` at most `μ`, the mean of `e^{-tm}` is at least
`e^{-tμ}`, `t ≥ 0`. -/
theorem exp_mul_tsum_le {q m : X → ℝ} (hq : ∀ x, 0 ≤ q x) (hqs : Summable q)
    (hmq : Summable fun x ↦ m x * q x) {μ t : ℝ} (hμ : ∑' x, m x * q x ≤ μ * ∑' x, q x)
    (ht : 0 ≤ t) (hs : Summable fun x ↦ Real.exp (-(t * m x)) * q x) :
    Real.exp (-(t * μ)) * ∑' x, q x ≤ ∑' x, Real.exp (-(t * m x)) * q x := by
  have h1 : ∀ x, Real.exp (-(t * μ)) * ((1 + t * μ) * q x - t * (m x * q x)) ≤
      Real.exp (-(t * m x)) * q x := fun x ↦ by
    have h2 := Real.add_one_le_exp (t * μ - t * m x)
    have h3 : Real.exp (-(t * m x)) = Real.exp (-(t * μ)) * Real.exp (t * μ - t * m x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h3, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_right h2 (hq x)]
  have h4 := Summable.tsum_le_tsum h1
    (((hqs.mul_left _).sub (hmq.mul_left _)).mul_left _) hs
  rw [tsum_mul_left, (hqs.mul_left _).tsum_sub (hmq.mul_left _), tsum_mul_left, tsum_mul_left]
    at h4
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) h4
  nlinarith [mul_le_mul_of_nonneg_left hμ ht]

/-! ### The tilted eigenstate -/

theorem summable_bounded_mul_norm_sq (ψ : ℓ²(X, ℂ)) {G : X → ℝ} {C : ℝ} (hG : ∀ x, |G x| ≤ C) :
    Summable fun x ↦ G x * ‖ψ x‖ ^ 2 :=
  Summable.of_norm_bounded ((summable_norm_sq ψ).mul_left C) fun x ↦ by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ ‖ψ x‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right (hG x) (by positivity)

variable (𝓗 : HopData X K)

/-- **The energy of a tilted eigenstate.** For `H ψ = E ψ` and a weight `e^f`, bounded above, with
`f` changing by at most `w_k` along `σ_k`, the energy of `e^f ψ` exceeds `E ‖e^f ψ‖²` by at most
`Σ_k b_k (2 cosh w_k - 2) ‖e^f ψ‖²`. -/
theorem energy_tilted_le {ψ : ℓ²(X, ℂ)} {E : ℝ} (hE : ∀ x, 𝓗.act ψ x = E * ψ x) {f : X → ℝ}
    {C : ℝ} (hf : ∀ x, |Real.exp (f x)| ≤ C) {w : K → ℝ}
    (hw : ∀ k x, |f x - f (𝓗.perm k x)| ≤ w k) :
    energy 𝓗.diag (hoppingPart 𝓗) (mulOp (fun x ↦ Real.exp (f x)) C hf ψ) ≤
      (E + ∑ k, 𝓗.bound k * (2 * Real.cosh (w k) - 2)) *
        ‖mulOp (fun x ↦ Real.exp (f x)) C hf ψ‖ ^ 2 := by
  have h1 := form_weight 𝓗 (lp.memℓp ψ) (φ := fun _ ↦ 0) zero_memℓp (E₀ := E)
    (fun x ↦ by rw [hE, sub_self]) hf
  have h2 : 𝓗.form (fun x ↦ (Real.exp (f x) : ℂ) * ψ x) =
      energy 𝓗.diag (hoppingPart 𝓗) (mulOp (fun x ↦ Real.exp (f x)) C hf ψ) :=
    form_eq 𝓗 (mulOp (fun x ↦ Real.exp (f x)) C hf ψ)
  have h3 : ∑' x, ‖(Real.exp (f x) : ℂ) * ψ x‖ ^ 2 =
      ‖mulOp (fun x ↦ Real.exp (f x)) C hf ψ‖ ^ 2 :=
    tsum_norm_sq (mulOp (fun x ↦ Real.exp (f x)) C hf ψ)
  simp only [mul_zero, tsum_zero, Complex.zero_re, zero_sub] at h1
  have h4 : ∀ k, |(∑' x, (((Real.exp (f x) - Real.exp (f (𝓗.perm k x))) ^ 2 : ℝ) : ℂ) *
      (conj (ψ x) * (𝓗.coeff k x * ψ (𝓗.perm k x)))).re| ≤
        𝓗.bound k * (2 * Real.cosh (w k) - 2) *
          ‖mulOp (fun x ↦ Real.exp (f x)) C hf ψ‖ ^ 2 := fun k ↦ by
    have h := abs_commutator_le 𝓗 (lp.memℓp ψ) (fun x ↦ (le_abs_self _).trans (hf x)) k (hw k)
    rw [h3] at h
    simpa only [sub_sub_sub_cancel_right] using h
  rw [← h2, add_mul, sum_mul]
  rw [h3] at h1
  have h5 : -∑ k, (∑' x, (((Real.exp (f x) - Real.exp (f (𝓗.perm k x))) ^ 2 : ℝ) : ℂ) *
      (conj (ψ x) * (𝓗.coeff k x * ψ (𝓗.perm k x)))).re ≤ ∑ k, 𝓗.bound k *
        (2 * Real.cosh (w k) - 2) * ‖mulOp (fun x ↦ Real.exp (f x)) C hf ψ‖ ^ 2 := by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun k _ ↦ (neg_le_abs _).trans (h4 k)
  linarith

/-- **Exponential moments from the energy cost of the mean value.** Let `Φ` satisfy
`(Σ_x Φ |y|²)² ≤ κ (⟨y, H y⟩ - E₀ ‖y‖²) ‖y‖²` for every state `y` in the domain of `H`, let the
permutations `σ_k` change `Φ` by at most `w_k ≤ 1`, and let `Σ_k b_k w_k² ≤ v`. For an eigenstate
`ψ` of `H` with eigenvalue `E` and `s ≥ 0`

`Σ_x e^{2sΦ(x)} |ψ(x)|² ≤ exp(2 √(κ (E - E₀)) s + 8 √(κ v) (cosh(s/2) - 1)) ‖ψ‖²`. -/
theorem tsum_exp_mul_le {ψ : ℓ²(X, ℂ)} {E E₀ : ℝ} (hE : ∀ x, 𝓗.act ψ x = E * ψ x)
    (hE₀ : E₀ ≤ E) {Φ : X → ℝ} (hΦ : Summable fun x ↦ Φ x * ‖ψ x‖ ^ 2) {κ : ℝ} (hκ : 0 ≤ κ)
    (hmean : ∀ y : ℓ²(X, ℂ), Memℓp (fun x ↦ (𝓗.diag x : ℂ) * y x) 2 →
      (Summable fun x ↦ Φ x * ‖y x‖ ^ 2) → (∑' x, Φ x * ‖y x‖ ^ 2) ^ 2 ≤
        κ * ((energy 𝓗.diag (hoppingPart 𝓗) y - E₀ * ‖y‖ ^ 2) * ‖y‖ ^ 2))
    {w : K → ℝ} (hw : ∀ k x, |Φ x - Φ (𝓗.perm k x)| ≤ w k) (hw1 : ∀ k, |w k| ≤ 1) {v : ℝ}
    (hb : ∀ k, 0 ≤ 𝓗.bound k) (hv : ∑ k, 𝓗.bound k * w k ^ 2 ≤ v) {s : ℝ} (hs : 0 ≤ s) :
    (Summable fun x ↦ Real.exp (2 * s * Φ x) * ‖ψ x‖ ^ 2) ∧
      ∑' x, Real.exp (2 * s * Φ x) * ‖ψ x‖ ^ 2 ≤ Real.exp (2 * √(κ * (E - E₀)) * s +
        8 * √(κ * v) * (Real.cosh (s / 2) - 1)) * ‖ψ‖ ^ 2 := by
  have hv0 : 0 ≤ v := (sum_nonneg fun k _ ↦ mul_nonneg (hb k) (sq_nonneg _)).trans hv
  set G : ℝ → ℝ := fun t ↦ 2 * √(κ * (E - E₀)) * t + 8 * √(κ * v) * Real.cosh (t / 2) with hG
  set U : ℝ → ℝ := fun t ↦ √(κ * (E - E₀)) + 2 * √(κ * v) * Real.sinh (t / 2) with hU
  -- the increments of `G` bound the integral of `2 U`
  have hGU : ∀ t, 0 ≤ t → ∀ h, 0 ≤ h → 2 * h * U t ≤ G (t + h) - G t := fun t ht h hh ↦ by
    have h1 := mul_sinh_le_cosh_sub (div_nonneg ht zero_le_two) (div_nonneg hh zero_le_two)
    rw [← add_div] at h1
    have h2 : 0 ≤ 8 * √(κ * v) := by positivity
    simp only [hG, hU]
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  -- the sums with the observable cut off at `M`
  set m : ℝ → X → ℝ := fun M x ↦ min (Φ x) M with hm
  set N : ℝ → ℝ → ℝ := fun M t ↦ ∑' x, Real.exp (2 * t * m M x) * ‖ψ x‖ ^ 2 with hN
  have hbd : ∀ (M : ℝ), 0 ≤ M → ∀ t, 0 ≤ t → ∀ x, |Real.exp (t * m M x)| ≤ Real.exp (t * M) :=
    fun M _ t ht x ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_right _ _) ht)
  have hsum : ∀ (M : ℝ), 0 ≤ M → ∀ t, 0 ≤ t →
      Summable fun x ↦ Real.exp (2 * t * m M x) * ‖ψ x‖ ^ 2 := fun M hM t ht ↦
    summable_bounded_mul_norm_sq ψ (hbd M hM (2 * t) (by positivity))
  -- the mean value in the tilted state
  have hstep : ∀ (M : ℝ), 0 ≤ M → ∀ t, 0 ≤ t →
      (Summable fun x ↦ m M x * (Real.exp (2 * t * m M x) * ‖ψ x‖ ^ 2)) ∧
        ∑' x, m M x * (Real.exp (2 * t * m M x) * ‖ψ x‖ ^ 2) ≤ U t * N M t := by
    intro M hM t ht
    set y := mulOp (fun x ↦ Real.exp (t * m M x)) _ (hbd M hM t ht) ψ with hy
    have hyx : ∀ x, ‖y x‖ ^ 2 = Real.exp (2 * t * m M x) * ‖ψ x‖ ^ 2 := fun x ↦ by
      rw [hy, mulOp_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        ← Real.exp_natCast_mul]
      congr 2
      push_cast
      ring
    have hyn : ‖y‖ ^ 2 = N M t := by
      rw [← tsum_norm_sq]
      exact tsum_congr hyx
    have hact : Memℓp (𝓗.act ψ) 2 := by
      rw [show 𝓗.act ψ = fun x ↦ (E : ℂ) * ψ x from funext hE]
      exact (lp.memℓp ψ).const_mul _
    have hyd : Memℓp (fun x ↦ (𝓗.diag x : ℂ) * y x) 2 := by
      have h := memℓp_mul_comp (memℓp_diag_mul 𝓗 (lp.memℓp ψ) hact)
        (c := fun x ↦ ((Real.exp (t * m M x) : ℝ) : ℂ)) (C := Real.exp (t * M))
        (fun x ↦ by rw [Complex.norm_real]; exact hbd M hM t ht x) 1
      convert h using 1
      funext x
      rw [hy, mulOp_apply, Equiv.Perm.one_apply]
      ring
    have hyΦ : Summable fun x ↦ Φ x * ‖y x‖ ^ 2 := by
      refine Summable.of_norm_bounded (hΦ.norm.mul_left (Real.exp (2 * t * M))) fun x ↦ ?_
      rw [hyx, norm_mul, norm_mul, norm_mul, mul_left_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact hbd M hM (2 * t) (by positivity) x
    have hym : Summable fun x ↦ m M x * ‖y x‖ ^ 2 := by
      refine Summable.of_norm_bounded (hyΦ.norm.add ((summable_norm_sq y).mul_left M)) fun x ↦ ?_
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖y x‖ ^ 2), ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      rcases min_cases (Φ x) M with ⟨h, _⟩ | ⟨h, _⟩
      · change |min (Φ x) M| ≤ _
        rw [h]
        linarith
      · change |min (Φ x) M| ≤ _
        rw [h, abs_of_nonneg hM]
        linarith [abs_nonneg (Φ x)]
    simp_rw [← hyx, ← hyn]
    refine ⟨hym, (Summable.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_right (min_le_left _ _)
      (by positivity)) hym hyΦ).trans ?_⟩
    -- the energy of the tilted state
    have h1 := energy_tilted_le 𝓗 hE (hbd M hM t ht) (w := fun k ↦ t * w k) fun k x ↦ by
      rw [← mul_sub, abs_mul, abs_of_nonneg ht]
      refine mul_le_mul_of_nonneg_left ?_ ht
      refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (hw k x) ?_)
      rw [sub_self, abs_zero]
      exact (abs_nonneg _).trans (hw k x)
    rw [← hy] at h1
    have h2 : ∑ k, 𝓗.bound k * (2 * Real.cosh (t * w k) - 2) ≤ v * (2 * Real.sinh (t / 2)) ^ 2 := by
      have h3 : Real.cosh t - 1 = 2 * Real.sinh (t / 2) ^ 2 := by
        have h4 := Real.cosh_two_mul (t / 2)
        rw [mul_div_cancel₀ t two_ne_zero, Real.cosh_sq] at h4
        linarith
      calc _ ≤ ∑ k, 𝓗.bound k * w k ^ 2 * (2 * Real.cosh t - 2) := sum_le_sum fun k _ ↦ by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (by linarith [cosh_mul_sub_one_le (hw1 k) t]) (hb k)
        _ = (∑ k, 𝓗.bound k * w k ^ 2) * (2 * Real.sinh (t / 2)) ^ 2 := by
            rw [← sum_mul, show 2 * Real.cosh t - 2 = 2 * (Real.cosh t - 1) by ring, h3]
            ring
        _ ≤ _ := by gcongr
    have hy0 : 0 ≤ ‖y‖ ^ 2 := by positivity
    have hsh : 0 ≤ Real.sinh (t / 2) := Real.sinh_nonneg_iff.2 (by positivity)
    have hUt : 0 ≤ U t := by positivity
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hUt hy0) |>.2
    refine (hmean y hyd hyΦ).trans ?_
    have h5 : energy 𝓗.diag (hoppingPart 𝓗) y - E₀ * ‖y‖ ^ 2 ≤
        (E - E₀ + v * (2 * Real.sinh (t / 2)) ^ 2) * ‖y‖ ^ 2 := by
      have h6 := mul_le_mul_of_nonneg_right h2 hy0
      linarith
    have h7 : κ * (E - E₀ + v * (2 * Real.sinh (t / 2)) ^ 2) ≤ U t ^ 2 := by
      have h8 := Real.sq_sqrt (mul_nonneg hκ (sub_nonneg.2 hE₀))
      have h9 := Real.sq_sqrt (mul_nonneg hκ hv0)
      have h10 : 0 ≤ √(κ * (E - E₀)) * (√(κ * v) * Real.sinh (t / 2)) := by positivity
      simp only [hU]
      nlinarith
    calc _ ≤ κ * ((E - E₀ + v * (2 * Real.sinh (t / 2)) ^ 2) * ‖y‖ ^ 2 * ‖y‖ ^ 2) := by gcongr
      _ = κ * (E - E₀ + v * (2 * Real.sinh (t / 2)) ^ 2) * (‖y‖ ^ 2) ^ 2 := by ring
      _ ≤ U t ^ 2 * (‖y‖ ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  -- one step of the integration
  have hinc : ∀ (M : ℝ), 0 ≤ M → ∀ t, 0 ≤ t → ∀ h, 0 ≤ h →
      N M (t + h) ≤ Real.exp (G (t + h + h) - G (t + h)) * N M t := by
    intro M hM t ht h hh
    have hth : 0 ≤ t + h := by positivity
    obtain ⟨h1, h2⟩ := hstep M hM (t + h) hth
    have h3 : ∀ x, Real.exp (-(2 * h * m M x)) * (Real.exp (2 * (t + h) * m M x) * ‖ψ x‖ ^ 2) =
        Real.exp (2 * t * m M x) * ‖ψ x‖ ^ 2 := fun x ↦ by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have h4 := exp_mul_tsum_le (t := 2 * h) (fun x ↦ by positivity) (hsum M hM _ hth) h1 h2
      (by positivity) (by simpa only [h3] using hsum M hM t ht)
    simp_rw [h3] at h4
    have h5 : N M (t + h) ≤ Real.exp (2 * h * U (t + h)) * N M t := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h4
      exact h4
    have h6 : 0 ≤ N M t := tsum_nonneg fun x ↦ by positivity
    exact h5.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hGU _ hth _ hh)) h6)
  have hcont : Continuous G := by
    simp only [hG]
    fun_prop
  -- the integration
  have hbound : ∀ (M : ℝ), 0 ≤ M → N M s ≤ Real.exp (G s - G 0) * ‖ψ‖ ^ 2 := by
    intro M hM
    have hN0 : N M 0 = ‖ψ‖ ^ 2 := by
      rw [← tsum_norm_sq]
      exact tsum_congr fun x ↦ by simp
    have hind : ∀ h : ℝ, 0 ≤ h → ∀ n : ℕ,
        N M (n * h) ≤ Real.exp (G (n * h + h) - G h) * ‖ψ‖ ^ 2 := fun h hh n ↦ by
      induction n with
      | zero => simp [hN0]
      | succ n ih =>
        have h1 := hinc M hM (n * h) (by positivity) h hh
        rw [show ((n + 1 : ℕ) : ℝ) * h = n * h + h by push_cast; ring]
        refine h1.trans ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans (le_of_eq ?_))
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
    have hlim : Tendsto (fun n : ℕ ↦ s / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat s
    have h2 : Tendsto (fun n : ℕ ↦ Real.exp (G (s + s / n) - G (s / n)) * ‖ψ‖ ^ 2) atTop
        (𝓝 (Real.exp (G s - G 0) * ‖ψ‖ ^ 2)) := by
      have h3 : Tendsto (fun n : ℕ ↦ s + s / n) atTop (𝓝 s) := by
        simpa using hlim.const_add s
      exact ((Real.continuous_exp.tendsto _).comp (((hcont.tendsto s).comp h3).sub
        ((hcont.tendsto 0).comp hlim))).mul_const _
    refine ge_of_tendsto h2 ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h4 := hind (s / n) (by positivity) n
    rwa [mul_div_cancel₀ s (Nat.cast_ne_zero.2 hn.ne')] at h4
  -- the limit of large cut-off
  have hpart : ∀ T : Finset X, ∑ x ∈ T, Real.exp (2 * s * Φ x) * ‖ψ x‖ ^ 2 ≤
      Real.exp (G s - G 0) * ‖ψ‖ ^ 2 := fun T ↦ by
    have hM : ∀ x ∈ T, Φ x ≤ ∑ x ∈ T, |Φ x| := fun x hx ↦ (le_abs_self _).trans
      (single_le_sum (f := fun x ↦ |Φ x|) (fun _ _ ↦ abs_nonneg _) hx)
    have hM0 : 0 ≤ ∑ x ∈ T, |Φ x| := sum_nonneg fun _ _ ↦ abs_nonneg _
    refine le_trans (le_of_eq (sum_congr rfl fun x hx ↦ ?_))
      (((hsum _ hM0 s hs).sum_le_tsum T fun x _ ↦ by positivity).trans (hbound _ hM0))
    change _ = Real.exp (2 * s * min (Φ x) _) * _
    rw [min_eq_left (hM x hx)]
  have hGs : G s - G 0 = 2 * √(κ * (E - E₀)) * s + 8 * √(κ * v) * (Real.cosh (s / 2) - 1) := by
    simp only [hG, zero_div, Real.cosh_zero]
    ring
  rw [← hGs]
  have hS : Summable fun x ↦ Real.exp (2 * s * Φ x) * ‖ψ x‖ ^ 2 :=
    summable_of_sum_le (fun x ↦ by positivity) hpart
  exact ⟨hS, hS.tsum_le_of_sum_le hpart⟩

end FluxTail

end LGT
