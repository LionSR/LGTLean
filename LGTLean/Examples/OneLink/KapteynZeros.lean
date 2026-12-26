/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.OneLinkZeros
import LGTLean.Examples.OneLink.WienerSeq
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# No zeros of the `U(N)` one-link integral in Kapteyn's domain

For `Z_N(x) = ∫_{U(N)} exp(x Re Tr U) dU`, `x = N t` complex, and
`κ(t) = |t e^{√(1-t²)} / (1 + √(1-t²))|` (`LGT.OneLink.kapteyn`), this file proves
`Z_N(N t) ≠ 0` whenever `κ(t) ≤ 1`, for every `N`
(`LGT.OneLink.integral_ne_zero_of_kapteyn_le_one`). The curve `κ = 1` bounds the region where the
strong-coupling saddle point dominates: its instanton action is `arccosh(1/t) - √(1-t²)`. This
identification of the curve is not in the sources.

hep-lat/9307016, footnote before Table `tab:Bess_zeros`, calls the domain of the zeros of `Z_N` at
`N = ∞` an open problem; 2604.00095 finds numerically at `N = 5, 11` that the zeros align with the
curve where instantons condense and expects them to fill the region beyond it. Proved here is that
no zero lies on the strong-coupling side, or on the curve, at any `N`; that the zeros approach the
curve is not proved.

## The proof

Let `u = x/2`. A null vector `p` of the Toeplitz matrix of `φ(z) = e^{uz} e^{u/z}` gives
`φ p = g₁ + g₂` with `g₁` supported in degrees `≥ N` and `g₂` in degrees `< 0`. Then
`f = e^{-uz} g₁`, `k = e^{-u/z} g₂` satisfy `f = -P_{≥ N} (ψ k)`, `k = -P_{< 0} (ψ⁻¹ f)` with
`ψ = e^{-uz + u/z}`, whose coefficients are Bessel functions `J_m(x)`. So `f = k = 0` as soon as
`∑_{m > N} (m - N) |J_m(x)|² < 1`. With a weight `ρ^{2m}`, `ρ = e^σ`, the sum of squares is
`I₀(N |t e^σ - conj t e^{-σ}|)` by Parseval's identity (`LGT.OneLink.Wiener.tsum_sq_up_mul_dn`), and
`κ(t) ≤ 1` provides `s` with `|t e^s - conj t e^{-s}| ≤ 2 s`. The choice `σ = max(s, N^{-1/3})`
suffices for all `N`.
-/

open Finset Matrix MeasureTheory

open scoped Nat ComplexConjugate

namespace LGT.OneLink

open Wiener

/-! ### Cauchy–Schwarz for series -/

private theorem tsum_mul_sq_le {ι : Type*} {f g : ι → ℝ} (hf : Summable fun i ↦ f i ^ 2)
    (hg : Summable fun i ↦ g i ^ 2) (hfg : Summable fun i ↦ f i * g i) :
    (∑' i, f i * g i) ^ 2 ≤ (∑' i, f i ^ 2) * ∑' i, g i ^ 2 :=
  le_of_tendsto_of_tendsto' (hfg.hasSum.pow 2) (Filter.Tendsto.mul hf.hasSum hg.hasSum)
    fun s ↦ sum_mul_sq_le_sq_mul_sq s f g

theorem Wiener.summable_sq (a : Wiener) : Summable fun n ↦ ‖a n‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (a.summable.mul_left (∑' k, ‖a k‖))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (a.summable.le_tsum n fun _ _ ↦ norm_nonneg _) (norm_nonneg _)

/-! ### The estimate of a truncated convolution -/

/-- If `ψ_m = ρ^{-m} c_m`, `ρ > 1`, and `a` is supported in `(-∞, -M]`, then `a * ψ` is small
in `[L, ∞)`. -/
private theorem sum_sq_le {a ψ c r : Wiener} {ρ : ℝ} (hρ : 1 < ρ)
    (hψ : ∀ m : ℤ, ‖ψ m‖ = ρ ^ (-m) * ‖c m‖) {M L : ℤ} (ha : ∀ k, -M < k → a k = 0)
    (hr : ∀ n < L, r n = 0) (hr' : ∀ n, L ≤ n → r n = -(a * ψ) n) :
    ∑' n, ‖r n‖ ^ 2 ≤ (∑' n, ‖c n‖ ^ 2) * ((ρ ^ 2) ^ (1 - (L + M)) / (ρ ^ 2 - 1)) *
      ∑' n, ‖a n‖ ^ 2 := by
  have hρ0 : 0 < ρ := by linarith
  set A := ∑' n, ‖a n‖ ^ 2
  set G := ∑' n, ‖c n‖ ^ 2
  have hA : 0 ≤ A := tsum_nonneg fun _ ↦ by positivity
  have hG : 0 ≤ G := tsum_nonneg fun _ ↦ by positivity
  -- one entry
  have h1 : ∀ n, L ≤ n → ‖r n‖ ^ 2 ≤ (ρ ^ 2) ^ (-(n + M)) * (A * G) := by
    intro n hn
    have hc : Summable fun k ↦ ‖c (n - k)‖ ^ 2 := (Equiv.subLeft n).summable_iff.2 c.summable_sq
    have hac : Summable fun k ↦ ‖a k‖ * ‖c (n - k)‖ :=
      (summable_mul a c n).congr fun k ↦ norm_mul _ _
    have h2 : ‖r n‖ ≤ ρ ^ (-(n + M)) * ∑' k, ‖a k‖ * ‖c (n - k)‖ := by
      rw [hr' n hn, norm_neg, mul_apply, ← tsum_mul_left]
      refine (norm_tsum_le_tsum_norm (summable_mul a ψ n)).trans
        ((summable_mul a ψ n).tsum_le_tsum (fun k ↦ ?_) (hac.mul_left _))
      rw [norm_mul, hψ]
      by_cases hk : -M < k
      · rw [ha k hk]; simp
      · have h3 : ρ ^ (-(n - k)) ≤ ρ ^ (-(n + M)) := zpow_le_zpow_right₀ hρ.le (by omega)
        have := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ ‖a k‖ * ‖c (n - k)‖)
        linarith
    have h3 := tsum_mul_sq_le (f := fun k ↦ ‖a k‖) (g := fun k ↦ ‖c (n - k)‖) a.summable_sq hc hac
    have h4 : ∑' k, ‖c (n - k)‖ ^ 2 = G := (Equiv.subLeft n).tsum_eq fun k ↦ ‖c k‖ ^ 2
    rw [h4] at h3
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [mul_pow] at h5
    refine h5.trans ?_
    have e : (ρ ^ (-(n + M))) ^ 2 = (ρ ^ 2) ^ (-(n + M)) := by
      rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]
    rw [e]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  -- the geometric series
  have hq : 1 < ρ ^ 2 := one_lt_pow₀ hρ two_ne_zero
  have hq0 : (ρ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hgeo := (hasSum_geometric_of_lt_one (by positivity) hq0).mul_left
    ((ρ ^ 2) ^ (-(L + M)) * (A * G))
  have h2 : ∑' n, ‖r n‖ ^ 2 = ∑' j : ℕ, ‖r (j + L)‖ ^ 2 := by
    rw [← (Equiv.addRight L).tsum_eq]
    exact tsum_int_eq_nat fun n hn ↦ by simp [hr (n + L) (by omega)]
  have h3 : Summable fun j : ℕ ↦ ‖r (j + L)‖ ^ 2 :=
    ((Equiv.addRight L).summable_iff.2 r.summable_sq).comp_injective
      (i := fun j : ℕ ↦ (j : ℤ)) Nat.cast_injective
  rw [h2]
  refine (h3.tsum_le_tsum (fun j ↦ ?_) hgeo.summable).trans (le_of_eq ?_)
  · refine (h1 (j + L) (by omega)).trans (le_of_eq ?_)
    rw [show -((j : ℤ) + L + M) = -(L + M) + -(j : ℤ) by ring, zpow_add₀ (by positivity),
      _root_.zpow_neg (ρ ^ 2) (j : ℤ), zpow_natCast, inv_pow]
    ring
  · rw [hgeo.tsum_eq, show 1 - (L + M) = -(L + M) + 1 by ring, zpow_add₀ (by positivity), zpow_one]
    have : ρ ^ 2 - 1 ≠ 0 := by linarith
    have h5 : 1 - (ρ ^ 2)⁻¹ ≠ 0 := by linarith
    field_simp

/-! ### Null vectors of the Toeplitz matrix -/

theorem besselI_eq (n : ℤ) {x : ℂ} (hx : x ≠ 0) : besselI n x = (up (x / 2) * dn (x / 2)) n := by
  have hx' : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
  rw [up_mul_dn_apply, besselI, evalC, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [bessel, PowerSeries.coeff_mk, expCoeff, rfac]
  split_ifs with h
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h
    have e : (x / 2) ^ m = (x / 2) ^ n * (x / 2) ^ k := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hx']; congr 1; omega
    rw [hm, Int.toNat_natCast, e]
    push_cast
    rw [← pow_mul, two_mul, pow_add]
    field_simp
  · simp

/-- The two factors are contracted by the same sequence `ψ`: if its weighted square sum is small,
the Toeplitz determinant does not vanish. -/
theorem toepD_ne_zero_of_small {N : ℕ} {u : ℂ} (hu : u ≠ 0) {ρ : ℝ} (hρ : 1 < ρ)
    (hB : (∑' n, ‖(up (-u * ρ) * dn (u / ρ)) n‖ ^ 2) * ((ρ ^ 2) ^ (-(N : ℤ)) / (ρ ^ 2 - 1)) < 1) :
    toepD (fun k ↦ besselI k (2 * u)) N ≠ 0 := by
  intro h0
  have hρ0 : 0 < ρ := by linarith
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 h0
  -- the polynomial with coefficients `v`
  let p : Wiener := ⟨fun n ↦ if h : 0 ≤ n ∧ n < N then v ⟨n.toNat, by omega⟩ else 0, by
    change Summable fun n : ℤ ↦ ‖(if h : 0 ≤ n ∧ n < N then v ⟨n.toNat, by omega⟩ else 0 : ℂ)‖
    refine summable_of_ne_finset_zero (s := Ico 0 (N : ℤ)) fun n hn ↦ ?_
    rw [mem_Ico] at hn
    rw [dite_eq_right hn, norm_zero]⟩
  have hp : ∀ i : Fin N, p (i : ℕ) = v i := fun i ↦ by
    change (if h : (0 : ℤ) ≤ (i : ℕ) ∧ ((i : ℕ) : ℤ) < N then v ⟨((i : ℕ) : ℤ).toNat, by omega⟩
      else 0) = v i
    rw [dite_eq_left ⟨by omega, by have := i.2; omega⟩]
    congr 1
  have hp0 : ∀ n : ℤ, ¬ (0 ≤ n ∧ n < N) → p n = 0 := fun n hn ↦ dite_eq_right hn
  set w₀ := up u * dn u with hw₀
  set g := p * w₀ with hg
  have hg0 : ∀ n : ℤ, 0 ≤ n → n < N → g n = 0 := by
    intro n h1 h2
    lift n to ℕ using h1
    have h3 := congrFun hv0 ⟨n, by omega⟩
    simp only [mulVec, dotProduct, of_apply, Pi.zero_apply] at h3
    rw [hg, mul_apply, ← h3]
    rw [← tsum_fintype (L := .unconditional _)]
    symm
    refine (tsum_congr fun j : Fin N ↦ ?_).trans (Function.Injective.tsum_eq
      (g := fun j : Fin N ↦ ((j : ℕ) : ℤ)) (f := fun k ↦ p k * w₀ (n - k)) (fun i j h ↦ by
        exact Fin.ext (by simpa using h)) fun k hk ↦ ?_)
    · rw [hp, besselI_eq _ (mul_ne_zero two_ne_zero hu), mul_div_cancel_left₀ u two_ne_zero,
        mul_comm]
    · by_contra h
      refine hk ?_
      change p k * w₀ (n - k) = 0
      rw [hp0 k fun h' ↦ h ⟨⟨k.toNat, by omega⟩, by simp only; omega⟩, zero_mul]
  -- the parts of `g` above and below
  let g₁ := g.restrict {n | (N : ℤ) ≤ n}
  let g₂ := g.restrict {n | n < 0}
  have hg12 : g = g₁ + g₂ := by
    ext n
    rw [Wiener.add_apply]
    by_cases h1 : (N : ℤ) ≤ n
    · rw [restrict_of_mem g (s := {n | (N : ℤ) ≤ n}) h1,
        restrict_of_notMem g (s := {n | n < 0}) (by simp only [Set.mem_ofPred_eq]; omega), add_zero]
    · rw [restrict_of_notMem g (s := {n | (N : ℤ) ≤ n}) h1, zero_add]
      by_cases h2 : n < 0
      · rw [restrict_of_mem g (s := {n | n < 0}) h2]
      · rw [restrict_of_notMem g (s := {n | n < 0}) h2, hg0 n (by omega) (by omega)]
  let f := up (-u) * g₁
  let k := dn (-u) * g₂
  have hu1 := up_mul_up_neg u
  have hd1 := dn_mul_dn_neg u
  have ef : dn u * p = f + k * (up (-u) * dn u) := by
    have : up (-u) * g = dn u * p := by rw [hg, hw₀]; linear_combination (dn u * p) * hu1
    rw [← this, hg12]
    simp only [f, k]
    linear_combination -(up (-u) * g₂) * hd1
  have ek : up u * p = k + f * (dn (-u) * up u) := by
    have : dn (-u) * g = up u * p := by rw [hg, hw₀]; linear_combination (up u * p) * hd1
    rw [← this, hg12]
    simp only [f, k]
    linear_combination -(dn (-u) * g₁) * hu1
  -- supports
  have sup : ∀ w : ℂ, ∀ j < (0 : ℤ), up w j = 0 := fun w j hj ↦ expCoeff_of_neg w hj
  have sdn : ∀ w : ℂ, ∀ j : ℤ, 0 < j → dn w j = 0 := fun w j hj ↦
    expCoeff_of_neg w (by omega)
  have suppf : ∀ n < (N : ℤ), f n = 0 := fun n hn ↦
    mul_apply_eq_zero (sup (-u)) (n := N) (fun j hj ↦ restrict_of_notMem g (by
      simp only [Set.mem_ofPred_eq]; omega)) (by omega)
  have suppk : ∀ n : ℤ, -1 < n → k n = 0 := fun n hn ↦
    mul_apply_eq_zero' (sdn (-u)) (n := -1) (fun j hj ↦ restrict_of_notMem g (by
      simp only [Set.mem_ofPred_eq]; omega)) (by omega)
  have ef' : ∀ n : ℤ, (N : ℤ) ≤ n → f n = -(k * (up (-u) * dn u)) n := by
    intro n hn
    have h1 : (dn u * p) n = 0 := mul_apply_eq_zero' (sdn u) (n := (N : ℤ) - 1)
      (fun j hj ↦ hp0 j (by omega)) (by omega)
    rw [ef, Wiener.add_apply] at h1
    linear_combination h1
  have ek' : ∀ n : ℤ, 1 ≤ n → k.refl n = -(f.refl * (up (-u) * dn u)) n := by
    intro n hn
    have h1 : (up u * p) (-n) = 0 := mul_apply_eq_zero (sup u) (n := 0)
      (fun j hj ↦ hp0 j (by omega)) (by omega)
    have h2 : (f.refl * (up (-u) * dn u)) = (f * (dn (-u) * up u)).refl := by
      rw [refl_mul f, refl_mul (dn (-u))]
      have e1 : (dn (-u)).refl = up (-u) := by ext n; simp
      rw [e1]; rfl
    rw [ek, Wiener.add_apply] at h1
    rw [h2, refl_apply, refl_apply]
    linear_combination h1
  -- the scaled sequence
  have hψ : ∀ m : ℤ, ‖(up (-u) * dn u) m‖ = ρ ^ (-m) * ‖(up (-u * ρ) * dn (u / ρ)) m‖ := by
    intro m
    have h1 : (up (-u * ρ) * dn (u / ρ)) m = (ρ : ℂ) ^ m * (up (-u) * dn u) m := by
      rw [up_mul_dn_apply, up_mul_dn_apply, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      rw [expCoeff, expCoeff]
      split_ifs with h
      · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le h
        have e : (ρ : ℂ) ^ i = (ρ : ℂ) ^ m * (ρ : ℂ) ^ j := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hρc]; congr 1; omega
        rw [hi, Int.toNat_natCast, mul_pow, e, div_pow]
        field_simp
      · simp
    rw [h1, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hρ0.le, ← mul_assoc,
      ← zpow_add₀ hρ0.ne', neg_add_cancel, zpow_zero, one_mul]
  -- the two estimates
  have i1 := sum_sq_le hρ hψ (M := 1) (L := N) (a := k) (r := f) suppk suppf ef'
  have i2 := sum_sq_le hρ hψ (M := N) (L := 1) (a := f.refl) (r := k.refl)
    (fun j hj ↦ by rw [refl_apply]; exact suppf _ (by omega))
    (fun j hj ↦ by rw [refl_apply]; exact suppk _ (by omega)) ek'
  have r1 : ∑' n, ‖k.refl n‖ ^ 2 = ∑' n, ‖k n‖ ^ 2 := (Equiv.neg ℤ).tsum_eq fun n ↦ ‖k n‖ ^ 2
  have r2 : ∑' n, ‖f.refl n‖ ^ 2 = ∑' n, ‖f n‖ ^ 2 := (Equiv.neg ℤ).tsum_eq fun n ↦ ‖f n‖ ^ 2
  rw [r1, r2] at i2
  rw [show 1 - ((N : ℤ) + 1) = -N by ring] at i1
  rw [show 1 - (1 + (N : ℤ)) = -N by ring] at i2
  set b := (∑' n, ‖(up (-u * ρ) * dn (u / ρ)) n‖ ^ 2) * ((ρ ^ 2) ^ (-(N : ℤ)) / (ρ ^ 2 - 1))
  have hb0 : 0 ≤ b := mul_nonneg (tsum_nonneg fun _ ↦ by positivity)
    (div_nonneg (by positivity) (by nlinarith))
  have hF : 0 ≤ ∑' n, ‖f n‖ ^ 2 := tsum_nonneg fun _ ↦ by positivity
  have hK : 0 ≤ ∑' n, ‖k n‖ ^ 2 := tsum_nonneg fun _ ↦ by positivity
  have hF0 : ∑' n, ‖f n‖ ^ 2 = 0 := by nlinarith [mul_le_mul_of_nonneg_left i2 hb0]
  have hK0 : ∑' n, ‖k n‖ ^ 2 = 0 := by rw [hF0, mul_zero] at i2; linarith
  have zero_of : ∀ a : Wiener, ∑' n, ‖a n‖ ^ 2 = 0 → a = 0 := by
    intro a h
    ext n
    have := a.summable_sq.le_tsum n fun _ _ ↦ by positivity
    rw [h] at this
    have h1 : ‖a n‖ ^ 2 = 0 := le_antisymm this (by positivity)
    simpa using h1
  have hf0 := zero_of f hF0
  have hk0 := zero_of k hK0
  have hp1 : p = 0 := by
    rw [hf0, hk0] at ef
    linear_combination dn (-u) * ef - p * hd1
  refine hv (funext fun i ↦ ?_)
  rw [← hp i, hp1]; rfl

/-! ### The Bessel function `I₀` -/

private theorem centralBinom_sq_le (k : ℕ) :
    ((k.centralBinom : ℝ)) ^ 2 * (2 * k + 1) ≤ (4 ^ k) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : ((k : ℝ) + 1) * (k + 1).centralBinom = 2 * (2 * k + 1) * k.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have h1 : (0 : ℝ) < (k + 1) ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ h1
    have e : ((k : ℝ) + 1) ^ 2 * (((k + 1).centralBinom : ℝ) ^ 2 * (2 * (k + 1 : ℕ) + 1)) =
        (4 * ((2 * k + 1) * (2 * k + 3))) * ((k.centralBinom : ℝ) ^ 2 * (2 * k + 1)) := by
      push_cast
      linear_combination (2 * (k : ℝ) + 3) *
        (((k : ℝ) + 1) * (k + 1).centralBinom + 2 * (2 * k + 1) * k.centralBinom) * h
    rw [e]
    have h2 := mul_le_mul_of_nonneg_left ih
      (by positivity : (0 : ℝ) ≤ 4 * ((2 * k + 1) * (2 * k + 3)))
    refine h2.trans ?_
    have h3 : (0 : ℝ) ≤ (4 ^ k) ^ 2 := by positivity
    rw [pow_succ (4 : ℝ) k]
    nlinarith

private theorem summable_bessel_sq (r : ℝ) : Summable fun k : ℕ ↦ (r ^ k / k !) ^ 2 := by
  have h := Real.summable_pow_div_factorial |r|
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (h.mul_left (∑' j : ℕ, |r| ^ j / j !))
  have h1 := h.le_tsum k fun _ _ ↦ by positivity
  rw [← sq_abs, abs_div, abs_pow, Nat.abs_cast, sq]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- `I₀(2r)² ≤ e^{4r} / (8r)`. -/
private theorem bessel_sq_le {r : ℝ} (hr : 0 < r) :
    (∑' k : ℕ, (r ^ k / k !) ^ 2) ^ 2 ≤ Real.exp (4 * r) / (8 * r) := by
  have hc := Real.hasSum_cosh (2 * r)
  have hs := (Real.hasSum_sinh (2 * r)).div_const (2 * r)
  let F : ℕ → ℝ := fun k ↦ √((2 * r) ^ (2 * k) / (2 * k)!)
  let G : ℕ → ℝ := fun k ↦ √((2 * r) ^ (2 * k + 1) / (2 * k + 1)! / (2 * r))
  have hF : ∀ k, F k ^ 2 = (2 * r) ^ (2 * k) / (2 * k)! := fun k ↦ Real.sq_sqrt (by positivity)
  have hG : ∀ k, G k ^ 2 = (2 * r) ^ (2 * k + 1) / (2 * k + 1)! / (2 * r) :=
    fun k ↦ Real.sq_sqrt (by positivity)
  have hF' : Summable fun k ↦ F k ^ 2 := by simpa only [hF] using hc.summable
  have hG' : Summable fun k ↦ G k ^ 2 := by simpa only [hG] using hs.summable
  have hFG : Summable fun k ↦ F k * G k := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) (hF'.add hG')
    nlinarith [sq_nonneg (F k - G k), sq_nonneg (F k), sq_nonneg (G k)]
  have hle : ∀ k : ℕ, (r ^ k / k !) ^ 2 ≤ F k * G k := by
    intro k
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hF, hG]
    have h1 := centralBinom_sq_le k
    have h2 : (k.centralBinom : ℝ) * (k ! * k !) = (2 * k)! := by
      have := Nat.choose_mul_factorial_mul_factorial (n := 2 * k) (k := k) (by omega)
      rw [show 2 * k - k = k by omega, ← Nat.centralBinom_eq_two_mul_choose] at this
      rw [← this]; push_cast; ring
    have hk : (0 : ℝ) < k ! := by positivity
    have h3 : (0 : ℝ) < (2 * k)! := by positivity
    have e1 : ((r ^ k / k ! : ℝ) ^ 2) ^ 2 =
        (r ^ (2 * k)) ^ 2 / ((2 * k)! : ℝ) ^ 2 * (k.centralBinom : ℝ) ^ 2 := by
      rw [← h2]
      have : (k.centralBinom : ℝ) ≠ 0 := by exact_mod_cast k.centralBinom_ne_zero
      field_simp
      ring
    have e2 : (2 * r) ^ (2 * k) / (2 * k)! * ((2 * r) ^ (2 * k + 1) / (2 * k + 1)! / (2 * r)) =
        (r ^ (2 * k)) ^ 2 / ((2 * k)! : ℝ) ^ 2 * ((4 ^ k) ^ 2 / (2 * k + 1)) := by
      rw [Nat.factorial_succ, show (4 : ℝ) ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num, pow_succ,
        mul_pow 2 r (2 * k)]
      push_cast
      field_simp
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    exact h1
  have h1 := (summable_bessel_sq r).tsum_le_tsum hle hFG
  have h2 := pow_le_pow_left₀ (tsum_nonneg fun _ ↦ by positivity) h1 2
  refine h2.trans ((tsum_mul_sq_le hF' hG' hFG).trans ?_)
  simp only [hF, hG]
  rw [hc.tsum_eq, hs.tsum_eq, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : Real.cosh (2 * r) * Real.sinh (2 * r) ≤ Real.exp (4 * r) / 4 := by
    rw [Real.cosh_eq, Real.sinh_eq]
    have e1 : Real.exp (4 * r) = Real.exp (2 * r) * Real.exp (2 * r) := by
      rw [← Real.exp_add]; ring_nf
    rw [e1]
    nlinarith [sq_nonneg (Real.exp (-(2 * r)))]
  nlinarith

/-- The numerical inequality behind the main theorem: `I₀(2r)` for `r ≤ R`, against the
geometric factor. -/
private theorem factor_lt_one {n σ r R : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r) (hrR : r ≤ R)
    (hR : 0 < R) (h : Real.exp (4 * (R - n * σ)) < 32 * R * σ ^ 2) :
    (∑' k : ℕ, (r ^ k / k !) ^ 2) * (Real.exp (-(2 * (n * σ))) / (Real.exp σ ^ 2 - 1)) < 1 := by
  set S := ∑' k : ℕ, (R ^ k / k !) ^ 2
  have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  have h1 : ∑' k : ℕ, (r ^ k / k !) ^ 2 ≤ S :=
    (summable_bessel_sq r).tsum_le_tsum (fun k ↦ by gcongr) (summable_bessel_sq R)
  have h2 : 2 * σ ≤ Real.exp σ ^ 2 - 1 := by
    rw [← Real.exp_natCast_mul]
    have := Real.add_one_le_exp ((2 : ℕ) * σ)
    push_cast at this ⊢; linarith
  have h3 : S * Real.exp (-(2 * (n * σ))) < 2 * σ := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    have h4 := mul_le_mul_of_nonneg_right (bessel_sq_le hR)
      (by positivity : 0 ≤ Real.exp (-(2 * (n * σ))) ^ 2)
    rw [mul_pow]
    refine h4.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity), ← Real.exp_natCast_mul, ← Real.exp_add]
    have e : 4 * R + (2 : ℕ) * -(2 * (n * σ)) = 4 * (R - n * σ) := by push_cast; ring
    rw [e]
    linarith
  have h5 : 0 < Real.exp σ ^ 2 - 1 := by linarith
  rw [mul_div_assoc', div_lt_one h5]
  refine lt_of_lt_of_le ?_ h2
  exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_lt h3

private theorem sinh_le {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : Real.sinh σ ≤ σ + σ ^ 3 / 2 := by
  have a1 := abs_le.1 (Real.exp_bound (x := σ) (by rw [abs_of_nonneg h0]; exact h1)
    (n := 4) (by norm_num))
  have a2 := abs_le.1 (Real.exp_bound (x := -σ) (by rw [abs_neg, abs_of_nonneg h0]; exact h1)
    (n := 4) (by norm_num))
  rw [abs_neg] at a2
  rw [abs_of_nonneg h0] at a1 a2
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at a1 a2
  norm_num at a1 a2
  have h3 : σ ^ 4 ≤ σ ^ 3 := pow_le_pow_of_le_one h0 h1 (by norm_num)
  have h4 : 0 ≤ σ ^ 3 := by positivity
  rw [Real.sinh_eq]
  nlinarith [a1.2, a2.1]

/-! ### Kapteyn's domain -/

/-- The estimate for `t` with `|t e^s - conj t e^{-s}| ≤ 2 s`, `s > 0`. -/
private theorem toepD_ne_zero_of_width {N : ℕ} (hN : 0 < N) {t : ℂ} (ht : t ≠ 0) {s : ℝ}
    (hs : 0 < s) (h : ‖t * Real.exp s - conj t * Real.exp (-s)‖ ≤ 2 * s) :
    toepD (fun k ↦ besselI k (N * t)) N ≠ 0 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  -- the square of the norm
  have hsq : ∀ σ : ℝ, ‖t * Real.exp σ - conj t * Real.exp (-σ)‖ ^ 2 =
      ‖t‖ ^ 2 * (Real.exp σ - Real.exp (-σ)) ^ 2 + 4 * t.im ^ 2 := by
    intro σ
    have e : Real.exp σ * Real.exp (-σ) = 1 := by rw [← Real.exp_add]; simp
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    linear_combination 4 * t.im ^ 2 * e
  have hd : ∀ σ : ℝ, Real.exp σ - Real.exp (-σ) = 2 * Real.sinh σ := fun σ ↦ by
    rw [Real.sinh_eq]; ring
  have hsinh : s ≤ Real.sinh s := Real.self_le_sinh_iff.2 hs.le
  have h1 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [hsq, hd] at h1
  have ht1 : ‖t‖ ^ 2 ≤ 1 := by
    have h2 : 0 < Real.sinh s ^ 2 := pow_pos (hs.trans_le hsinh) 2
    have h3 : s ^ 2 ≤ Real.sinh s ^ 2 := pow_le_pow_left₀ hs.le hsinh 2
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_lt_mul_of_pos_right hc h2, sq_nonneg t.im]
  -- larger values of the width
  have hwide : ∀ σ, s ≤ σ → ‖t * Real.exp σ - conj t * Real.exp (-σ)‖ ≤ 2 * Real.sinh σ := by
    intro σ hσ
    have h2 : Real.sinh s ≤ Real.sinh σ := Real.sinh_le_sinh.2 hσ
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [hsq, hd]
    have h3 : s ^ 2 ≤ Real.sinh s ^ 2 := pow_le_pow_left₀ hs.le hsinh 2
    have h4 : Real.sinh s ^ 2 ≤ Real.sinh σ ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    nlinarith [mul_le_mul_of_nonneg_right ht1 (sub_nonneg.2 h4)]
  -- the reduction to a choice of `σ`
  have key : ∀ σ R : ℝ, 0 < σ → 0 < R →
      N * (‖t * Real.exp σ - conj t * Real.exp (-σ)‖ / 2) ≤ R →
      Real.exp (4 * (R - N * σ)) < 32 * R * σ ^ 2 →
      toepD (fun k ↦ besselI k (N * t)) N ≠ 0 := by
    intro σ R hσ hR hrR hlt
    have hu : (N * t / 2 : ℂ) ≠ 0 := by
      refine div_ne_zero (mul_ne_zero ?_ ht) two_ne_zero
      exact_mod_cast hN.ne'
    have h2 := toepD_ne_zero_of_small (N := N) hu (ρ := Real.exp σ) (Real.one_lt_exp_iff.2 hσ) (by
      rw [tsum_sq_up_mul_dn]
      have e1 : ‖-(N * t / 2 : ℂ) * (Real.exp σ : ℝ) + conj ((N * t / 2 : ℂ) / (Real.exp σ : ℝ))‖ =
          N * (‖t * Real.exp σ - conj t * Real.exp (-σ)‖ / 2) := by
        have : -(N * t / 2 : ℂ) * (Real.exp σ : ℝ) + conj ((N * t / 2 : ℂ) / (Real.exp σ : ℝ)) =
            -((N / 2 : ℝ) : ℂ) * (t * Real.exp σ - conj t * Real.exp (-σ)) := by
          rw [map_div₀, map_div₀, map_mul, Complex.conj_natCast, Complex.conj_ofReal,
            Complex.conj_ofNat, Real.exp_neg]
          push_cast
          field_simp
          ring
        rw [this, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        ring
      have e2 : (Real.exp σ ^ 2) ^ (-(N : ℤ)) = Real.exp (-(2 * (N * σ))) := by
        rw [_root_.zpow_neg, zpow_natCast, ← pow_mul, ← Real.exp_natCast_mul, ← Real.exp_neg]
        congr 1; push_cast; ring
      rw [e1, e2]
      exact factor_lt_one hσ (by positivity) hrR hR hlt)
    rwa [mul_div_cancel₀ _ two_ne_zero] at h2
  rcases le_or_gt 1 (N * s ^ 3) with hc | hc
  · refine key s (N * s) hs (by positivity) (by nlinarith) ?_
    rw [sub_self, mul_zero, Real.exp_zero]
    nlinarith
  · -- the width `N ^ (-1/3)`
    obtain ⟨σ, hσ0, hσ⟩ : ∃ σ : ℝ, 0 < σ ∧ N * σ ^ 3 = 1 := by
      refine ⟨((N : ℝ)⁻¹) ^ ((3 : ℕ) : ℝ)⁻¹, by positivity, ?_⟩
      rw [Real.rpow_inv_natCast_pow (by positivity) (by norm_num), mul_inv_cancel₀ hn.ne']
    have hsσ : s ≤ σ := by
      refine le_of_lt (lt_of_pow_lt_pow_left₀ 3 hσ0.le ?_)
      exact lt_of_mul_lt_mul_left (hc.trans_eq hσ.symm) hn.le
    have hσ1 : σ ≤ 1 := by
      by_contra hc'
      rw [not_le] at hc'
      have : 1 < σ ^ 3 := one_lt_pow₀ hc' (by norm_num)
      nlinarith
    have hσs : σ ≤ Real.sinh σ := Real.self_le_sinh_iff.2 hσ0.le
    have hsp : 0 < Real.sinh σ := by linarith
    refine key σ (N * Real.sinh σ) hσ0 (by positivity) ?_ ?_
    · have := hwide σ hsσ
      exact mul_le_mul_of_nonneg_left (by linarith) hn.le
    · have h2 := sinh_le hσ0.le hσ1
      have h3 : 4 * (N * Real.sinh σ - N * σ) ≤ 2 := by
        have := mul_le_mul_of_nonneg_left h2 hn.le
        nlinarith
      have h4 : Real.exp 2 < 8 := by
        have h5 := Real.exp_one_lt_d9
        have h6 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [h6]
        nlinarith [Real.exp_pos 1]
      refine (Real.exp_le_exp.2 h3).trans_lt (h4.trans ?_)
      have h5 : N * σ * σ ^ 2 ≤ N * Real.sinh σ * σ ^ 2 := by gcongr
      nlinarith

/-- Kapteyn's function `|t e^{√(1-t²)} / (1 + √(1-t²))|`, with the root of nonnegative real
part. -/
noncomputable def kapteyn (t : ℂ) : ℝ :=
  ‖t * Complex.exp ((1 - t ^ 2) ^ (1 / 2 : ℂ)) / (1 + (1 - t ^ 2) ^ (1 / 2 : ℂ))‖

private theorem re_sqrt_nonneg (z : ℂ) : 0 ≤ (z ^ (1 / 2 : ℂ)).re := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [Complex.zero_cpow (by norm_num)]; simp
  rw [Complex.cpow_def_of_ne_zero hz, Complex.exp_re]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  have e : (Complex.log z * (1 / 2)).im = z.arg / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.mul_im]
    simp [Complex.log_im]; ring
  rw [e]
  constructor <;> linarith

variable {N : ℕ} (μ : Measure (unitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]

/-- **No zeros in Kapteyn's domain, for every `N`**: the `U(N)` one-link integral at the coupling
`x = N t` does not vanish if `kapteyn t ≤ 1`. -/
theorem integral_ne_zero_of_kapteyn_le_one {t : ℂ} (ht : kapteyn t ≤ 1) :
    ∫ g, Complex.exp (N * t * (inclU N g).trace.re) ∂μ ≠ 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  set w : ℂ := (1 - t ^ 2) ^ (1 / 2 : ℂ) with hw
  have hw2 : w ^ 2 = 1 - t ^ 2 := by
    rw [hw, ← Complex.cpow_nat_mul]; norm_num
  have hre : 0 ≤ w.re := re_sqrt_nonneg _
  have h1w : 1 + w ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp at this; linarith
  -- the width
  set η : ℂ := (1 + w) / t with hη
  have hη0 : η ≠ 0 := div_ne_zero h1w ht0
  set s := Real.log ‖η‖ with hs
  have hes : Real.exp s = ‖η‖ := Real.exp_log (norm_pos_iff.2 hη0)
  have hres : w.re ≤ s := by
    rw [hs, Real.le_log_iff_exp_le (norm_pos_iff.2 hη0), hη, norm_div,
      le_div_iff₀ (norm_pos_iff.2 ht0)]
    rw [kapteyn, ← hw, norm_div, norm_mul, Complex.norm_exp, div_le_one (norm_pos_iff.2 h1w)] at ht
    linarith
  have hwidth : ‖t * Real.exp s - conj t * Real.exp (-s)‖ = 2 * w.re := by
    have a1 : ‖(η / ‖η‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hη0)]
    have hn0 : (‖η‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hη0
    have a2 : conj t * (‖η‖ : ℂ)⁻¹ * (η / ‖η‖) = conj (1 - w) := by
      have b1 : (‖η‖ : ℂ) ^ 2 = conj η * η := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; ring
      have b2 : t = (1 - w) * η := by
        rw [hη]; field_simp; linear_combination hw2
      have b3 : conj η ≠ 0 := (map_ne_zero _).2 hη0
      have b4 : conj t = conj (1 - w) * conj η := by rw [← map_mul, ← b2]
      rw [b4]
      field_simp
      linear_combination -(conj (1 - w)) * b1
    have a3 : t * (‖η‖ : ℂ) * (η / ‖η‖) = 1 + w := by
      rw [hη] at hn0 ⊢; field_simp
    have a4 : (t * Real.exp s - conj t * Real.exp (-s)) * (η / ‖η‖) = ((2 * w.re : ℝ) : ℂ) := by
      rw [Real.exp_neg, hes, Complex.ofReal_inv, sub_mul, a3, a2, map_sub, map_one,
        ← Complex.add_conj]
      ring
    have a5 := congrArg norm a4
    rwa [norm_mul, a1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at a5
  rcases (hre.trans hres).eq_or_lt with h0 | hs0
  · -- a real coupling
    have h1 : w.re = 0 := le_antisymm (by rw [h0]; exact hres) hre
    rw [h1, ← h0] at hwidth
    have h2 : conj t = t := by
      have : t - conj t = 0 := by simpa using hwidth
      linear_combination -this
    obtain ⟨r, rfl⟩ := Complex.conj_eq_iff_real.1 h2
    have e : ∀ g, Complex.exp (N * r * (inclU N g).trace.re) =
        ((Real.exp (N * r * (inclU N g).trace.re) : ℝ) : ℂ) := fun g ↦ by push_cast; rfl
    simp only [e]
    rw [integral_complex_ofReal]
    have hcont : Continuous fun g ↦ (inclU N g).trace := (continuous_inclU (N := N)).matrix_trace
    have hi : Integrable (fun g ↦ Real.exp (N * r * (inclU N g).trace.re)) μ :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _)
    exact_mod_cast (integral_exp_pos hi).ne'
  · rw [integral_exp_mul_re_trace]
    exact toepD_ne_zero_of_width hN ht0 hs0 (by rw [hwidth]; linarith)

end LGT.OneLink
