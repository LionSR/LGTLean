/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.BootstrapScales

/-!
# Functions of the scale bounded by a power times powers of the logarithm

A function `f` of the scale `n` has the order `s` (`LGT.PowLog s f`) if `|f n| ≤ C (log n)^k n^s`
for `n` large. The orders of sums, products and powers are computed from those of the factors, and
`f n ≤ n^t` for `n` large if `s < t` (`LGT.PowLog.eventually_le`). This reduces the choice of the
exponents in the scan of a collar to linear inequalities.

The scales of the scan are of this kind: the number `D` of the look-ahead, the width `m` of a window
and the number `K` of the bands (`LGT.PowLog.scanner_D`, `LGT.PowLog.inv_scanner_m`,
`LGT.PowLog.inv_scanner_K`).

The bound of the selected energy (`LGT.eventually_scanEnergy_le`) is used in
`LGTLean/States/ScanBounds.lean`.

The statements mention no gauge theory and belong in TNLean.
-/

open Filter TNLean.PEPS.AreaLaw TNLean.PEPS.AreaLaw.Scan LGT.BootstrapScales

noncomputable section

namespace LGT

/-- `f` is bounded by a power of `log n` times `n^s`, for `n` large. -/
def PowLog (s : ℝ) (f : ℕ → ℝ) : Prop :=
  PolyLog atTop (fun n : ℕ ↦ n) fun n ↦ f n * (n : ℝ) ^ (-s)

namespace PowLog

variable {f f' : ℕ → ℝ} {s t : ℝ}

private theorem hN : Tendsto (fun n : ℕ ↦ n) atTop atTop := tendsto_id

theorem mono (hf : PowLog s f) (h : ∀ᶠ n : ℕ in atTop, |f' n| ≤ |f n|) : PowLog s f' :=
  PolyLog.mono hf (by
    filter_upwards [h] with n h
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _))

theorem of_le (hf : PowLog s f) (hst : s ≤ t) : PowLog t f :=
  PolyLog.mono hf (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith))

theorem of_polyLog (hf : PolyLog atTop (fun n : ℕ ↦ n) f) : PowLog 0 f := by
  simpa [PowLog] using hf

theorem const (c : ℝ) : PowLog 0 fun _ ↦ c := of_polyLog (.const hN c)

theorem log_pow (k : ℕ) : PowLog 0 fun n ↦ Real.log n ^ k :=
  of_polyLog ⟨1, k, zero_le_one, Eventually.of_forall fun n ↦ by
    rw [abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg n) k), one_mul]⟩

theorem self (s : ℝ) : PowLog s fun n ↦ (n : ℝ) ^ s :=
  (PolyLog.const hN 1).mono (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← Real.rpow_add (by exact_mod_cast hn), add_neg_cancel, Real.rpow_zero])

theorem natCast : PowLog 1 fun n ↦ (n : ℝ) := by simpa using self 1

theorem add (hf : PowLog s f) (hf' : PowLog s f') : PowLog s fun n ↦ f n + f' n := by
  simpa only [PowLog, add_mul] using PolyLog.add hN hf hf'

theorem mul (hf : PowLog s f) (hf' : PowLog t f') : PowLog (s + t) fun n ↦ f n * f' n :=
  (PolyLog.mul hf hf').mono (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [neg_add, Real.rpow_add (by exact_mod_cast hn), mul_mul_mul_comm])

theorem const_mul (c : ℝ) (hf : PowLog s f) : PowLog s fun n ↦ c * f n := by
  simpa using (const c).mul hf

theorem rpow (hf : PowLog s f) {r : ℝ} (hr : 0 ≤ r) : PowLog (s * r) fun n ↦ f n ^ r :=
  (PolyLog.rpow hN (PolyLog.abs hf) hr).mono (Eventually.of_forall fun n ↦ by
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (-(s * r))), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (-s)),
      Real.mul_rpow (abs_nonneg _) (by positivity), ← Real.rpow_mul h0, neg_mul]
    refine (mul_le_mul_of_nonneg_right (Real.abs_rpow_le_abs_rpow _ _) (by positivity)).trans
      (le_abs_self _))

theorem pow (hf : PowLog s f) (k : ℕ) : PowLog (s * k) fun n ↦ f n ^ k := by
  simpa only [Real.rpow_natCast] using hf.rpow (Nat.cast_nonneg k)

/-- **A function of the order `s` is at most `n^t`** for `s < t` and `n` large. -/
theorem eventually_le (hf : PowLog s f) (hst : s < t) :
    ∀ᶠ n : ℕ in atTop, |f n| ≤ (n : ℝ) ^ t := by
  filter_upwards [PolyLog.eventually_le_rpow hN hf (sub_pos.2 hst), eventually_gt_atTop 0]
    with n h hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (-s)), Real.rpow_neg hn0.le,
    ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← Real.rpow_add hn0, sub_add_cancel] at h
  exact h

/-! ### The scales of the scan -/

variable (F : ScannerExponents)

theorem scanner_D : PowLog F.kappa fun n ↦ (F.D n : ℝ) :=
  ((self F.kappa).const_mul 2).mono (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ F.kappa :=
      Real.one_le_rpow (by exact_mod_cast hn) F.kappa_pos.le
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ F.kappa)).le
    unfold ScannerExponents.D
    linarith)

theorem mu_pos : 0 < F.mu := F.kappa_pos.trans F.kappa_lt_mu

theorem scanner_m : PowLog F.mu fun n ↦ (F.m n : ℝ) :=
  (self F.mu).mono (Eventually.of_forall fun n ↦ by
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
    exact Nat.floor_le (by positivity))

theorem half_rpow_le_floor {n : ℕ} {s : ℝ} (hn : 2 ≤ (n : ℝ) ^ s) :
    (n : ℝ) ^ s / 2 ≤ ⌊(n : ℝ) ^ s⌋₊ := by
  have := Nat.lt_floor_add_one ((n : ℝ) ^ s)
  linarith

theorem eventually_le_rpow (c : ℝ) (hs : 0 < s) : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) ^ s := by
  filter_upwards [(const c).eventually_le hs] with n h using (le_abs_self c).trans h

theorem inv_scanner_m : PowLog (-F.mu) fun n ↦ (F.m n : ℝ)⁻¹ :=
  ((self (-F.mu)).const_mul 2).mono (by
    filter_upwards [eventually_le_rpow 2 (mu_pos F)] with n hn
    have h1 := half_rpow_le_floor hn
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
      Real.rpow_neg (Nat.cast_nonneg n)]
    calc ((F.m n : ℝ))⁻¹ ≤ ((n : ℝ) ^ F.mu / 2)⁻¹ := inv_anti₀ (by linarith) h1
      _ = _ := by rw [inv_div, div_eq_mul_inv])

/-- The number of the bands is at least `n^(1 - ℓ - μ) / 32`. -/
theorem eventually_scanner_K_ge :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 - F.ell - F.mu) / 32 ≤ F.K n := by
  have h0 : 0 < 1 - F.ell - F.mu := by linarith [F.mu_lt_one_sub_ell]
  filter_upwards [eventually_le_rpow 2 (mu_pos F), eventually_le_rpow 32 h0,
    eventually_le_rpow 2 (by linarith [F.ell_lt_one] : 0 < 1 - F.ell), eventually_gt_atTop 0]
    with n h1 h2 h3 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm := half_rpow_le_floor h1
  have hL := half_rpow_le_floor h3
  have hm' : (F.m n : ℝ) ≤ (n : ℝ) ^ F.mu := Nat.floor_le (by positivity)
  have hm0 : (0 : ℝ) < F.m n := lt_of_lt_of_le (by linarith) hm
  have hmN : 0 < 8 * F.m n := by
    have : 0 < F.m n := by exact_mod_cast hm0
    omega
  have hK : (F.L n : ℝ) < 8 * F.m n * (F.K n + 1) := by
    have := Nat.lt_mul_div_succ (F.L n) hmN
    exact_mod_cast this
  have h4 : (n : ℝ) ^ (1 - F.ell) = (n : ℝ) ^ (1 - F.ell - F.mu) * (n : ℝ) ^ F.mu := by
    rw [← Real.rpow_add hn0, sub_add_cancel]
  have h5 : (n : ℝ) ^ (1 - F.ell) / 2 ≤ F.L n := hL
  rw [h4] at h5
  have h6 : (8 : ℝ) * F.m n * (F.K n + 1) ≤ 8 * (n : ℝ) ^ F.mu * (F.K n + 1) := by gcongr
  have h7 : (n : ℝ) ^ (1 - F.ell - F.mu) / 2 ≤ 8 * (F.K n + 1) := by
    refine le_of_mul_le_mul_right ?_ (by linarith : 0 < (n : ℝ) ^ F.mu)
    linarith
  linarith

theorem inv_scanner_K : PowLog (-(1 - F.ell - F.mu)) fun n ↦ (F.K n : ℝ)⁻¹ :=
  ((self (-(1 - F.ell - F.mu))).const_mul 32).mono (by
    filter_upwards [eventually_scanner_K_ge F, eventually_gt_atTop 0] with n h hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), Real.rpow_neg hn0.le]
    calc ((F.K n : ℝ))⁻¹ ≤ ((n : ℝ) ^ (1 - F.ell - F.mu) / 32)⁻¹ :=
          inv_anti₀ (by positivity) h
      _ = _ := by rw [inv_div, div_eq_mul_inv])

/-- The number of the bands is at most `n^(1 - ℓ)`. -/
theorem scanner_K_le (n : ℕ) : (F.K n : ℝ) ≤ (n : ℝ) ^ (1 - F.ell) := by
  have h : (F.K n : ℝ) ≤ F.L n := by exact_mod_cast Nat.div_le_self _ _
  exact h.trans (Nat.floor_le (by positivity))

end PowLog

open PowLog

/-- **The energy of the scan is small.** Let `W ≥ 1` have the order `ω`, let the logarithms `u` and
the budget `v` have the order `1 + e`, and the numbers `C₁` the order zero. If the exponents satisfy
the linear inequalities below, the energy bound of the scan with `p₀ = n^(-ν)` and `p₁ = 2 n^(-ν)`
implies `δ ≤ n^(-ζ)`, for `n` large. Here `x` is a lower bound of the exponent of the density. -/
theorem eventually_scanEnergy_le (F : ScannerExponents) {g C P e ω ζ x : ℝ} (k : ℕ) (hg : 0 < g)
    (hC : 0 ≤ C) {W U V M : ℕ → ℝ} (hW : PowLog ω W) (hU : PowLog (1 + e) U)
    (hV : PowLog (1 + e) V) (hM : PowLog 0 M) (hω : 0 ≤ ω)
    (hx1 : F.nu + e - F.mu + ω ≤ -x) (hx2 : F.nu + ω + (ω - (1 - F.ell - F.mu)) / 4 ≤ -x)
    (h1 : 2 * ω + F.ell + 2 * F.kappa - x / 8 < -ζ) (h2 : 2 * ω + F.ell + 2 * F.kappa - P < -ζ)
    (h3 : 2 * ω + F.ell + 2 * F.kappa - F.nu < -ζ) (h4 : ζ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ e₁ δ η u v C₁ : ℝ, 1 ≤ W n → 0 ≤ C₁ → C₁ ≤ M n → 0 ≤ u → u ≤ U n →
      0 ≤ v → v ≤ V n → e₁ ≤ (n : ℝ) ^ (-1 : ℝ) → η ≤ (n : ℝ) ^ (-1 : ℝ) →
      g * δ ≤ e₁ + C * Real.log n ^ k * W n ^ 2 * (n : ℝ) ^ F.ell * (F.D n : ℝ) ^ 2 *
        ((2 * (C₁ + 1) / (W n * (n * F.m n) * (2 * (n : ℝ) ^ (-F.nu) - (n : ℝ) ^ (-F.nu))) *
          (u + W n * v + 2 * n * F.m n *
            (C * Real.log n ^ k * W n * (W n / F.K n) ^ (1 / 4 : ℝ)))) ^ (1 / 8 : ℝ) +
          (n : ℝ) ^ (-P) + 2 * (n : ℝ) ^ (-F.nu)) + η →
      δ ≤ (n : ℝ) ^ (-ζ) := by
  let c : ℕ → ℝ := fun n ↦ C * Real.log n ^ k
  have hc : PowLog 0 c := (log_pow k).const_mul C
  let Q : ℕ → ℝ := fun n ↦ 2 * (M n + 1) * ((n : ℝ) ^ (-1 : ℝ) * (F.m n : ℝ)⁻¹ * (n : ℝ) ^ F.nu) *
    (U n + W n * V n + 2 * (n * F.m n * (c n * W n * (W n * (F.K n : ℝ)⁻¹) ^ (1 / 4 : ℝ))))
  let G : ℕ → ℝ := fun n ↦ g⁻¹ * ((n : ℝ) ^ (-1 : ℝ) + (n : ℝ) ^ (-1 : ℝ) +
    c n * W n ^ 2 * (n : ℝ) ^ F.ell * (F.D n : ℝ) ^ 2 *
      (Q n ^ (1 / 8 : ℝ) + (n : ℝ) ^ (-P) + 2 * (n : ℝ) ^ (-F.nu)))
  -- the orders
  have hQ : PowLog (-x) Q := by
    have a1 := (hM.add (const 1)).const_mul 2
    have a2 := ((self (-1)).mul (inv_scanner_m F)).mul (self F.nu)
    have a3 := (hU.of_le (by linarith : 1 + e ≤ 1 + F.mu - F.nu - x)).add
      ((hW.mul hV).of_le (by linarith : ω + (1 + e) ≤ 1 + F.mu - F.nu - x))
    have a4 := ((natCast.mul (scanner_m F)).mul ((hc.mul hW).mul
      ((hW.mul (inv_scanner_K F)).rpow (by norm_num : (0 : ℝ) ≤ 1 / 4)))).const_mul 2
    exact ((a1.mul a2).mul (a3.add (a4.of_le (by linarith)))).of_le (by linarith)
  have hG : PowLog (max (-1) (max (2 * ω + F.ell + 2 * F.kappa - x / 8)
      (max (2 * ω + F.ell + 2 * F.kappa - P) (2 * ω + F.ell + 2 * F.kappa - F.nu)))) G := by
    set y := max (-1) (max (2 * ω + F.ell + 2 * F.kappa - x / 8)
      (max (2 * ω + F.ell + 2 * F.kappa - P) (2 * ω + F.ell + 2 * F.kappa - F.nu)))
    have y1 : -1 ≤ y := le_max_left _ _
    have y2 : 2 * ω + F.ell + 2 * F.kappa - x / 8 ≤ y :=
      (le_max_left _ _).trans (le_max_right _ _)
    have y3 : 2 * ω + F.ell + 2 * F.kappa - P ≤ y :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have y4 : 2 * ω + F.ell + 2 * F.kappa - F.nu ≤ y :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have a1 : PowLog (2 * ω + F.ell + 2 * F.kappa) fun n ↦
        c n * W n ^ 2 * (n : ℝ) ^ F.ell * (F.D n : ℝ) ^ 2 :=
      (((hc.mul (hW.pow 2)).mul (self F.ell)).mul ((scanner_D F).pow 2)).of_le
        (by push_cast; linarith)
    have a2 := (((hQ.rpow (by norm_num : (0 : ℝ) ≤ 1 / 8)).of_le
      (by linarith : -x * (1 / 8) ≤ y - (2 * ω + F.ell + 2 * F.kappa))).add
        ((self (-P)).of_le (by linarith : -P ≤ y - (2 * ω + F.ell + 2 * F.kappa)))).add
          (((self (-F.nu)).const_mul 2).of_le
            (by linarith : -F.nu ≤ y - (2 * ω + F.ell + 2 * F.kappa)))
    exact ((((self (-1)).of_le y1).add ((self (-1)).of_le y1)).add
      ((a1.mul a2).of_le (by linarith))).const_mul g⁻¹
  have hlt : max (-1) (max (2 * ω + F.ell + 2 * F.kappa - x / 8)
      (max (2 * ω + F.ell + 2 * F.kappa - P) (2 * ω + F.ell + 2 * F.kappa - F.nu))) < -ζ :=
    max_lt (by linarith) (max_lt h1 (max_lt h2 h3))
  filter_upwards [hG.eventually_le hlt, eventually_gt_atTop 0,
    eventually_le_rpow 2 (mu_pos F)] with n hn hn1 hm e₁ δ η u v C₁ hW1 hC1 hC₁ hu hu' hv hv'
      he hη hδ
  refine le_trans ?_ ((le_abs_self _).trans hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hm0 : (0 : ℝ) < F.m n := lt_of_lt_of_le (by linarith) (half_rpow_le_floor hm)
  have hc0 : 0 ≤ c n := mul_nonneg hC (pow_nonneg (Real.log_natCast_nonneg n) k)
  have hW0 : 0 < W n := by linarith
  have hM0 : 0 ≤ M n := hC1.trans hC₁
  have hQle : 2 * (C₁ + 1) / (W n * (n * F.m n) * (2 * (n : ℝ) ^ (-F.nu) - (n : ℝ) ^ (-F.nu))) *
      (u + W n * v + 2 * n * F.m n * (c n * W n * (W n / F.K n) ^ (1 / 4 : ℝ))) ≤ Q n := by
    have b1 : 2 * (C₁ + 1) / (W n * (n * F.m n) * (2 * (n : ℝ) ^ (-F.nu) - (n : ℝ) ^ (-F.nu))) ≤
        2 * (M n + 1) * ((n : ℝ) ^ (-1 : ℝ) * (F.m n : ℝ)⁻¹ * (n : ℝ) ^ F.nu) := by
      have b2 : 2 * (n : ℝ) ^ (-F.nu) - (n : ℝ) ^ (-F.nu) = ((n : ℝ) ^ F.nu)⁻¹ := by
        rw [Real.rpow_neg hn0.le]; ring
      rw [b2, Real.rpow_neg_one, div_eq_mul_inv, mul_inv, mul_inv, mul_inv, inv_inv]
      have b3 : (W n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hW1
      have b4 : 0 ≤ (n : ℝ)⁻¹ * (F.m n : ℝ)⁻¹ * (n : ℝ) ^ F.nu := by positivity
      calc _ = 2 * (C₁ + 1) * ((W n)⁻¹ * ((n : ℝ)⁻¹ * (F.m n : ℝ)⁻¹ * (n : ℝ) ^ F.nu)) := by ring
        _ ≤ 2 * (M n + 1) * (1 * ((n : ℝ)⁻¹ * (F.m n : ℝ)⁻¹ * (n : ℝ) ^ F.nu)) := by gcongr
        _ = _ := by rw [one_mul]
    have b5 : u + W n * v + 2 * n * F.m n * (c n * W n * (W n / F.K n) ^ (1 / 4 : ℝ)) ≤
        U n + W n * V n +
          2 * (n * F.m n * (c n * W n * (W n * (F.K n : ℝ)⁻¹) ^ (1 / 4 : ℝ))) := by
      rw [div_eq_mul_inv, mul_assoc 2 (n : ℝ), mul_assoc 2]
      gcongr
    exact mul_le_mul b1 b5 (by positivity) (by positivity)
  have hQ0 : 0 ≤ 2 * (C₁ + 1) /
      (W n * (n * F.m n) * (2 * (n : ℝ) ^ (-F.nu) - (n : ℝ) ^ (-F.nu))) *
      (u + W n * v + 2 * n * F.m n * (c n * W n * (W n / F.K n) ^ (1 / 4 : ℝ))) := by
    have : 0 < 2 * (n : ℝ) ^ (-F.nu) - (n : ℝ) ^ (-F.nu) := by
      have : 0 < (n : ℝ) ^ (-F.nu) := by positivity
      linarith
    positivity
  have hmain : g * δ ≤ (n : ℝ) ^ (-1 : ℝ) + (n : ℝ) ^ (-1 : ℝ) +
      c n * W n ^ 2 * (n : ℝ) ^ F.ell * (F.D n : ℝ) ^ 2 *
        (Q n ^ (1 / 8 : ℝ) + (n : ℝ) ^ (-P) + 2 * (n : ℝ) ^ (-F.nu)) := by
    refine hδ.trans ?_
    have b6 : c n * W n ^ 2 * (n : ℝ) ^ F.ell * (F.D n : ℝ) ^ 2 *
        ((2 * (C₁ + 1) / (W n * (n * F.m n) * (2 * (n : ℝ) ^ (-F.nu) - (n : ℝ) ^ (-F.nu))) *
          (u + W n * v + 2 * n * F.m n *
            (c n * W n * (W n / F.K n) ^ (1 / 4 : ℝ)))) ^ (1 / 8 : ℝ) +
          (n : ℝ) ^ (-P) + 2 * (n : ℝ) ^ (-F.nu)) ≤
      c n * W n ^ 2 * (n : ℝ) ^ F.ell * (F.D n : ℝ) ^ 2 *
        (Q n ^ (1 / 8 : ℝ) + (n : ℝ) ^ (-P) + 2 * (n : ℝ) ^ (-F.nu)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := Real.rpow_le_rpow hQ0 hQle (by norm_num : (0 : ℝ) ≤ 1 / 8)
      linarith
    simp only [c] at b6 ⊢
    linarith
  change δ ≤ g⁻¹ * _
  rwa [← div_eq_inv_mul, le_div_iff₀ hg, mul_comm]

end LGT
