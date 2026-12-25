/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FiniteRangeRegister

/-!
# The size of a register for correlation functions of the vacuum

The error bound of `LGT.YangMills.IsLinkBasis.norm_vacuumCorrelation_sub_register_le` has three
parts: the sites outside the light cone, the state on the light cone, and the heights above the
cutoff. For a time `T`, an accuracy `ε`, the strength `χ` of the magnetic energy, the rate `ρ` of
the decay of the correlations and the radius `r` of the supports this file defines

* `LGT.YangMills.coneRadius`, `ℓ = r + ⌈(128 χ T + log(1 + 72·4^r χ d 3^d T / ε)) / log 2⌉`;
* `LGT.YangMills.boxMargin`, `m = 1 + ⌈(log(48 / ε) + d (2ℓ+1)^d) / log(1/ρ)⌉`, the distance of the
  light cone from the boundary of the box and the cutoff of the state;
* `LGT.YangMills.boxRadius`, `L = ℓ + m`;
* `LGT.YangMills.heightMargin`, `m' = ⌈e² χ T + log(12 d (2L+1)^d / ε)⌉`, with
  `LGT.YangMills.registerCutoff`, `M = m + j + m'`;
* `LGT.YangMills.trotterSteps`, the number of steps of the product formula;

and proves that the three parts add up to at most `ε`
(`LGT.YangMills.sum_errors_le`), and that at fixed `χ`, `ρ`, `r`, `d ≥ 1` all these numbers are at
most a constant times `(1 + T + log(1/ε))^d` (`LGT.YangMills.exists_registerSize_le`), and the
number of gates at most a constant times `(1 + T + log(1/ε))^{3d² + 4d + 2} / ε`
(`LGT.YangMills.exists_gates_le`).
-/

open ManyBody

noncomputable section

namespace LGT

namespace YangMills

/-- The radius of the light cone, `r + ⌈(128 χ T + log(1 + 72·4^r χ d 3^d T / ε)) / log 2⌉`. -/
def coneRadius (d r : ℕ) (χ T ε : ℝ) : ℕ :=
  r + ⌈(128 * χ * T + Real.log (1 + 72 * 4 ^ r * (χ * (d * 3 ^ d)) * T / ε)) / Real.log 2⌉₊

/-- The distance of the light cone from the boundary of the box, and the cutoff of the state:
`1 + ⌈(log(48 / ε) + d (2ℓ+1)^d) / log(1/ρ)⌉`, `ℓ` the radius of the light cone. -/
def boxMargin (d r : ℕ) (χ ρ T ε : ℝ) : ℕ :=
  1 + ⌈(Real.log (48 / ε) + d * (2 * coneRadius d r χ T ε + 1) ^ d) / Real.log (1 / ρ)⌉₊

/-- The box is `[-L, L]^d` with `L` the sum of the radius of the light cone and the margin. -/
def boxRadius (d r : ℕ) (χ ρ T ε : ℝ) : ℕ := coneRadius d r χ T ε + boxMargin d r χ ρ T ε

/-- The heights that the evolution adds, `⌈e² χ T + log(12 d (2L+1)^d / ε)⌉`. -/
def heightMargin (d r : ℕ) (χ ρ T ε : ℝ) : ℕ :=
  ⌈Real.exp 2 * (χ * T) + Real.log (12 * (d * (2 * boxRadius d r χ ρ T ε + 1) ^ d) / ε)⌉₊

/-- The largest height on the register: the cutoff `m` of the state, the heights `j` that `A†` adds,
and the margin of the evolution. -/
def registerCutoff (d r j : ℕ) (χ ρ T ε : ℝ) : ℕ :=
  boxMargin d r χ ρ T ε + j + heightMargin d r χ ρ T ε

/-- The bound `n = d (2L+1)^d` for the number of links of the box. -/
def linkBound (d r : ℕ) (χ ρ T ε : ℝ) : ℕ := d * (2 * boxRadius d r χ ρ T ε + 1) ^ d

/-- The number of steps of the product formula, `1 + ⌈T² (n (w M² + χ))² / ε⌉`, for an electric
energy of at most `w M²` of a link at the height `M`. -/
def trotterSteps (d r j : ℕ) (χ ρ w T ε : ℝ) : ℕ :=
  1 + ⌈T ^ 2 * (linkBound d r χ ρ T ε * (w * registerCutoff d r j χ ρ T ε ^ 2 + χ)) ^ 2 / ε⌉₊

variable {d r : ℕ} {χ ρ T ε : ℝ}

theorem le_coneRadius : r ≤ coneRadius d r χ T ε := Nat.le_add_right _ _

theorem one_le_boxMargin : 1 ≤ boxMargin d r χ ρ T ε := Nat.le_add_right _ _

/-- The sites outside the light cone. -/
theorem three_mul_tailError_le (hχ : 0 ≤ χ) (hε : 0 < ε) {t : ℝ} (ht : |t| ≤ T) :
    3 * tailError 2 4 χ (d * 3 ^ d) r (coneRadius d r χ T ε) t ≤ ε / 3 := by
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  set ℓ := coneRadius d r χ T ε with hℓ
  set P := 1 + 72 * 4 ^ r * (χ * (d * 3 ^ d)) * T / ε with hP
  have hP0 : 0 < P := by positivity
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : 128 * χ * T + Real.log P ≤ ℓ * Real.log 2 := by
    rw [← div_le_iff₀ hlog]
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast Nat.le_add_left _ r
  have h2 : (1 / 2 : ℝ) ^ ℓ ≤ Real.exp (-(128 * χ * T)) * P⁻¹ := by
    have hpow : ((1 : ℝ) / 2) ^ ℓ = Real.exp (-(ℓ * Real.log 2)) := by
      rw [one_div, inv_pow, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos]
    have e : P⁻¹ = Real.exp (-Real.log P) := by rw [Real.exp_neg, Real.exp_log hP0]
    rw [hpow, e, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  set A := 4 ^ r * 2 ^ 2 * (χ * (d * 3 ^ d)) with hA
  have hA0 : 0 ≤ A := by positivity
  rw [tailError]
  calc _ ≤ 3 * (2 * T * Real.exp (2 * (4 ^ 2 * (4 : ℕ) * χ) * T) *
        (A * (Real.exp (-(128 * χ * T)) * P⁻¹))) := by gcongr
    _ = 6 * T * A * P⁻¹ := by
        rw [show 2 * (4 ^ 2 * ((4 : ℕ) : ℝ) * χ) * T = 128 * χ * T by push_cast; ring,
          show 3 * (2 * T * Real.exp (128 * χ * T) * (A * (Real.exp (-(128 * χ * T)) * P⁻¹))) =
            Real.exp (128 * χ * T) * Real.exp (-(128 * χ * T)) * (6 * T * A * P⁻¹) by ring,
          ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ ε / 3 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hP0]
        have h3 : ε / 3 * P = ε / 3 + 6 * T * A := by rw [hP, hA]; field_simp; ring
        rw [h3]
        linarith

theorem sqrt_two_mul_exp_le : √2 * Real.exp (1 / 4) ≤ Real.exp 1 := by
  have h1 : √2 ≤ 3 / 4 + 1 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  calc _ ≤ Real.exp (3 / 4) * Real.exp (1 / 4) := by
        gcongr; exact h1.trans (Real.add_one_le_exp _)
    _ = _ := by rw [← Real.exp_add]; norm_num

/-- The state on the light cone. -/
theorem state_error_le (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε) :
    8 * (√2 * Real.exp (1 / 4)) ^ (d * (2 * coneRadius d r χ T ε + 1) ^ d) *
      (ρ ^ boxMargin d r χ ρ T ε + ρ ^ (boxMargin d r χ ρ T ε + 1)) ≤ ε / 3 := by
  set D := d * (2 * coneRadius d r χ T ε + 1) ^ d with hD
  set m := boxMargin d r χ ρ T ε with hm
  have hlog : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ0).2 hρ1)
  have h1 : Real.log (48 / ε) + D ≤ m * Real.log (1 / ρ) := by
    rw [← div_le_iff₀ hlog, hD, hm, boxMargin]
    push_cast
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_left zero_le_one)
  have h2 : ρ ^ m ≤ ε / 48 * Real.exp (-(D : ℝ)) := by
    have e : ρ ^ m = Real.exp (-(m * Real.log (1 / ρ))) := by
      rw [one_div, Real.log_inv, mul_neg, neg_neg, Real.exp_natCast_mul, Real.exp_log hρ0]
    have e2 : ε / 48 = Real.exp (-Real.log (48 / ε)) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [e, e2, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h3 : ρ ^ (m + 1) ≤ ρ ^ m := pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.le_succ m)
  have h4 : (√2 * Real.exp (1 / 4)) ^ D ≤ Real.exp D := by
    have := pow_le_pow_left₀ (by positivity) sqrt_two_mul_exp_le D
    rwa [← Real.exp_natCast_mul, mul_one] at this
  calc _ ≤ 8 * Real.exp D * (ε / 48 * Real.exp (-(D : ℝ)) + ε / 48 * Real.exp (-(D : ℝ))) := by
        gcongr
        exact h3.trans h2
    _ = Real.exp D * Real.exp (-(D : ℝ)) * (ε / 3) := by ring
    _ = ε / 3 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- The heights above the cutoff. -/
theorem two_mul_cutoffError_le (hd : 0 < d) (hχ : 0 ≤ χ) (hε : 0 < ε) (hε1 : ε ≤ 1) {n : ℕ}
    (hn : n ≤ d * (2 * boxRadius d r χ ρ T ε + 1) ^ d) {t : ℝ} (ht : |t| ≤ T) :
    2 * cutoffError n (χ * |t|) (heightMargin d r χ ρ T ε) ≤ ε / 3 := by
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  set B := d * (2 * boxRadius d r χ ρ T ε + 1) ^ d with hB
  have hB1 : (1 : ℝ) ≤ B := by
    exact_mod_cast Nat.succ_le_of_lt (by rw [hB]; positivity)
  have h1 : Real.exp 2 * (χ * T) + Real.log (12 * B / ε) ≤ heightMargin d r χ ρ T ε := by
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    rw [hB]
    push_cast
    rfl
  have h2 : 0 ≤ Real.log (12 * B / ε) :=
    Real.log_nonneg ((one_le_div hε).2 (by linarith))
  have h3 : 0 ≤ Real.exp 2 * (χ * T) := by positivity
  have h4 : Real.log (4 * n / (ε / 3)) ≤ heightMargin d r χ ρ T ε + 1 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, mul_zero, zero_div, Real.log_zero]
      positivity
    · have h5 : Real.log (4 * n / (ε / 3)) ≤ Real.log (12 * B / ε) := by
        refine Real.log_le_log (by positivity) ?_
        rw [show 4 * (n : ℝ) / (ε / 3) = 12 * n / ε by field_simp; ring]
        have : (n : ℝ) ≤ B := by exact_mod_cast hn
        gcongr
      linarith
  have h5 : Real.exp 2 * (χ * |t|) ≤ Real.exp 2 * (χ * T) := by gcongr
  have h6 := truncation_bound_le (y := χ * |t|) (by positivity) (by positivity : 0 < ε / 3) n
    (by linarith) h4
  rw [cutoffError]
  linarith

/-- **The error is at most `ε`** for all times up to `T`. -/
theorem sum_errors_le (hd : 0 < d) (hχ : 0 ≤ χ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1) {n : ℕ} (hn : n ≤ d * (2 * boxRadius d r χ ρ T ε + 1) ^ d) {t : ℝ}
    (ht : |t| ≤ T) :
    3 * tailError 2 4 χ (d * 3 ^ d) r (coneRadius d r χ T ε) t +
      2 * cutoffError n (χ * |t|) (heightMargin d r χ ρ T ε) +
      8 * (√2 * Real.exp (1 / 4)) ^ (d * (2 * coneRadius d r χ T ε + 1) ^ d) *
        (ρ ^ boxMargin d r χ ρ T ε + ρ ^ (boxMargin d r χ ρ T ε + 1)) ≤ ε := by
  have h1 := three_mul_tailError_le (d := d) (r := r) hχ hε ht
  have h2 := two_mul_cutoffError_le (r := r) (ρ := ρ) hd hχ hε hε1 hn ht
  have h3 := state_error_le (d := d) (r := r) (χ := χ) (T := T) hρ0 hρ1 hε
  linarith

/-! ### Polynomial bounds -/

/-- The light cone grows linearly. -/
theorem exists_coneRadius_le (d r : ℕ) (hχ : 0 ≤ χ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ T ε : ℝ, 0 ≤ T → 0 < ε →
    ε ≤ 1 → (coneRadius d r χ T ε : ℝ) ≤ K * (1 + T + Real.log (1 / ε)) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A := 72 * 4 ^ r * (χ * (d * 3 ^ d)) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨r + 1 + (128 * χ + A + 1) / Real.log 2, by positivity, fun T ε hT hε hε1 ↦ ?_⟩
  set Y := 1 + T + Real.log (1 / ε) with hY
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hY1 : 1 ≤ Y := by linarith
  have h1 : Real.log (1 + A * T / ε) ≤ (A + 1) * Y := by
    have h2 : 1 + A * T / ε ≤ (1 + A) * (1 + T) * (1 / ε) := by
      rw [mul_one_div, le_div_iff₀ hε, add_mul, div_mul_cancel₀ _ hε.ne']
      nlinarith
    have h3 : Real.log (1 + A) ≤ A := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + A); linarith
    have h4 : Real.log (1 + T) ≤ T := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + T); linarith
    have h5 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at h5
    nlinarith
  have h0 : 0 ≤ Real.log (1 + A * T / ε) := Real.log_nonneg (by
    have : 0 ≤ A * T / ε := by positivity
    linarith)
  have h2 : (128 * χ * T + Real.log (1 + A * T / ε)) / Real.log 2 ≤
      (128 * χ + A + 1) / Real.log 2 * Y := by
    rw [div_mul_eq_mul_div]
    gcongr
    have : 128 * χ * T ≤ 128 * χ * Y := by gcongr; linarith
    linarith
  have h3 := (Nat.ceil_lt_add_one (by positivity :
    0 ≤ (128 * χ * T + Real.log (1 + A * T / ε)) / Real.log 2)).le
  have h4 : (r : ℝ) + 1 ≤ (r + 1) * Y := le_mul_of_one_le_right (by positivity) hY1
  rw [coneRadius, ← hA]
  push_cast
  rw [add_mul]
  linarith

/-- **The numbers of the register are polynomial** in the time and in `log(1/ε)`: at fixed `χ`,
`ρ < 1`, `r` and `d ≥ 1`, the radius `L` of the box, the cutoff `m` of the state and the margin `m'`
of the heights are at most `K (1 + T + log(1/ε))^d`. -/
theorem exists_registerSize_le (hd : 0 < d) (r : ℕ) (hχ : 0 ≤ χ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T ε : ℝ, 0 ≤ T → 0 < ε → ε ≤ 1 →
      (boxRadius d r χ ρ T ε : ℝ) ≤ K * (1 + T + Real.log (1 / ε)) ^ d ∧
      (boxMargin d r χ ρ T ε : ℝ) ≤ K * (1 + T + Real.log (1 / ε)) ^ d ∧
      (heightMargin d r χ ρ T ε : ℝ) ≤ K * (1 + T + Real.log (1 / ε)) ^ d := by
  obtain ⟨K₁, hK₁, h1⟩ := exists_coneRadius_le d r hχ
  have hlog : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ0).2 hρ1)
  set K₂ := 2 + (48 + 1 + d * (2 * K₁ + 1) ^ d) / Real.log (1 / ρ) with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  set K₃ := 1 + (Real.exp 2 * χ + 12 + d + d * (2 * (K₁ + K₂)) + 1) with hK₃
  have hK₃0 : 0 ≤ K₃ := by positivity
  have key : ∀ T ε : ℝ, 0 ≤ T → 0 < ε → ε ≤ 1 →
      (boxMargin d r χ ρ T ε : ℝ) ≤ K₂ * (1 + T + Real.log (1 / ε)) ^ d ∧
      (boxRadius d r χ ρ T ε : ℝ) ≤ (K₁ + K₂) * (1 + T + Real.log (1 / ε)) ^ d ∧
      (heightMargin d r χ ρ T ε : ℝ) ≤ K₃ * (1 + T + Real.log (1 / ε)) ^ d := by
    intro T ε hT hε hε1
    have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
    have hc := h1 T ε hT hε hε1
    set Y := 1 + T + Real.log (1 / ε) with hY
    have hY1 : 1 ≤ Y := by linarith
    have hYd : Y ≤ Y ^ d := le_self_pow₀ hY1 hd.ne'
    have hYd1 : 1 ≤ Y ^ d := one_le_pow₀ hY1
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hle : ∀ {x : ℝ}, 0 < x → Real.log x ≤ x := fun hx ↦ by
      have := Real.log_le_sub_one_of_pos hx; linarith
    -- the margin of the box
    have hm : (boxMargin d r χ ρ T ε : ℝ) ≤ K₂ * Y ^ d := by
      have h2 : Real.log (48 / ε) ≤ 48 + Y := by
        rw [show 48 / ε = 48 * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
        have := hle (x := 48) (by norm_num)
        linarith
      have h2' : 0 ≤ Real.log (48 / ε) := Real.log_nonneg ((one_le_div hε).2 (by linarith))
      have h3 : (d : ℝ) * (2 * coneRadius d r χ T ε + 1) ^ d ≤ d * (2 * K₁ + 1) ^ d * Y ^ d := by
        rw [mul_assoc, ← mul_pow]
        gcongr
        linarith
      have h4 : (Real.log (48 / ε) + d * (2 * coneRadius d r χ T ε + 1) ^ d) / Real.log (1 / ρ) ≤
          (48 + 1 + d * (2 * K₁ + 1) ^ d) / Real.log (1 / ρ) * Y ^ d := by
        rw [div_mul_eq_mul_div]
        gcongr
        rw [add_mul, add_mul]
        linarith
      have h5 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (Real.log (48 / ε) +
        d * (2 * coneRadius d r χ T ε + 1) ^ d) / Real.log (1 / ρ))).le
      rw [boxMargin, hK₂, add_mul]
      push_cast
      linarith
    have hL : (boxRadius d r χ ρ T ε : ℝ) ≤ (K₁ + K₂) * Y ^ d := by
      rw [boxRadius, add_mul]
      push_cast
      have := mul_le_mul_of_nonneg_left hYd hK₁
      linarith
    refine ⟨hm, hL, ?_⟩
    set B : ℝ := 2 * boxRadius d r χ ρ T ε + 1 with hB
    have hB1 : 1 ≤ B := by rw [hB]; linarith [(boxRadius d r χ ρ T ε).cast_nonneg (α := ℝ)]
    have hBp : 1 ≤ B ^ d := one_le_pow₀ hB1
    have h2 : Real.log (12 * (d * B ^ d) / ε) ≤ 12 + d + d * (2 * ((K₁ + K₂) * Y ^ d)) + Y := by
      rw [show 12 * (d * B ^ d) / ε = 12 * (d * B ^ d) * (1 / ε) by ring,
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have e1 := hle (x := 12) (by norm_num)
      have e2 := hle (x := d) (by positivity)
      have e3 : Real.log B ≤ 2 * ((K₁ + K₂) * Y ^ d) := by
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < B)
        linarith
      have e4 := mul_le_mul_of_nonneg_left e3 d.cast_nonneg
      linarith
    have h2' : 0 ≤ Real.log (12 * (d * B ^ d) / ε) :=
      Real.log_nonneg ((one_le_div hε).2 (by nlinarith))
    have h5 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp 2 * (χ * T) +
      Real.log (12 * (d * B ^ d) / ε))).le
    have h6 : Real.exp 2 * (χ * T) ≤ Real.exp 2 * χ * Y ^ d := by
      rw [← mul_assoc]
      gcongr
      linarith
    have h7 : (12 + d : ℝ) ≤ (12 + d) * Y ^ d := le_mul_of_one_le_right (by positivity) hYd1
    rw [heightMargin, ← hB]
    refine h5.trans ?_
    calc _ ≤ Real.exp 2 * χ * Y ^ d + ((12 + d) * Y ^ d + d * (2 * ((K₁ + K₂) * Y ^ d)) + Y ^ d) +
          Y ^ d := by linarith
      _ = _ := by rw [hK₃]; ring
  refine ⟨K₁ + K₂ + K₃, by positivity, fun T ε hT hε hε1 ↦ ?_⟩
  obtain ⟨hm, hL, hh⟩ := key T ε hT hε hε1
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hY : 0 ≤ (1 + T + Real.log (1 / ε)) ^ d := by positivity
  exact ⟨hL.trans (mul_le_mul_of_nonneg_right (by linarith) hY),
    hm.trans (mul_le_mul_of_nonneg_right (by linarith) hY),
    hh.trans (mul_le_mul_of_nonneg_right (by linarith) hY)⟩

/-- **The number of gates is polynomial** in the time and in `1/ε`: with at most `(2d-1) n` gates
in every step it is at most `K (1 + T + log(1/ε))^{3d² + 4d + 2} / ε`. The exponent is not
optimal. -/
theorem exists_gates_le (hd : 0 < d) (r j : ℕ) (hχ : 0 ≤ χ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {w : ℝ}
    (hw : 0 ≤ w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T ε : ℝ, 0 ≤ T → 0 < ε → ε ≤ 1 →
      (boxRadius d r χ ρ T ε : ℝ) ≤ K * (1 + T + Real.log (1 / ε)) ^ d ∧
      (registerCutoff d r j χ ρ T ε : ℝ) ≤ K * (1 + T + Real.log (1 / ε)) ^ d ∧
      (trotterSteps d r j χ ρ w T ε * ((2 * d - 1 : ℕ) * linkBound d r χ ρ T ε) : ℝ) ≤
        K * (1 + T + Real.log (1 / ε)) ^ (3 * d ^ 2 + 4 * d + 2) / ε := by
  obtain ⟨K, hK, h1⟩ := exists_registerSize_le hd r hχ hρ0 hρ1
  set K₁ : ℝ := 2 * K + j with hK₁
  set K₂ : ℝ := d * (2 * K + 1) ^ d with hK₂
  set K₃ : ℝ := 2 + (K₂ * (w * K₁ ^ 2 + χ)) ^ 2 with hK₃
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  have hK₃0 : 0 ≤ K₃ := by positivity
  set K₄ : ℝ := K₃ * ((2 * d - 1 : ℕ) * K₂) with hK₄
  have hK₄0 : 0 ≤ K₄ := by positivity
  refine ⟨K + K₁ + K₄, by positivity, fun T ε hT hε hε1 ↦ ?_⟩
  obtain ⟨hL, hm, hh⟩ := h1 T ε hT hε hε1
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  set Y := 1 + T + Real.log (1 / ε) with hY
  have hY1 : 1 ≤ Y := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have hp : ∀ k : ℕ, 1 ≤ Y ^ k := fun k ↦ one_le_pow₀ hY1
  have hM : (registerCutoff d r j χ ρ T ε : ℝ) ≤ K₁ * Y ^ d := by
    have := mul_le_mul_of_nonneg_left (hp d) j.cast_nonneg
    rw [registerCutoff, hK₁, add_mul]
    push_cast
    linarith
  have hn : (linkBound d r χ ρ T ε : ℝ) ≤ K₂ * Y ^ d ^ 2 := by
    rw [linkBound, hK₂, sq, pow_mul, mul_assoc, ← mul_pow]
    push_cast
    gcongr
    have := hp d
    linarith
  have hS : (trotterSteps d r j χ ρ w T ε : ℝ) ≤ K₃ * Y ^ (2 * d ^ 2 + 4 * d + 2) / ε := by
    have h2 : w * (registerCutoff d r j χ ρ T ε : ℝ) ^ 2 + χ ≤ (w * K₁ ^ 2 + χ) * Y ^ (2 * d) := by
      have h3 : (registerCutoff d r j χ ρ T ε : ℝ) ^ 2 ≤ K₁ ^ 2 * Y ^ (2 * d) := by
        rw [mul_comm 2 d, pow_mul, ← mul_pow]
        gcongr
      have h4 := mul_le_mul_of_nonneg_left h3 hw
      have h5 := mul_le_mul_of_nonneg_left (hp (2 * d)) hχ
      rw [add_mul]
      linarith
    have h3 : T ^ 2 * (linkBound d r χ ρ T ε *
        (w * (registerCutoff d r j χ ρ T ε : ℝ) ^ 2 + χ)) ^ 2 ≤
          (K₂ * (w * K₁ ^ 2 + χ)) ^ 2 * Y ^ (2 * d ^ 2 + 4 * d + 2) := by
      have hTY : T ≤ Y := by linarith
      calc _ ≤ Y ^ 2 * (K₂ * Y ^ d ^ 2 * ((w * K₁ ^ 2 + χ) * Y ^ (2 * d))) ^ 2 := by gcongr
        _ = _ := by ring
    have h4 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ T ^ 2 * (linkBound d r χ ρ T ε *
        (w * (registerCutoff d r j χ ρ T ε : ℝ) ^ 2 + χ)) ^ 2 / ε)).le
    have h5 : 2 ≤ 2 * Y ^ (2 * d ^ 2 + 4 * d + 2) / ε := by
      rw [le_div_iff₀ hε]
      have := hp (2 * d ^ 2 + 4 * d + 2)
      nlinarith
    have h6 := div_le_div_of_nonneg_right h3 hε.le
    rw [trotterSteps, hK₃, add_mul, add_div]
    push_cast
    linarith
  have hYd : 0 ≤ Y ^ d := by positivity
  refine ⟨hL.trans (mul_le_mul_of_nonneg_right (by linarith) hYd),
    hM.trans (mul_le_mul_of_nonneg_right (by linarith) hYd), ?_⟩
  calc _ ≤ K₃ * Y ^ (2 * d ^ 2 + 4 * d + 2) / ε * ((2 * d - 1 : ℕ) * (K₂ * Y ^ d ^ 2)) := by gcongr
    _ = K₄ * Y ^ (3 * d ^ 2 + 4 * d + 2) / ε := by rw [hK₄]; ring
    _ ≤ _ := by gcongr; linarith

end YangMills

end LGT

end
