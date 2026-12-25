/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.CollarScales

/-!
# The scales of the scan for a radius that grows with a power of the logarithm

In the scan of a collar at the scale `n` the terms have a radius `r₀`, at most `μ₀` anchors at a
site and act on sites with at most `q₀` states. `LGT.AreaLawInterface.ScanStatement` allows
`r₀, μ₀, log q₀ ≤ B (log n)^b` for any `B` and `b`. TNLean fixes the form `r₀ = ⌈C_r (log n)²⌉` with
a constant `C_r`, and its thresholds and coefficients depend on `C_r`. They are used here with
`C_r = r₀ / (log n)²` (`LGT.AreaLawInterface.radiusConstant`), which depends on `n` and is itself
bounded by a power of `log n`.

## Main definitions

* `LGT.AreaLawInterface.ScanThresholds` — the inequalities between the scales `m = ⌊n^μ⌋`,
  `D = ⌈n^κ⌉`, `L = ⌊n^(1-ℓ)⌋`, `K = L / (8 m)` and `r₀`, and the threshold for the energy of a
  charge.

## Main results

* `LGT.AreaLawInterface.exists_scanThresholds` — **these inequalities hold for all large
  `n`**, uniformly in `r₀`, `μ₀` and `q₀`, and the two coefficients in the bounds of the scan are
  at most `C (log n)^k`.

These are statements about numbers. The scales are those of OpenAI, *A two-dimensional area law
from a global spectral gap*, September 24, 2026, Section 9, as formalized in TNLean. The manuscript
was not consulted for this file; the number is that recorded in TNLean.
-/

open Filter TNLean.PEPS.AreaLaw TNLean.PEPS.AreaLaw.Scan TNLean.PEPS.AreaLaw.Scan.CollarScan
open TensorPower.ReplicaTransport
open LGT.BootstrapScales
open scoped Topology

noncomputable section

namespace LGT

namespace AreaLawInterface

/-- The number `C_r` with `r₀ = ⌈C_r (log n)²⌉`. -/
def radiusConstant (r₀ n : ℕ) : ℝ := r₀ / Real.log n ^ 2

theorem roundedLogRadius_radiusConstant (r₀ : ℕ) {n : ℕ} (hn : 1 ≤ Real.log n) :
    roundedLogRadius (radiusConstant r₀ n) n = r₀ := by
  rw [roundedLogRadius, radiusConstant, div_mul_cancel₀ _ (by positivity), Nat.ceil_natCast]

theorem radiusConstant_pos {r₀ n : ℕ} (hr : 1 ≤ r₀) (hn : 1 ≤ Real.log n) :
    0 < radiusConstant r₀ n := by
  have : (0 : ℝ) < r₀ := by exact_mod_cast hr
  unfold radiusConstant
  positivity

/-- **The scales of the scan** at `n`, for terms of radius `r₀` with at most `μ₀` anchors at a
site. -/
structure ScanThresholds (F : ScannerExponents) (C_T P : ℝ) (n r₀ μ₀ : ℕ) : Prop where
  two_le : 2 ≤ n
  one_le_log : 1 ≤ Real.log n
  eight_le_K : 8 ≤ F.K n
  one_le_D : 1 ≤ F.D n
  two_mul_radius_le : 2 * r₀ ≤ F.D n
  four_mul_le : 4 * (F.D n + 2 * r₀) ≤ F.m n
  eight_mul_le : 8 * F.K n * F.m n ≤ F.L n
  /-- The threshold for the bound of the energy of a charge. -/
  energy_le : F.actualChargeEnergyThreshold (radiusConstant r₀ n) (3 * μ₀) C_T μ₀ P ≤ n

section PolyLog

variable {σ : Type*} {l : Filter σ} {N : σ → ℕ} (hN : Tendsto N l atTop)
include hN

private theorem polyLog_log : PolyLog l N fun x ↦ Real.log (N x) :=
  ⟨1, 1, zero_le_one, by
    filter_upwards [eventually_one_le_log hN] with x hx
    rw [one_mul, pow_one, abs_of_nonneg (by linarith)]⟩

private theorem polyLog_radiusConstant {r : σ → ℕ} (hr : PolyLog l N fun x ↦ (r x : ℝ)) :
    PolyLog l N fun x ↦ radiusConstant (r x) (N x) :=
  hr.mono (by
    filter_upwards [eventually_one_le_log hN] with x hx
    rw [radiusConstant, abs_div, abs_of_nonneg (sq_nonneg (Real.log (N x)))]
    exact div_le_self (abs_nonneg _) (one_le_pow₀ hx))

private theorem radiusThreshold_le {C A : σ → ℝ} (hC : PolyLog l N C) (hA : PolyLog l N A) {ε : ℝ}
    (hε : 0 < ε) (j : ℕ) : ∀ᶠ x in l, roundedLogRadiusThreshold (C x) ε (A x) j ≤ N x := by
  filter_upwards [logPowThreshold_le hN ((hA.max hN (.const hN 0)).mul
    ((hC.add hN (.const hN 1)).pow hN j)) 1 hε (2 * j), hN.eventually_ge_atTop 3] with x h1 h2
  exact max_le h2 (Nat.ceil_le.2 h1)

private theorem polyLog_transportLogCoefficient' {q : σ → ℕ} {C A B : σ → ℝ}
    (hq : PolyLog l N fun x ↦ Real.log (q x)) (hC : PolyLog l N C) (hA : PolyLog l N A)
    (hB : PolyLog l N B) (e e' : ℝ) :
    PolyLog l N fun x ↦ transportLogCoefficient (q x) (C x) (A x) e (B x) e' := by
  unfold transportLogCoefficient
  exact (PolyLog.const hN 1).add hN ((hA.abs.add hN hB.abs).mul
    (((PolyLog.const hN 1).add hN (((((PolyLog.const hN 2).mul hC).add hN (.const hN 3)).pow hN
      2).mul hq)).rpow hN (le_max_left _ _)))

private theorem polyLog_energyCoefficient {q m : σ → ℕ} {C : σ → ℝ}
    (hq : PolyLog l N fun x ↦ Real.log (q x)) (hm : PolyLog l N fun x ↦ (m x : ℝ))
    (hC : PolyLog l N C) (Cen een : ℝ) :
    PolyLog l N fun x ↦ actualChargeEnergyCoefficient (q x) (C x) (m x) Cen een := by
  unfold actualChargeEnergyCoefficient
  exact (PolyLog.const hN 32).mul (polyLog_transportLogCoefficient' hN hq hC
    (((PolyLog.const hN 10).mul (((PolyLog.const hN 10).mul hm).rpow hN (by norm_num))).mul
      (.const hN _))
    ((((PolyLog.const hN 50).mul hm).mul (.const hN _)).mul (.const hN _)) _ _)

private theorem polyLog_transportLogDimBound {q r : σ → ℕ}
    (hq : PolyLog l N fun x ↦ Real.log (q x)) (hr : PolyLog l N fun x ↦ (r x : ℝ)) :
    PolyLog l N fun x ↦ transportLogDimBound (q x) (r x) := by
  unfold transportLogDimBound
  refine (PolyLog.const hN 1).add hN (PolyLog.mul ?_ hq)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    ((((PolyLog.const hN 2).mul hr).add hN (.const hN 1)).pow hN 2)

private theorem eventually_scanThresholds (F : ScannerExponents) (C_T P : ℝ) {r m : σ → ℕ}
    (hr : PolyLog l N fun x ↦ (r x : ℝ)) (hr1 : ∀ᶠ x in l, 1 ≤ r x) (hm1 : ∀ᶠ x in l, 1 ≤ m x) :
    ∀ᶠ x in l, ScanThresholds F C_T P (N x) (r x) (m x) := by
  have hC := polyLog_radiusConstant hN hr
  have hA : PolyLog l N fun x ↦ 117 * Real.exp 1 * (m x : ℝ) / (2 * (3 * m x)) := by
    refine (PolyLog.const hN (117 * Real.exp 1 / 6)).mono ?_
    filter_upwards [hm1] with x hx
    have : (m x : ℝ) ≠ 0 := by exact_mod_cast (by omega : m x ≠ 0)
    exact le_of_eq (congrArg _ (by field_simp; ring))
  filter_upwards [eventually_one_le_log hN, hr1,
    radiusThreshold_le hN hC hA (half_pos F.kappa_pos) 3,
    radiusThreshold_le hN hC (.const hN (4 * badHistoryTailCount F.kappa P)) F.kappa_pos 1,
    radiusThreshold_le hN hC (.const hN 1) F.kappa_pos 1,
    radiusThreshold_le hN hC (.const hN 2) F.kappa_pos 1,
    hN.eventually_ge_atTop ⌈8 * (C_T + 1)⌉₊,
    hN.eventually_ge_atTop (Real.natRpowThreshold (F.mu - F.kappa) 8),
    hN.eventually_ge_atTop (Real.natRpowThreshold (F.mu - F.kappa) 24),
    hN.eventually_ge_atTop (max F.scaleFactsThreshold 3),
    hN.eventually_ge_atTop (F.bandCountThreshold 8)]
    with x hlog hr1 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hsplit : splitCountingThreshold (radiusConstant (r x) (N x)) F.kappa F.mu ≤ N x :=
    max_le (max_le h3 h6) h7
  have hCr := radiusConstant_pos hr1 hlog
  obtain ⟨k1, k2, k3, k4, k5⟩ :=
    split_counting_scale_separation_of_threshold_le (ell := F.ell) hCr.le F.kappa_pos
      F.kappa_lt_mu hsplit
  have hrad := const_mul_roundedLogRadius_pow_le_rpow_of_threshold_le hCr.le F.kappa_pos 2 1 h4
  rw [roundedLogRadius_radiusConstant _ hlog] at hrad k4
  refine ⟨k1, hlog, F.le_K_of_bandCountThreshold_le 8 h9, k3, ?_, k4, k5,
    max_le (max_le (max_le h1 (max_le h2 h5)) hsplit) h8⟩
  rw [pow_one] at hrad
  exact_mod_cast hrad.trans (Nat.le_ceil _)

end PolyLog

/-- **The scales of the scan for all large `n`.** For all bounds `B (log n)^b` there are `C ≥ 0`,
`k` and `N` such that at every `n ≥ N`, for all `r₀, μ₀, q₀ ≥ 1` with
`r₀, μ₀, log q₀ ≤ B (log n)^b`, the inequalities `ScanThresholds` hold, the coefficient of the
energy of a charge is at most `C (log n)^k`, and so is the coefficient `|C_ent| ℓ^{e_ent}` of the
entropy, where `ℓ = 1 + (2 r₀ + 1)² log q₀`. -/
theorem exists_scanThresholds (F : ScannerExponents) (C_T P Cent eent Cen een B : ℝ) (b : ℕ) :
    ∃ (C : ℝ) (k N : ℕ), 0 ≤ C ∧ ∀ n : ℕ, N ≤ n → ∀ r₀ μ₀ q₀ : ℕ, 1 ≤ r₀ → 1 ≤ μ₀ → 1 ≤ q₀ →
      (r₀ : ℝ) ≤ B * Real.log n ^ b → (μ₀ : ℝ) ≤ B * Real.log n ^ b →
      Real.log q₀ ≤ B * Real.log n ^ b →
      ScanThresholds F C_T P n r₀ μ₀ ∧
        actualChargeEnergyCoefficient q₀ (radiusConstant r₀ n) μ₀ Cen een *
          Real.log n ^ transportLogExponent een (een + 1 / 8) ≤ C * Real.log n ^ k ∧
        |Cent| * transportLogDimBound q₀ r₀ ^ eent ≤ C * Real.log n ^ k := by
  set l : Filter (ℕ × ℕ × ℕ × ℕ) := comap Prod.fst atTop ⊓
    𝓟 {x | (1 ≤ x.2.1 ∧ 1 ≤ x.2.2.1 ∧ 1 ≤ x.2.2.2) ∧ (x.2.1 : ℝ) ≤ B * Real.log x.1 ^ b ∧
      (x.2.2.1 : ℝ) ≤ B * Real.log x.1 ^ b ∧ Real.log x.2.2.2 ≤ B * Real.log x.1 ^ b}
  have hN : Tendsto Prod.fst l atTop := tendsto_comap.mono_left inf_le_left
  have hS : ∀ᶠ x in l, (1 ≤ x.2.1 ∧ 1 ≤ x.2.2.1 ∧ 1 ≤ x.2.2.2) ∧
      (x.2.1 : ℝ) ≤ B * Real.log x.1 ^ b ∧ (x.2.2.1 : ℝ) ≤ B * Real.log x.1 ^ b ∧
        Real.log x.2.2.2 ≤ B * Real.log x.1 ^ b :=
    mem_inf_of_right (mem_principal_self _)
  have hpoly (f : ℕ × ℕ × ℕ × ℕ → ℝ) (h0 : ∀ x, 0 ≤ f x)
      (h : ∀ᶠ x in l, f x ≤ B * Real.log x.1 ^ b) : PolyLog l Prod.fst f :=
    ⟨|B|, b, abs_nonneg B, by
      filter_upwards [h, eventually_one_le_log hN] with x hx h2
      rw [abs_of_nonneg (h0 x)]
      exact hx.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (pow_nonneg (by linarith) b))⟩
  have hr := hpoly (fun x ↦ (x.2.1 : ℝ)) (fun _ ↦ Nat.cast_nonneg _) (hS.mono fun x hx ↦ hx.2.1)
  have hm := hpoly (fun x ↦ (x.2.2.1 : ℝ)) (fun _ ↦ Nat.cast_nonneg _)
    (hS.mono fun x hx ↦ hx.2.2.1)
  have hq := hpoly (fun x ↦ Real.log x.2.2.2) (fun _ ↦ Real.log_natCast_nonneg _)
    (hS.mono fun x hx ↦ hx.2.2.2)
  have hexp : 0 ≤ transportLogExponent een (een + 1 / 8) :=
    mul_nonneg (by norm_num) (le_max_left _ _)
  obtain ⟨C₁, k₁, hC₁, h1⟩ := (polyLog_energyCoefficient hN hq hm (polyLog_radiusConstant hN hr)
    Cen een).mul ((polyLog_log hN).rpow hN hexp)
  obtain ⟨C₂, k₂, hC₂, h2⟩ := (PolyLog.const hN |Cent|).mul
    ((polyLog_transportLogDimBound hN hq hr).rpow hN (le_max_right eent 0))
  have h3 := eventually_scanThresholds hN F C_T P hr (hS.mono fun x hx ↦ hx.1.1)
    (hS.mono fun x hx ↦ hx.1.2.1)
  have h4 : ∀ᶠ x in l, ScanThresholds F C_T P x.1 x.2.1 x.2.2.1 ∧
      actualChargeEnergyCoefficient x.2.2.2 (radiusConstant x.2.1 x.1) x.2.2.1 Cen een *
        Real.log x.1 ^ transportLogExponent een (een + 1 / 8) ≤
          (C₁ + C₂) * Real.log x.1 ^ max k₁ k₂ ∧
      |Cent| * transportLogDimBound x.2.2.2 x.2.1 ^ eent ≤
        (C₁ + C₂) * Real.log x.1 ^ max k₁ k₂ := by
    filter_upwards [h1, h2, h3, hS, eventually_one_le_log hN] with x h1 h2 h3 h4 h5
    have h6 := pow_le_pow_right₀ h5 (le_max_left k₁ k₂)
    have h7 := pow_le_pow_right₀ h5 (le_max_right k₁ k₂)
    have h8 : (0 : ℝ) ≤ Real.log x.1 ^ max k₁ k₂ := pow_nonneg (by linarith) _
    refine ⟨h3, ?_, ?_⟩
    · refine (le_abs_self _).trans (h1.trans ((mul_le_mul_of_nonneg_left h6 hC₁).trans ?_))
      exact mul_le_mul_of_nonneg_right (by linarith) h8
    · refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (one_le_transportLogDimBound h4.1.2.2 x.2.1) (le_max_left eent 0)) (abs_nonneg _)).trans ?_
      refine (le_abs_self _).trans (h2.trans ((mul_le_mul_of_nonneg_left h7 hC₂).trans ?_))
      exact mul_le_mul_of_nonneg_right (by linarith) h8
  rw [eventually_inf_principal, eventually_comap] at h4
  obtain ⟨N, h4⟩ := eventually_atTop.1 h4
  exact ⟨C₁ + C₂, max k₁ k₂, N, by positivity, fun n hn r₀ μ₀ q₀ hr hm hq h1 h2 h3 ↦
    h4 n hn (n, r₀, μ₀, q₀) rfl ⟨⟨hr, hm, hq⟩, h1, h2, h3⟩⟩

end AreaLawInterface

end LGT

end
