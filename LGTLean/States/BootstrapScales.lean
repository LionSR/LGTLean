/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import TNLean.PEPS.AreaLaw.CollarEntropy.BoxExponent.SourceBootstrapEntropy

/-!
# The scales of the entropy bootstrap for dimensions that grow with the scale

One round of the bootstrap in the proof of the area law for spins improves a bound `C n^(1 + η)` of
the entropy of squares of side `n` to `C' n^(1 + (1 - ℓ) η)`, for `n` above a threshold that depends
on the number `q` of states of a site and on the number `m` of constraints at a site
(`TNLean.PEPS.AreaLaw.Scan.CollarScan.sourceBootstrap_entropy_improvement_explicit`). For a system
with infinitely many states at a site, cut off at a height of order `log n` near a square of side
`n`, both grow with `n`: `log q ≤ B (log n)^k` and `m ≤ B (log n)^k`. The question is whether the
round can still be used at the scale `n`, that is, whether the threshold at `q = q_n`, `m = m_n` is
at most `n`.

It is, for every `n ≥ n₀`, with `n₀` a function of `B`, `k` and the other constants
(`LGT.BootstrapScales.exists_bootstrapThreshold_le`). The reason is that the threshold is a maximum
of powers with fixed exponents of the numbers `log q`, `m` and constants. The number `log q` in the
new constant `C'` is absorbed by a smaller improvement, `ℓ/2` in place of `ℓ`
(`LGT.BootstrapScales.exists_restoredBudget_le`).

**What this does not say.** The theorem of TNLean is for sites of equal dimension and one term for
each support. The statements here are about its thresholds, numbers only. They show that the
recursion closes once the theorem is known for sites of different dimensions and with several terms
at a site. For planar Hamiltonians that is `LGT.LocalCutoff.exists_roughScanBound`. In the cut
budget TNLean uses a number of terms at a site that depends on the range only; the corresponding
threshold with the number `m` is the second statement of `exists_bootstrapThreshold_le`.

## Main definitions

* `LGT.BootstrapScales.PolyLog` — functions bounded by a power of the logarithm of the scale.

## Main results

* `LGT.BootstrapScales.exists_bootstrapThreshold_le` — **the threshold of a round at the scale
  `n`**.
* `LGT.BootstrapScales.exists_restoredBudget_le` — the constant of a round without `log q`.
* `LGT.BootstrapScales.exists_le_rpow_of_round` — **the recursion closes**, with the round as a
  hypothesis.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  Proposition 9.5, as formalized in TNLean. The manuscript was not consulted for this file; the
  number is that recorded in TNLean.
-/

open Filter TNLean.PEPS.AreaLaw TNLean.PEPS.AreaLaw.Scan TNLean.PEPS.AreaLaw.Scan.CollarScan
open scoped Topology

noncomputable section

namespace LGT

namespace BootstrapScales

variable {σ : Type*} {l : Filter σ} {N : σ → ℕ}

/-! ### Functions bounded by a power of the logarithm -/

/-- `f` is bounded by a power of the logarithm of the scale `N`, eventually along `l`. -/
def PolyLog (l : Filter σ) (N : σ → ℕ) (f : σ → ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ᶠ x in l, |f x| ≤ C * Real.log (N x) ^ k

theorem eventually_one_le_log (hN : Tendsto N l atTop) : ∀ᶠ x in l, 1 ≤ Real.log (N x) := by
  filter_upwards [hN.eventually_ge_atTop 3] with x hx
  exact Real.one_le_log_natCast_of_three_le hx

namespace PolyLog

variable {f f' : σ → ℝ}

theorem const (_hN : Tendsto N l atTop) (c : ℝ) : PolyLog l N fun _ ↦ c :=
  ⟨|c|, 0, abs_nonneg c, by simp⟩

theorem mono (hf : PolyLog l N f) (h : ∀ᶠ x in l, |f' x| ≤ |f x|) : PolyLog l N f' := by
  obtain ⟨C, k, hC, hf⟩ := hf
  exact ⟨C, k, hC, by filter_upwards [hf, h] with x h1 h2 using h2.trans h1⟩

theorem add (hN : Tendsto N l atTop) (hf : PolyLog l N f) (hf' : PolyLog l N f') :
    PolyLog l N fun x ↦ f x + f' x := by
  obtain ⟨C, k, hC, hf⟩ := hf
  obtain ⟨C', k', hC', hf'⟩ := hf'
  refine ⟨C + C', max k k', by positivity, ?_⟩
  filter_upwards [hf, hf', eventually_one_le_log hN] with x h1 h2 h3
  have h4 := pow_le_pow_right₀ h3 (le_max_left k k')
  have h5 := pow_le_pow_right₀ h3 (le_max_right k k')
  calc _ ≤ |f x| + |f' x| := abs_add_le _ _
    _ ≤ C * Real.log (N x) ^ max k k' + C' * Real.log (N x) ^ max k k' :=
        add_le_add (h1.trans (by gcongr)) (h2.trans (by gcongr))
    _ = _ := by ring

theorem mul (hf : PolyLog l N f) (hf' : PolyLog l N f') : PolyLog l N fun x ↦ f x * f' x := by
  obtain ⟨C, k, hC, hf⟩ := hf
  obtain ⟨C', k', hC', hf'⟩ := hf'
  refine ⟨C * C', k + k', by positivity, ?_⟩
  filter_upwards [hf, hf'] with x h1 h2
  rw [abs_mul, pow_add]
  calc _ ≤ C * Real.log (N x) ^ k * (C' * Real.log (N x) ^ k') :=
        mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    _ = _ := by ring

theorem abs (hf : PolyLog l N f) : PolyLog l N fun x ↦ |f x| :=
  hf.mono (by simp)

theorem max (hN : Tendsto N l atTop) (hf : PolyLog l N f) (hf' : PolyLog l N f') :
    PolyLog l N fun x ↦ max (f x) (f' x) :=
  (hf.abs.add hN hf'.abs).mono (Eventually.of_forall fun x ↦ by
    rw [abs_of_nonneg (add_nonneg (abs_nonneg (f x)) (abs_nonneg (f' x)))]
    exact (abs_max_le_max_abs_abs).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)))

theorem rpow (hN : Tendsto N l atTop) (hf : PolyLog l N f) {r : ℝ} (hr : 0 ≤ r) :
    PolyLog l N fun x ↦ f x ^ r := by
  obtain ⟨C, k, hC, hf⟩ := hf
  refine ⟨C ^ r, ⌈k * r⌉₊, by positivity, ?_⟩
  filter_upwards [hf, eventually_one_le_log hN] with x h1 h3
  have h0 : 0 ≤ Real.log (N x) := by linarith
  calc _ ≤ |f x| ^ r := Real.abs_rpow_le_abs_rpow _ _
    _ ≤ (C * Real.log (N x) ^ k) ^ r := Real.rpow_le_rpow (abs_nonneg _) h1 hr
    _ = C ^ r * Real.log (N x) ^ (k * r) := by
        rw [Real.mul_rpow hC (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h0]
    _ ≤ C ^ r * Real.log (N x) ^ ((⌈k * r⌉₊ : ℕ) : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h3 (Nat.le_ceil _)) ?_
        positivity
    _ = _ := by rw [Real.rpow_natCast]

theorem sqrt (hN : Tendsto N l atTop) (hf : PolyLog l N f) : PolyLog l N fun x ↦ √(f x) := by
  simpa only [Real.sqrt_eq_rpow] using hf.rpow hN (by norm_num : (0 : ℝ) ≤ 1 / 2)

theorem pow (hN : Tendsto N l atTop) (hf : PolyLog l N f) (j : ℕ) :
    PolyLog l N fun x ↦ f x ^ j := by
  simpa only [Real.rpow_natCast] using hf.rpow hN (Nat.cast_nonneg j)

/-- A power of the logarithm is smaller than every power of the scale. -/
theorem eventually_le_rpow (hN : Tendsto N l atTop) (hf : PolyLog l N f) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ x in l, |f x| ≤ (N x : ℝ) ^ d := by
  obtain ⟨C, k, hC, hf⟩ := hf
  have hNr : Tendsto (fun x ↦ (N x : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have h1 := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hd).comp_tendsto hNr
  have h2 := h1.def (inv_pos.2 (by linarith : (0 : ℝ) < C + 1))
  filter_upwards [hf, h2, eventually_one_le_log hN] with x h3 h4 h5
  have h6 : 0 ≤ Real.log (N x) := by linarith
  simp only [Function.comp_apply, Real.rpow_natCast] at h4
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    le_inv_mul_iff₀ (by linarith)] at h4
  have h7 : 0 ≤ Real.log (N x) ^ k := by positivity
  refine h3.trans (le_trans ?_ h4)
  nlinarith

end PolyLog

/-! ### The thresholds -/

section Thresholds

variable (hN : Tendsto N l atTop)
include hN

theorem powerRatioThreshold_le {C η : σ → ℝ} (h : PolyLog l N fun x ↦ C x / η x) {d : ℝ}
    (hd : 0 < d) : ∀ᶠ x in l, Real.powerRatioThreshold (C x) (η x) d ≤ N x := by
  filter_upwards [h.eventually_le_rpow hN hd, hN.eventually_ge_atTop 1] with x h1 h2
  have h3 : (1 : ℝ) ≤ N x := by exact_mod_cast h2
  refine max_le h3 ?_
  calc _ ≤ |C x / η x| ^ (1 / d) := (le_abs_self _).trans (Real.abs_rpow_le_abs_rpow _ _)
    _ ≤ ((N x : ℝ) ^ d) ^ (1 / d) := by gcongr
    _ = N x := by rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hd.ne', Real.rpow_one]

theorem natRpowThreshold_le {b : σ → ℝ} (h : PolyLog l N b) {y : ℝ} (hy : 0 < y) :
    ∀ᶠ x in l, Real.natRpowThreshold y (b x) ≤ N x := by
  have h1 := powerRatioThreshold_le hN (C := fun x ↦ max (b x) 0) (η := fun _ ↦ 1)
    (by simpa only [div_one] using h.max hN (.const hN 0)) hy
  filter_upwards [h1] with x hx using Nat.ceil_le.2 hx

theorem logPowThreshold_le {C : σ → ℝ} (h : PolyLog l N C) (η : ℝ) {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∀ᶠ x in l, Real.logPowThreshold (C x) η a k ≤ N x := by
  refine powerRatioThreshold_le hN (C := fun x ↦ C x / Real.logPowRate a k ^ k) (η := fun _ ↦ η)
    ?_ (by linarith : 0 < a - a / 2)
  simpa only [div_eq_mul_inv] using (h.mul (.const hN _)).mul (.const hN _)

theorem logRpowThreshold_le {C : σ → ℝ} (h : PolyLog l N C) (η : ℝ) {u v : ℝ} (huv : u < v)
    (L : ℝ) : ∀ᶠ x in l, Real.logRpowThreshold (C x) η u v L ≤ N x := by
  filter_upwards [logPowThreshold_le hN h η (sub_pos.2 huv) ⌈L⌉₊,
    (tendsto_natCast_atTop_atTop.comp hN).eventually_ge_atTop (Real.exp 1)] with x h1 h2
  exact max_le h2 h1

theorem stretchedExpThreshold_le (C : ℝ) {c : σ → ℝ} (h : PolyLog l N fun x ↦ (c x)⁻¹) {θ : ℝ}
    (hθ : 0 < θ) (s : ℝ) : ∀ᶠ x in l, Real.stretchedExpThreshold C (c x) θ s ≤ N x := by
  refine powerRatioThreshold_le hN (C := fun _ ↦ C) ?_
    (sub_pos.2 (Real.lt_mul_stretchedExpOrder hθ s))
  refine (((h.pow hN (Real.stretchedExpOrder θ s)).mul
    (.const hN (C * (Real.stretchedExpOrder θ s).factorial)))).mono
      (Eventually.of_forall fun x ↦ le_of_eq ?_)
  congr 1
  rw [inv_pow, div_div_eq_mul_div, div_eq_mul_inv]
  ring

/-- The threshold of the typical tail, for a budget coefficient bounded by a power of the
logarithm. -/
theorem typicalTailThreshold_le (θ : ℝ) {C : σ → ℝ} (h : PolyLog l N C) :
    ∀ᶠ x in l, typicalTailThreshold θ (C x) ≤ N x := by
  have h1 := stretchedExpThreshold_le hN (2 * Real.exp (Real.exp 1 / 2))
    (c := fun x ↦ (32 * √((1 + θ) * C x))⁻¹) (by
      simpa only [inv_inv] using (PolyLog.const hN 32).mul (((PolyLog.const hN (1 + θ)).mul h).sqrt
        hN)) (by norm_num : (0 : ℝ) < 1 / 20) 100
  filter_upwards [h1, logPowThreshold_le hN (.const hN 1) 1 (by norm_num : (0 : ℝ) < 1 / 20) 6,
    hN.eventually_ge_atTop 2] with x h2 h3 h4
  exact max_le h4 (max_le (Nat.ceil_le.2 h2) (Nat.ceil_le.2 h3))

theorem roundedLogRadiusThreshold_le (C : ℝ) {ε : ℝ} (hε : 0 < ε) {A : σ → ℝ} (h : PolyLog l N A)
    (j : ℕ) : ∀ᶠ x in l, roundedLogRadiusThreshold C ε (A x) j ≤ N x := by
  filter_upwards [logPowThreshold_le hN ((h.max hN (.const hN 0)).mul (.const hN ((C + 1) ^ j))) 1
    hε (2 * j), hN.eventually_ge_atTop 3] with x h1 h2
  exact max_le h2 (Nat.ceil_le.2 h1)

theorem truncationEntropyThreshold_le (g Cvol : ℝ) {q : σ → ℕ}
    (h : PolyLog l N fun x ↦ Real.log (q x)) :
    ∀ᶠ x in l, truncationEntropyThreshold (q x) g Cvol ≤ N x := by
  set c := max 4 Cvol * √(1 + √(2 / g))
  have h1 := ((PolyLog.const hN c).mul ((PolyLog.const hN 1).add hN
    ((PolyLog.const hN c).mul h))).eventually_le_rpow hN one_pos
  filter_upwards [h1, hN.eventually_ge_atTop 1] with x h2 h3
  rw [Real.rpow_one] at h2
  exact max_le h3 (Nat.ceil_le.2 ((le_abs_self _).trans h2))

/-- **The threshold of one round**, for `log q` and `m` bounded by a power of the logarithm. -/
theorem eventually_bootstrapThreshold_le (R : ℕ) {e₀ : ℝ} (he₀ : 0 < e₀) (he₀₁ : e₀ < 1)
    (Ctr ct Cent eent Cen een g C_T Ce : ℝ) {q m : σ → ℕ}
    (hq : PolyLog l N fun x ↦ Real.log (q x)) (hm : PolyLog l N fun x ↦ (m x : ℝ))
    (hm1 : ∀ᶠ x in l, 1 ≤ m x) :
    ∀ᶠ x in l, CollarScan.sourceBootstrapEntropyThreshold (q x) R he₀ he₀₁ Ctr ct Cent eent Cen een
      g (3 * m x) C_T Ce (m x) ≤ N x := by
  set F := BootstrapParameters.scannerExponents e₀ he₀ he₀₁ with hF
  have hc (c : ℕ) : ∀ᶠ x in l, c ≤ N x := hN.eventually_ge_atTop c
  have hκ : 0 < F.kappa := F.kappa_pos
  have hν : 0 < F.nu := F.nu_pos
  have hν' : 0 < BootstrapParameters.nu e₀ := F.nu_pos
  have hgap : 0 < 1 - F.ell - F.mu := by linarith [F.mu_lt_one_sub_ell]
  -- the coefficients
  have hlogcoef {A B : σ → ℝ} (hA : PolyLog l N A) (hB : PolyLog l N B) (e e' : ℝ) :
      PolyLog l N fun x ↦ transportLogCoefficient (q x) Ctr (A x) e (B x) e' := by
    unfold transportLogCoefficient
    exact (PolyLog.const hN 1).add hN ((hA.abs.add hN hB.abs).mul
      (((PolyLog.const hN 1).add hN ((PolyLog.const hN _).mul hq)).rpow hN (le_max_left _ _)))
  have hcharge : PolyLog l N fun x ↦ actualChargeEnergyCoefficient (q x) Ctr (m x) Cen een := by
    unfold actualChargeEnergyCoefficient
    exact (PolyLog.const hN 32).mul (hlogcoef
      (((PolyLog.const hN 10).mul (((PolyLog.const hN 10).mul hm).rpow hN (by norm_num))).mul
        (.const hN _))
      ((((PolyLog.const hN 50).mul hm).mul (.const hN _)).mul (.const hN _)) _ _)
  have hdensity : PolyLog l N fun x ↦ roughSelectedDensityCoefficient (q x) Ce (3 * m x)
      (transportLogCoefficient (q x) Ctr Cent eent Cen een) := by
    unfold roughSelectedDensityCoefficient
    exact (PolyLog.const hN 4).mul (((PolyLog.const hN 2).mul
      (((PolyLog.const hN 3).mul hm).add hN (.const hN 1))).mul
        (((PolyLog.const hN (6 * Ce + 13)).add hN ((PolyLog.const hN 6).mul hq)).add hN
          ((PolyLog.const hN 2).mul (hlogcoef (.const hN _) (.const hN _) _ _))))
  -- the source selection
  have h1 : ∀ᶠ x in l, targetTypicalWindowThreshold (q x) R Ctr g ≤ N x := by
    refine typicalTailThreshold_le hN _ ?_
    unfold targetBudgetConstant ManyBody.latticeCutBudgetConstant ManyBody.latticeCutCoefficient
    exact (PolyLog.const hN 1).max hN ((((PolyLog.const hN 1).max hN ((PolyLog.const hN _).mul
      (((PolyLog.const hN 1).add hN ((PolyLog.const hN 2).mul hq)).pow hN 2))).mul
        (.const hN _)).mul (.const hN _))
  have h2 : ∀ᶠ x in l, F.badOldHistoryThreshold Ctr (3 * m x) C_T (m x) 100 ≤ N x := by
    have h3 : PolyLog l N fun x ↦ 117 * Real.exp 1 * (m x : ℝ) / (2 * (3 * m x)) := by
      refine (PolyLog.const hN (117 * Real.exp 1 / 6)).mono ?_
      filter_upwards [hm1] with x hx
      have : (m x : ℝ) ≠ 0 := by exact_mod_cast (by omega : m x ≠ 0)
      exact le_of_eq (congrArg _ (by field_simp; ring))
    filter_upwards [roundedLogRadiusThreshold_le hN Ctr (half_pos hκ) h3 3,
      hc (max (roundedLogRadiusThreshold Ctr F.kappa (4 * badHistoryTailCount F.kappa 100) 1)
        ⌈8 * (C_T + 1)⌉₊), hc (splitCountingThreshold Ctr F.kappa F.mu)] with x h4 h5 h6
    exact max_le (max_le h4 h5) h6
  -- the energy
  have h3 : ∀ᶠ x in l, bootstrapPrincipalEnergyThreshold he₀ he₀₁
      (2 * actualChargeEnergyCoefficient (q x) Ctr (m x) Cen een / (g / 2))
      (roughSelectedDensityCoefficient (q x) Ce (3 * m x)
        (transportLogCoefficient (q x) Ctr Cent eent Cen een))
      (transportLogExponent een (een + 1 / 8)) (transportLogExponent eent een) ≤ N x := by
    filter_upwards [hc F.scaleFactsThreshold,
      natRpowThreshold_le hN ((PolyLog.const hN (4 * 32)).max hN
        ((PolyLog.const hN 2).mul hdensity)) hν',
      hc ⌈Real.logRpowThreshold 1 1 0 (BootstrapParameters.nu e₀) (transportLogExponent eent een)⌉₊,
      logRpowThreshold_le hN ((PolyLog.const hN 192).mul (((PolyLog.const hN 2).mul hcharge).mul
        (.const hN (g / 2)⁻¹))) 1 (by linarith : 0 < BootstrapParameters.nu e₀ / 4)
        (transportLogExponent een (een + 1 / 8))] with x h4 h5 h6 h7
    exact max_le h4 (max_le h5 (max_le h6 (Nat.ceil_le.2 h7)))
  have h4 : ∀ᶠ x in l, F.fixedWeightTransportThreshold (q x) Ctr ct ≤ N x := by
    filter_upwards [hc F.scaleFactsThreshold, hc 3, hc (F.bandCountThreshold 8),
      logPowThreshold_le hN ((PolyLog.const hN (4 * 32)).mul ((PolyLog.const hN 1).add hN
        ((PolyLog.const hN _).mul hq))) ct hgap 4] with x h5 h6 h7 h8
    exact max_le h5 (max_le h6 (max_le h7 (Nat.ceil_le.2 h8)))
  filter_upwards [h1, h2, h3, h4, truncationEntropyThreshold_le hN g (C_T + 1) hq,
    hc (max F.scaleFactsThreshold 3), hc (F.bandCountThreshold 8), hc F.scaleFactsThreshold,
    hc (F.roundedAdmissibilityThreshold Ctr),
    hc (max (bootstrapComparisonLossThreshold 6 (1 + (g / 2)⁻¹) e₀)
      (max (bootstrapComparisonBudgetThreshold e₀) (max (Real.natRpowThreshold F.nu 4) 3)))]
    with x k1 k2 k3 k4 k5 k6 k7 k8 k9 k10
  exact max_le (max_le k1 (max_le (max_le k2 k6) (max_le k5 k7)))
    (max_le k8 (max_le k3 (max_le k5 (max_le k9 (max_le k4 k10)))))

end Thresholds

/-- The scales with dimensions and numbers of constraints bounded by a power of the logarithm. -/
private def scales (B : ℝ) (k : ℕ) : Filter (ℕ × ℕ × ℕ) :=
  comap (fun x ↦ x.1) atTop ⊓ 𝓟 {x | 1 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧
    Real.log x.2.1 ≤ B * Real.log x.1 ^ k ∧ (x.2.2 : ℝ) ≤ B * Real.log x.1 ^ k}

private theorem exists_of_eventually_scales {B : ℝ} {k : ℕ} {p : ℕ × ℕ × ℕ → Prop}
    (h : ∀ᶠ x in scales B k, p x) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ q m : ℕ, 1 ≤ q → 1 ≤ m → Real.log q ≤ B * Real.log n ^ k →
      (m : ℝ) ≤ B * Real.log n ^ k → p (n, q, m) := by
  rw [scales, eventually_inf_principal, eventually_comap] at h
  obtain ⟨n₀, h⟩ := eventually_atTop.1 h
  exact ⟨n₀, fun n hn q m hq hm h1 h2 ↦ h n hn (n, q, m) rfl ⟨hq, hm, h1, h2⟩⟩

/-- **The threshold of a round of the bootstrap at the scale `n`, for dimensions and numbers of
constraints that grow with a power of `log n`.** For all constants there is `n₀` such that for all
`n ≥ n₀` and all `q`, `m ≥ 1` with `log q ≤ B (log n)^k` and `m ≤ B (log n)^k` the threshold of
`TNLean.PEPS.AreaLaw.Scan.CollarScan.sourceBootstrap_entropy_improvement_explicit` for sites with
`q` states that anchor at most `m` terms is at most `n`. The second statement is for the tail of the
surprisal with a cut budget that contains the factor `m`. -/
theorem exists_bootstrapThreshold_le (R : ℕ) {e₀ : ℝ} (he₀ : 0 < e₀) (he₀₁ : e₀ < 1)
    (Ctr ct Cent eent Cen een g C_T Ce B B' : ℝ) (k : ℕ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ q m : ℕ, 1 ≤ q → 1 ≤ m → Real.log q ≤ B * Real.log n ^ k →
      (m : ℝ) ≤ B * Real.log n ^ k →
      CollarScan.sourceBootstrapEntropyThreshold q R he₀ he₀₁ Ctr ct Cent eent Cen een g (3 * m) C_T
        Ce m ≤ n ∧ typicalTailThreshold (2 / g) (B' * m * (1 + Real.log q) ^ 2) ≤ n := by
  have hN : Tendsto (fun x : ℕ × ℕ × ℕ ↦ x.1) (scales B k) atTop :=
    tendsto_comap.mono_left inf_le_left
  have hS : ∀ᶠ x in scales B k, 1 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ Real.log x.2.1 ≤ B * Real.log x.1 ^ k ∧
      (x.2.2 : ℝ) ≤ B * Real.log x.1 ^ k := mem_inf_of_right (mem_principal_self _)
  have hB (f : ℕ × ℕ × ℕ → ℝ) (h : ∀ᶠ x in scales B k, 0 ≤ f x ∧ f x ≤ B * Real.log x.1 ^ k) :
      PolyLog (scales B k) (fun x ↦ x.1) f :=
    ⟨|B|, k, abs_nonneg B, by
      filter_upwards [h, eventually_one_le_log hN] with x h1 h2
      rw [abs_of_nonneg h1.1]
      exact h1.2.trans (mul_le_mul_of_nonneg_right (le_abs_self B)
        (pow_nonneg (by linarith) k))⟩
  have hq := hB (fun x ↦ Real.log x.2.1) (by
    filter_upwards [hS] with x hx using ⟨Real.log_natCast_nonneg _, hx.2.2.1⟩)
  have hm := hB (fun x ↦ x.2.2) (by
    filter_upwards [hS] with x hx using ⟨Nat.cast_nonneg _, hx.2.2.2⟩)
  exact exists_of_eventually_scales ((eventually_bootstrapThreshold_le hN R he₀ he₀₁ Ctr ct Cent
    eent Cen een g C_T Ce hq hm (by filter_upwards [hS] with x hx using hx.2.1)).and
      (typicalTailThreshold_le hN _ (((PolyLog.const hN B').mul hm).mul
        (((PolyLog.const hN 1).add hN hq).pow hN 2))))

/-- **The constant of a round without the dimension.** With `log q ≤ B (log n)^k` the bound of a
round, `C_out(q, C_e) n^(1 + (1 - ℓ) η)`, is at most `C_out(1, C_e) n^(1 + (1 - ℓ/2) η)` for
`n ≥ n₀`, with `n₀` uniform in the exponents `η` above the final one. So the constants of the rounds
stay bounded, and the exponent still decreases by a fixed factor. -/
theorem exists_restoredBudget_le {e₀ : ℝ} (he₀ : 0 < e₀) (he₀₁ : e₀ < 1) {Ce : ℝ} (hCe : 0 ≤ Ce)
    (B : ℝ) (k : ℕ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ q : ℕ, 1 ≤ q → Real.log q ≤ B * Real.log n ^ k →
      ∀ η : ℝ, (Exponents.boxError : ℝ) < η →
      bootstrapRestoredBudgetCoefficient q Ce *
          (n : ℝ) ^ (1 + (1 - BootstrapParameters.ell e₀) * η) ≤
        bootstrapRestoredBudgetCoefficient 1 Ce *
          (n : ℝ) ^ (1 + (1 - BootstrapParameters.ell e₀ / 2) * η) := by
  obtain ⟨-, -, hℓ, -, -⟩ := BootstrapParameters.parameter_bounds he₀ he₀₁
  have hb : (0 : ℝ) < Exponents.boxError := by norm_num [Exponents.boxError]
  set d := BootstrapParameters.ell e₀ / 2 * (Exponents.boxError : ℝ) with hd
  have hd0 : 0 < d := by positivity
  have hP : PolyLog atTop (fun n : ℕ ↦ n) fun n : ℕ ↦ 1 + |B| * Real.log n ^ k :=
    (PolyLog.const tendsto_id 1).add tendsto_id
      ⟨|B|, k, abs_nonneg B, Eventually.of_forall fun n ↦ le_of_eq
        (abs_of_nonneg (mul_nonneg (abs_nonneg B) (pow_nonneg (Real.log_natCast_nonneg n) k)))⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hP.eventually_le_rpow tendsto_id hd0).and
    (eventually_ge_atTop 1))
  refine ⟨n₀, fun n hn q hq hlq η hη ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hn₀ n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h2
  have hn0 : (0 : ℝ) < n := by linarith
  have hL := pow_nonneg (Real.log_natCast_nonneg n) k
  have hq0 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have h3 : 1 + Real.log q ≤ (n : ℝ) ^ d := by
    refine le_trans ?_ ((le_abs_self _).trans h1)
    have := mul_le_mul_of_nonneg_right (le_abs_self B) hL
    linarith
  have h4 : bootstrapRestoredBudgetCoefficient q Ce ≤
      bootstrapRestoredBudgetCoefficient 1 Ce * (1 + Real.log q) := by
    have hc : 0 ≤ 5 + Real.log 2 / 4 := by have := Real.log_nonneg one_le_two; linarith
    unfold bootstrapRestoredBudgetCoefficient bootstrapRestoredBudgetBaseCoefficient
    rw [Nat.cast_one, Real.log_one, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ hc
    nlinarith [mul_nonneg hCe hq0]
  have h5 : 0 ≤ bootstrapRestoredBudgetCoefficient 1 Ce := by
    unfold bootstrapRestoredBudgetCoefficient bootstrapRestoredBudgetBaseCoefficient
    rw [Nat.cast_one, Real.log_one]
    have := Real.log_nonneg one_le_two
    positivity
  calc _ ≤ bootstrapRestoredBudgetCoefficient 1 Ce * (n : ℝ) ^ d *
        (n : ℝ) ^ (1 + (1 - BootstrapParameters.ell e₀) * η) := by
        gcongr
        exact h4.trans (mul_le_mul_of_nonneg_left h3 h5)
    _ = bootstrapRestoredBudgetCoefficient 1 Ce *
        (n : ℝ) ^ (d + (1 + (1 - BootstrapParameters.ell e₀) * η)) := by
        rw [mul_assoc, ← Real.rpow_add hn0]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 ?_) h5
        nlinarith

/-! ### The recursion -/

/-- The constant after `k` rounds: a round sends `C` to `A (1 + C) + s N(C)² + C`. -/
def roundConstant (s A C₀ : ℝ) (N : ℝ → ℕ) : ℕ → ℝ
  | 0 => C₀
  | k + 1 => A * (1 + roundConstant s A C₀ N k) + s * (N (roundConstant s A C₀ N k)) ^ 2 +
      roundConstant s A C₀ N k

theorem roundConstant_nonneg {s A C₀ : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) (N : ℝ → ℕ) :
    ∀ k, 0 ≤ roundConstant s A C₀ N k
  | 0 => hC₀
  | k + 1 => by
    have := roundConstant_nonneg hs hA hC₀ N k
    rw [roundConstant]
    positivity

/-- **The recursion of the bootstrap closes.** Let `0 < ε ≤ e₀` and `0 < θ < 1`. For all `s`, `A`,
`C₀` and every function `N` there is a constant `C` with the following property. Let `E` be a
function of the scale with `E(r) ≤ s r²` and `E(r) ≤ C₀ r^(1 + e₀)` for `r ≥ 1`. Suppose that a
round is possible at every exponent `η` with `ε < η ≤ e₀`: for every `c ≥ 0`, if
`E(r) ≤ c r^(1 + η)` for all `r ≥ 1`, then `E(r) ≤ A (1 + c) r^(1 + θ η)` for all `r ≥ N(c)`. Then
`E(r) ≤ C r^(1 + ε)` for all `r ≥ 1`.

`C` is `roundConstant s A C₀ N M`, with `M` a number of rounds that depends on `ε`, `e₀` and `θ`
only. **The round is a hypothesis.** For compact QED without a cutoff it is the open statement (R)
of `docs/conjectures/area_law_bootstrap.md`, with `θ = 1 - ℓ/2`. -/
theorem exists_le_rpow_of_round {ε e₀ θ : ℝ} (hε : 0 < ε) (he₀ : 0 < e₀) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {s A C₀ : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) (N : ℝ → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ E : ℕ → ℝ, (∀ r, 1 ≤ r → E r ≤ s * (r : ℝ) ^ 2) →
      (∀ r, 1 ≤ r → E r ≤ C₀ * (r : ℝ) ^ (1 + e₀)) →
      (∀ c : ℝ, 0 ≤ c → ∀ η : ℝ, ε < η → η ≤ e₀ → (∀ r, 1 ≤ r → E r ≤ c * (r : ℝ) ^ (1 + η)) →
        ∀ r, 1 ≤ r → N c ≤ r → E r ≤ A * (1 + c) * (r : ℝ) ^ (1 + θ * η)) →
      ∀ r, 1 ≤ r → E r ≤ C * (r : ℝ) ^ (1 + ε) := by
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hε he₀) hθ1
  have hC := roundConstant_nonneg hs hA hC₀ N
  refine ⟨roundConstant s A C₀ N M, hC M, fun E hvol hinit hround ↦ ?_⟩
  -- after `k` rounds
  have key : ∀ k, ∀ r, 1 ≤ r →
      E r ≤ roundConstant s A C₀ N k * (r : ℝ) ^ (1 + max ε (θ ^ k * e₀)) := fun k ↦ by
    induction k with
    | zero =>
      intro r hr
      refine (hinit r hr).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) ?_) hC₀)
      rw [pow_zero, one_mul]
      linarith [le_max_right ε e₀]
    | succ k ih =>
      intro r hr
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      set c := roundConstant s A C₀ N k
      have hc : 0 ≤ c := hC k
      have hstep : roundConstant s A C₀ N (k + 1) = A * (1 + c) + s * (N c : ℝ) ^ 2 + c := rfl
      have hP : (1 : ℝ) ≤ (r : ℝ) ^ (1 + max ε (θ ^ (k + 1) * e₀)) :=
        Real.one_le_rpow hr1 (by have := le_max_left ε (θ ^ (k + 1) * e₀); linarith)
      have h1 : 0 ≤ A * (1 + c) := by positivity
      have h2 : 0 ≤ s * (N c : ℝ) ^ 2 := by positivity
      rw [hstep]
      rcases le_or_gt (θ ^ k * e₀) ε with hle | hlt
      · -- the exponent is reached
        have h3 : θ ^ (k + 1) * e₀ ≤ ε := by
          refine le_trans ?_ hle
          rw [pow_succ]
          have : 0 ≤ θ ^ k * e₀ := by positivity
          nlinarith
        have h4 := ih r hr
        rw [max_eq_left hle] at h4
        rw [max_eq_left h3] at hP ⊢
        refine h4.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      · rcases le_or_gt (N c) r with hN | hN
        · -- a round
          have hle : θ ^ k * e₀ ≤ e₀ := mul_le_of_le_one_left he₀.le (pow_le_one₀ hθ0.le hθ1.le)
          have h4 := hround c hc (θ ^ k * e₀) hlt hle
            (fun r hr ↦ by simpa only [max_eq_right hlt.le] using ih r hr) r hr hN
          refine h4.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 ?_)
            h1).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith)))
          rw [← mul_assoc, ← pow_succ']
          linarith [le_max_right ε (θ ^ (k + 1) * e₀)]
        · -- the small scales
          have h5 : (r : ℝ) ^ 2 ≤ (N c : ℝ) ^ 2 := by
            have : (r : ℝ) ≤ N c := by exact_mod_cast hN.le
            gcongr
          calc E r ≤ s * (r : ℝ) ^ 2 := hvol r hr
            _ ≤ s * (N c : ℝ) ^ 2 * 1 := by rw [mul_one]; gcongr
            _ ≤ _ := mul_le_mul (by linarith) hP zero_le_one (by linarith)
  intro r hr
  have h := key M r hr
  rwa [max_eq_left (by rw [← le_div_iff₀ he₀]; exact hM.le)] at h

end BootstrapScales

end LGT
