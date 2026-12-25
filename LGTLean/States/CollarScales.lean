/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.BootstrapScales
import TNLean.PEPS.AreaLaw.AmplificationProof
import TNLean.PEPS.AreaLaw.CollarEntropy.CollarInformation.PhysicalCollarInformation

/-!
# The scales of the collar bound and of the amplification for growing dimensions

The proof of the area law for spins fixes the number `q` of states of a site first, and then a
threshold for the scale `n` that depends on `q`. For a system with a cutoff that grows with `n`,
both `log q` and the number `m` of constraints at a site are only bounded by a power of `log n`, and
a threshold that depends on them could exceed `n`. `LGTLean/States/BootstrapScales.lean` shows that
this does not happen for the bootstrap of the entropy. Here the same is shown for the two other
parts of the proof, for the definitions of TNLean as they are.

* **The collar bound** (`LGT.CollarScales.exists_collarThreshold_le`). The threshold
  `sourceRoundedInformationThreshold` is a maximum that contains all the others of this part:
  `sourceFinalInformationThreshold`, `sourceSelectedSharpEnergyThreshold`,
  `sourceSelectedSharpThreshold`, `targetSharpMomentThreshold`, `finalSelectedDensityThreshold`,
  `finalSharpTransportThreshold`, `targetTypicalWindowThreshold` and `truncationEntropyThreshold`.
  It is at most `n` for `n ≥ n₀`, and `n₀` does not depend on `q`, `m` or the constant `C_e` of the
  entropy bound, as long as these are bounded by a power of `log n`.
* **The amplification** (`LGT.CollarScales.exists_amplificationThreshold_le`):
  `typicalProjectionThreshold`, the threshold `goodRealizationThreshold` for the radius, and
  `collarRadiusThreshold` for the clearance. TNLean takes the prefactor and the rate of the omission
  estimate from a bound for the number of constraints that is uniform in the lattice. Here they are
  arbitrary numbers bounded by a power of `log n`. **The exponent `c` of the omission estimate is
  fixed**; it must not depend on `n`.

**The exponent 12 of the logarithm.** The budget of a cut is `C_B n D (log n)¹²` in TNLean, and
`C_B` depends on `q` and `m`. The exponent does not have to be raised: `C_B` may itself be a power
of `log n`. In the thresholds that take `C_B` as an argument this needs no change. Three thresholds
of the collar bound contain a particular `C_B`, a function of `q` and of the range `R`, in which the
number of constraints at a site is that of a finite-range Hamiltonian. For them the statement with
an arbitrary `C_B` is proved for the function that is applied to `C_B`
(`LGT.CollarScales.exists_budgetThreshold_le`).

**The constants of the conclusions** also grow with a power of `log n`. For the collar bound the
proof gives the exponent `62497/62500 < 1 - ε`, and the difference absorbs the constant
(`LGT.CollarScales.exists_collarConstant_mul_rpow_le`). For the amplification the constant is an
argument of `collarRadiusThreshold`.

**What this does not say.** The statements are about numbers only. The theorems of TNLean that use
these thresholds are for sites of equal dimension. Versions for sites of different dimensions are
`LGT.AreaLawInterface.scanStatement` and `LGT.AreaLawInterface.amplificationAt`. `n₀` is not
computed.

## Main results

* `LGT.CollarScales.exists_collarThreshold_le` — **the thresholds of the collar bound**.
* `LGT.CollarScales.exists_budgetThreshold_le` — the same for an arbitrary budget coefficient.
* `LGT.CollarScales.exists_collarConstant_mul_rpow_le` — the constant of the collar bound.
* `LGT.CollarScales.exists_amplificationThreshold_le` — **the thresholds of the amplification**.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  Propositions 9.6 and 10.2, as formalized in TNLean. The manuscript was not consulted for this
  file; the numbers are those recorded in TNLean.
-/

open Filter TNLean.PEPS.AreaLaw TNLean.PEPS.AreaLaw.Scan TNLean.PEPS.AreaLaw.Scan.CollarScan
open LGT.BootstrapScales
open scoped Topology

noncomputable section

namespace LGT

namespace CollarScales

variable {σ : Type*} {l : Filter σ} {N : σ → ℕ}

/-! ### The coefficients -/

section Coefficients

variable (hN : Tendsto N l atTop)
include hN

theorem polyLog_transportLogCoefficient {q : σ → ℕ} {A B : σ → ℝ}
    (hq : PolyLog l N fun x ↦ Real.log (q x)) (hA : PolyLog l N A) (hB : PolyLog l N B)
    (Ctr e e' : ℝ) :
    PolyLog l N fun x ↦ transportLogCoefficient (q x) Ctr (A x) e (B x) e' := by
  unfold transportLogCoefficient
  exact (PolyLog.const hN 1).add hN ((hA.abs.add hN hB.abs).mul
    (((PolyLog.const hN 1).add hN ((PolyLog.const hN _).mul hq)).rpow hN (le_max_left _ _)))

theorem polyLog_actualChargeEnergyCoefficient {q m : σ → ℕ}
    (hq : PolyLog l N fun x ↦ Real.log (q x)) (hm : PolyLog l N fun x ↦ (m x : ℝ))
    (Ctr Cen een : ℝ) :
    PolyLog l N fun x ↦ actualChargeEnergyCoefficient (q x) Ctr (m x) Cen een := by
  unfold actualChargeEnergyCoefficient
  exact (PolyLog.const hN 32).mul (polyLog_transportLogCoefficient hN hq
    (((PolyLog.const hN 10).mul (((PolyLog.const hN 10).mul hm).rpow hN (by norm_num))).mul
      (.const hN _))
    ((((PolyLog.const hN 50).mul hm).mul (.const hN _)).mul (.const hN _)) _ _ _)

theorem polyLog_latticeCutBudgetConstant {q : σ → ℕ} (hq : PolyLog l N fun x ↦ Real.log (q x))
    (R : ℕ) (C₁ C₂ : ℝ) :
    PolyLog l N fun x ↦ ManyBody.latticeCutBudgetConstant (q x) R C₁ C₂ := by
  unfold ManyBody.latticeCutBudgetConstant ManyBody.latticeCutCoefficient
  exact ((((PolyLog.const hN 1).max hN ((PolyLog.const hN _).mul
    (((PolyLog.const hN 1).add hN ((PolyLog.const hN 2).mul hq)).pow hN 2))).mul
      (.const hN _)).mul (.const hN _))

end Coefficients

/-! ### The thresholds of the collar bound -/

section Collar

variable (hN : Tendsto N l atTop)
include hN

/-- The moments at the final weight, for a budget coefficient bounded by a power of the
logarithm. -/
theorem momentRadiusThreshold_le {CB : σ → ℝ} (h : PolyLog l N CB) (A c : ℝ) :
    ∀ᶠ x in l, finalSharpScannerExponents.momentRadiusThreshold (Exponents.scannerOmega : ℝ) (CB x)
      A c ≤ N x := by
  have ha : (0 : ℝ) < 1 - finalSharpScannerExponents.ell - finalSharpScannerExponents.mu -
      ((Exponents.scannerOmega : ℝ) + (1 + finalSharpScannerExponents.kappa) / 2) := by
    change (0 : ℝ) < 1 - (Exponents.scannerEll : ℝ) - (Exponents.scannerMu : ℝ) -
      ((Exponents.scannerOmega : ℝ) + (1 + (Exponents.scannerKappa : ℝ)) / 2)
    rw [final_scanner_moment_margin]
    norm_num
  filter_upwards [hN.eventually_ge_atTop finalSharpScannerExponents.scaleFactsThreshold,
    logPowThreshold_le hN ((PolyLog.const hN (A * 32)).mul
      (((PolyLog.const hN 2).mul h).sqrt hN)) c ha 6] with x h1 h2
  exact max_le h1 (Nat.ceil_le.2 h2)

/-- The final error, for a budget coefficient bounded by a power of the logarithm. The exponent `12`
of the logarithm is that of TNLean. -/
theorem finalSharpErrorThreshold_le {CB : σ → ℝ} (h : PolyLog l N CB) (C₀ : ℝ) :
    ∀ᶠ x in l, finalSharpErrorThreshold C₀ (CB x) ≤ N x := by
  filter_upwards [hN.eventually_ge_atTop finalSharpScaleThreshold,
    logRpowThreshold_le hN (.const hN (1 / 1000)) 1
      (by norm_num : (74969 / 100000 : ℝ) < 62497 / 62500) 1,
    logRpowThreshold_le hN ((PolyLog.const hN (74 * 32 * C₀)).mul h) 1
      (by norm_num : (250061 / 1000000 : ℝ) < 62497 / 62500) 12] with x h1 h2 h3
  exact max_le h1 (max_le (Nat.ceil_le.2 h2) (Nat.ceil_le.2 h3))

theorem finalSharpTransportThreshold_le {q : σ → ℕ} (hq : PolyLog l N fun x ↦ Real.log (q x))
    (Cr ct : ℝ) : ∀ᶠ x in l, finalSharpTransportThreshold (q x) Cr ct ≤ N x := by
  filter_upwards [hN.eventually_ge_atTop finalSharpScaleThreshold,
    logRpowThreshold_le hN (((PolyLog.const hN 32).mul ((PolyLog.const hN 1).add hN
      ((PolyLog.const hN ((2 * Cr + 3) ^ 2)).mul hq))).mul (.const hN ct⁻¹)) 1
      (by norm_num : (-37497 / 50000 : ℝ) < 0) 4] with x h1 h2
  exact max_le h1 (Nat.ceil_le.2 h2)

theorem finalSelectedEnergyThreshold_le {C : σ → ℝ} (h : PolyLog l N C) (Cl g : ℝ) :
    ∀ᶠ x in l, finalSelectedEnergyThreshold (C x) Cl g ≤ N x := by
  filter_upwards [logRpowThreshold_le hN ((PolyLog.const hN 16).mul h) (g / 4)
      (by norm_num : (-111 / 125000 : ℝ) < -1 / 2000) Cl,
    logRpowThreshold_le hN (.const hN 1) (g / 4)
      (by norm_num : (-1000 : ℝ) < -1 / 2000) 0] with x h1 h2
  exact max_le (Nat.ceil_le.2 h1) (Nat.ceil_le.2 h2)

theorem finalSelectedDensityThreshold_le {q : σ → ℕ} {Ce C₁ Ct : σ → ℝ}
    (hq : PolyLog l N fun x ↦ Real.log (q x)) (hCe : PolyLog l N Ce) (hC₁ : PolyLog l N C₁)
    (hCt : PolyLog l N Ct) (Cl : ℝ) :
    ∀ᶠ x in l, finalSelectedDensityThreshold (q x) (Ce x) (C₁ x) (Ct x) Cl ≤ N x := by
  have hC : PolyLog l N fun x ↦
      2 * (2 * (C₁ x + 1) * (6 * Ce x + 13 + 6 * Real.log (q x) + 2 * Ct x)) :=
    (PolyLog.const hN 2).mul (((PolyLog.const hN 2).mul (hC₁.add hN (.const hN 1))).mul
      ((((((PolyLog.const hN 6).mul hCe).add hN (.const hN 13))).add hN
        ((PolyLog.const hN 6).mul hq)).add hN ((PolyLog.const hN 2).mul hCt)))
  have h1 : finalSharpScannerExponents.e - finalSharpScannerExponents.mu <
      -(8 * (Exponents.scannerNu : ℝ)) - finalSharpScannerExponents.nu := by
    norm_num [finalSharpScannerExponents, Exponents.boxError, Exponents.scannerMu,
      Exponents.scannerNu]
  have h2 : ((Exponents.scannerOmega : ℝ) -
      (1 - finalSharpScannerExponents.ell - finalSharpScannerExponents.mu)) / 4 <
      -(8 * (Exponents.scannerNu : ℝ)) - finalSharpScannerExponents.nu := by
    norm_num [finalSharpScannerExponents, Exponents.scannerOmega, Exponents.scannerEll,
      Exponents.scannerMu, Exponents.scannerNu]
  filter_upwards [hN.eventually_ge_atTop finalSharpScannerExponents.scaleFactsThreshold,
    logRpowThreshold_le hN (hC.mul (.const hN 32)) (1 / 2) h1 0,
    logRpowThreshold_le hN (hC.mul (.const hN (32 ^ (1 / 4 : ℝ)))) (1 / 2) h2 Cl] with x h3 h4 h5
  exact max_le h3 (max_le (Nat.ceil_le.2 h4) (Nat.ceil_le.2 h5))

/-- The histories with too many charges, for the number `3 m` of charge slots of TNLean. -/
theorem actualChargeEnergyThreshold_le (F : ScannerExponents) {m : σ → ℕ} (hm1 : ∀ᶠ x in l, 1 ≤ m x)
    (Ctr C_T P : ℝ) :
    ∀ᶠ x in l, F.actualChargeEnergyThreshold Ctr (3 * m x) C_T (m x) P ≤ N x := by
  have hc (c : ℕ) : ∀ᶠ x in l, c ≤ N x := hN.eventually_ge_atTop c
  have h1 : PolyLog l N fun x ↦ 117 * Real.exp 1 * (m x : ℝ) / (2 * (3 * m x)) := by
    refine (PolyLog.const hN (117 * Real.exp 1 / 6)).mono ?_
    filter_upwards [hm1] with x hx
    have : (m x : ℝ) ≠ 0 := by exact_mod_cast (by omega : m x ≠ 0)
    exact le_of_eq (congrArg _ (by field_simp; ring))
  filter_upwards [roundedLogRadiusThreshold_le hN Ctr (half_pos F.kappa_pos) h1 3,
    hc (max (roundedLogRadiusThreshold Ctr F.kappa (4 * badHistoryTailCount F.kappa P) 1)
      ⌈8 * (C_T + 1)⌉₊), hc (splitCountingThreshold Ctr F.kappa F.mu),
    hc (max F.scaleFactsThreshold 3)] with x h2 h3 h4 h5
  exact max_le (max_le (max_le h2 h3) h4) h5

/-- **The threshold of the collar bound**, for `log q`, `m` and `C_e` bounded by a power of the
logarithm. -/
theorem eventually_collarThreshold_le (R : ℕ) (g C_T P Ctr ct Cent eent Cen een : ℝ) {q m : σ → ℕ}
    {Ce : σ → ℝ} (hq : PolyLog l N fun x ↦ Real.log (q x)) (hm : PolyLog l N fun x ↦ (m x : ℝ))
    (hm1 : ∀ᶠ x in l, 1 ≤ m x) (hCe : PolyLog l N Ce) :
    ∀ᶠ x in l, CollarScan.sourceRoundedInformationThreshold (q x) R g C_T (3 * m x) (m x) P (Ce x)
      Ctr ct Cent eent Cen een ≤ N x := by
  have hc (c : ℕ) : ∀ᶠ x in l, c ≤ N x := hN.eventually_ge_atTop c
  have hCB : PolyLog l N fun x ↦ statusMarginalBudgetConstant (q x) R Ctr :=
    (polyLog_latticeCutBudgetConstant hN hq R Ctr 40).add hN (.const hN 1)
  filter_upwards [
    typicalTailThreshold_le hN (2 / g)
      ((PolyLog.const hN 1).max hN (polyLog_latticeCutBudgetConstant hN hq R Ctr 4)),
    momentRadiusThreshold_le hN hCB 10 (min (1 / (32 * Real.sqrt (1 + 2 / g))) 1),
    hc (statusScaleSeparationThreshold Ctr finalSharpScannerExponents.kappa
      finalSharpScannerExponents.mu),
    actualChargeEnergyThreshold_le hN finalSharpScannerExponents hm1 Ctr C_T P,
    truncationEntropyThreshold_le hN g (C_T + 1) hq,
    finalSelectedDensityThreshold_le hN hq hCe ((PolyLog.const hN 3).mul hm)
      (polyLog_transportLogCoefficient hN hq (.const hN Cent) (.const hN Cen) Ctr eent een)
      (transportLogExponent eent een),
    finalSelectedEnergyThreshold_le hN (polyLog_actualChargeEnergyCoefficient hN hq hm Ctr Cen een)
      (transportLogExponent een (een + 1 / 8)) g,
    hc (max (Real.natRpowThreshold (Exponents.scannerNu : ℝ) 4) 3),
    finalSharpErrorThreshold_le hN hCB (512 * Real.exp 1 * (2 / g)),
    finalSharpTransportThreshold_le hN hq Ctr ct, hc (finalScannerAdmissibilityThreshold Ctr)]
    with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have h12 : 2 ≤ N x := (by omega : 2 ≤ 3).trans ((le_max_right _ _).trans h8)
  exact max_le (max_le (max_le (max_le (max_le h1 (max_le h2 h3)) (max_le h4 (max_le h5 h12)))
    (max_le h6 (max_le h7 (max_le h5 h8)))) (max_le h9 h10)) h11

/-- The constant of the collar bound is bounded by a power of the logarithm. -/
theorem polyLog_sourceFinalInformationConstant {q : σ → ℕ} {Ce : σ → ℝ}
    (hq : PolyLog l N fun x ↦ Real.log (q x)) (hCe : PolyLog l N Ce) (g C_T : ℝ) :
    PolyLog l N fun x ↦ CollarScan.sourceFinalInformationConstant (q x) g C_T (Ce x) := by
  unfold CollarScan.sourceFinalInformationConstant finalSharpErrorConstant
  exact ((((PolyLog.const hN 20).mul hCe).add hN (.const hN 62)).add hN
    ((PolyLog.const hN 24).mul hq)).add hN ((PolyLog.const hN _).mul
      ((PolyLog.const hN 1).add hN ((PolyLog.const hN _).mul hq)))

end Collar

/-! ### The thresholds of the amplification -/

section Amplification

variable (hN : Tendsto N l atTop)
include hN

/-- The typical projections, for a budget coefficient bounded by a power of the logarithm: the rate
of the tail is `(32 √((1 + ϑ) C))⁻¹`. -/
theorem typicalFailureThreshold_le {C : σ → ℝ} (h : PolyLog l N C) (ϑ s : ℝ) :
    ∀ᶠ x in l, ⌈Real.stretchedExpThreshold (2 * Real.exp (Real.exp 1 / 2))
      (32 * √((1 + ϑ) * C x))⁻¹ (1 / 10) s⌉₊ ≤ N x := by
  filter_upwards [stretchedExpThreshold_le hN (2 * Real.exp (Real.exp 1 / 2))
    (c := fun x ↦ (32 * √((1 + ϑ) * C x))⁻¹) (by
      simpa only [inv_inv] using (PolyLog.const hN 32).mul
        (((PolyLog.const hN (1 + ϑ)).mul h).sqrt hN)) (by norm_num : (0 : ℝ) < 1 / 10) s]
    with x hx using Nat.ceil_le.2 hx

theorem polyLog_tailParameterConstant {q : σ → ℕ} (hq1 : ∀ᶠ x in l, 1 ≤ q x)
    (hq : PolyLog l N fun x ↦ Real.log (q x)) (R : ℕ) :
    PolyLog l N fun x ↦ tailParameterConstant (q x) R := by
  unfold tailParameterConstant
  refine (PolyLog.const hN _).mul (PolyLog.pow hN ?_ 2)
  refine ((PolyLog.const hN 1).add hN
    ((PolyLog.const hN ((1 + 2 * R * (R + 1) : ℕ) : ℝ)).mul hq)).mono ?_
  filter_upwards [hq1] with x hx
  have h1 : (q x : ℝ) ≠ 0 := by exact_mod_cast (by omega : q x ≠ 0)
  rw [Real.log_mul (Real.exp_ne_zero 1) (pow_ne_zero _ h1), Real.log_exp, Real.log_pow]

theorem typicalProjectionThreshold_le {q : σ → ℕ} (hq1 : ∀ᶠ x in l, 1 ≤ q x)
    (hq : PolyLog l N fun x ↦ Real.log (q x)) (R : ℕ) (J Δ C₀ : ℝ) (K : ℕ) :
    ∀ᶠ x in l, typicalProjectionThreshold (q x) R J Δ C₀ K ≤ N x :=
  typicalFailureThreshold_le hN ((polyLog_tailParameterConstant hN hq1 hq R).mul
    (.const hN (1 + C₀))) (J / Δ) (2 * K)

/-- The choice of the time and of the radius, for a prefactor `A` bounded by a power of the
logarithm and a fixed decay `c`. -/
theorem goodRealizationThreshold_le {A : σ → ℝ} (h : PolyLog l N A) (C₀ c α : ℝ) :
    ∀ᶠ x in l, goodRealizationThreshold (A x) C₀ c α ≤ N x := by
  filter_upwards [((h.mul (.const hN C₀)).mul
    (.const hN (polyStretchedExpBound (c / 2) α))).eventually_le_rpow hN one_pos,
    hN.eventually_ge_atTop 2] with x h1 h2
  rw [Real.rpow_one] at h1
  exact max_le h2 (Nat.ceil_le.2 ((le_abs_self _).trans h1))

/-- The clearance, for a constant of the radius bounded by a power of the logarithm. -/
theorem collarRadiusThreshold_le {C : σ → ℝ} (h : PolyLog l N C) (η : ℝ) :
    ∀ᶠ x in l, Exponents.collarRadiusThreshold (C x) η ≤ N x := by
  have ha : (0 : ℝ) < (Exponents.beta : ℝ) - (1 - (Exponents.amplificationEpsilon : ℝ)) := by
    have : 1 - (Exponents.amplificationEpsilon : ℝ) < (Exponents.beta : ℝ) := by
      exact_mod_cast Exponents.radius_exponent_gaps.2.1.trans Exponents.radius_exponent_gaps.2.2
    linarith
  have hb : (0 : ℝ) < (Exponents.beta : ℝ) - (Exponents.radiusExponent : ℝ) := by
    have : (Exponents.radiusExponent : ℝ) < (Exponents.beta : ℝ) := by
      exact_mod_cast Exponents.radius_exponent_gaps.2.2
    linarith
  filter_upwards [hN.eventually_ge_atTop 2,
    powerRatioThreshold_le hN (C := fun _ ↦ 1) (η := fun _ ↦ η / 4) (.const hN _) ha,
    powerRatioThreshold_le hN (C := fun x ↦ 2 * max (C x) 0) (η := fun _ ↦ η / 4)
      (((PolyLog.const hN 2).mul (h.max hN (.const hN 0))).mul (.const hN (η / 4)⁻¹)) hb]
    with x h1 h2 h3
  exact max_le h1 (Nat.ceil_le.2 (max_le h2 h3))

/-- The constant of the radius, for a rate `v` of the omission estimate bounded by a power of the
logarithm and a fixed decay `c`. -/
theorem polyLog_amplificationRadiusCoefficient {v : σ → ℝ} (h : PolyLog l N v) (g c C₀ ε : ℝ)
    {α : ℝ} (hα : 0 ≤ α) (K : ℕ) :
    PolyLog l N fun x ↦ amplificationRadiusCoefficient g (amplificationRadiusConstant g (v x) c)
      C₀ α ε K := by
  unfold amplificationRadiusCoefficient amplificationRadiusConstant
  exact (((((((PolyLog.const hN (g / 2)).add hN ((PolyLog.const hN 2).mul h)).add hN
    (.const hN 12)).mul (.const hN c⁻¹)).mul (.const hN _)).rpow hN (inv_nonneg.2 hα))).add hN
      (.const hN 1)

end Amplification

/-! ### The statements at a given scale -/

/-- The scales with data of which the numbers `f i` are bounded by a power of the logarithm. -/
private theorem exists_of_polyLog {ι β : Type*} (S : Set β) (f : ι → β → ℝ) (B : ℝ) (k : ℕ)
    {p : ℕ → β → Prop}
    (h : ∀ l : Filter (ℕ × β), Tendsto Prod.fst l atTop → (∀ᶠ x in l, x.2 ∈ S) →
      (∀ i, PolyLog l Prod.fst fun x ↦ f i x.2) → ∀ᶠ x in l, p x.1 x.2) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ b ∈ S, (∀ i, |f i b| ≤ B * Real.log n ^ k) → p n b := by
  set l : Filter (ℕ × β) := comap Prod.fst atTop ⊓
    𝓟 {x | x.2 ∈ S ∧ ∀ i, |f i x.2| ≤ B * Real.log x.1 ^ k}
  have hN : Tendsto Prod.fst l atTop := tendsto_comap.mono_left inf_le_left
  have hS : ∀ᶠ x in l, x.2 ∈ S ∧ ∀ i, |f i x.2| ≤ B * Real.log x.1 ^ k :=
    mem_inf_of_right (mem_principal_self _)
  have h1 := h l hN (hS.mono fun x hx ↦ hx.1) fun i ↦ ⟨|B|, k, abs_nonneg B, by
    filter_upwards [hS, eventually_one_le_log hN] with x hx h2
    exact (hx.2 i).trans (mul_le_mul_of_nonneg_right (le_abs_self B)
      (pow_nonneg (by linarith) k))⟩
  rw [eventually_inf_principal, eventually_comap] at h1
  obtain ⟨n₀, h1⟩ := eventually_atTop.1 h1
  exact ⟨n₀, fun n hn b hb hf ↦ h1 n hn (n, b) rfl ⟨hb, hf⟩⟩

/-- **The thresholds of the collar bound at the scale `n`, for dimensions and numbers of constraints
that grow with a power of `log n`.** For all constants there is `n₀` such that for all `n ≥ n₀`, all
`q, m ≥ 1` and all `C_e` with `log q`, `m`, `|C_e| ≤ B (log n)^k` the threshold of
`TNLean.PEPS.AreaLaw.Scan.sourceTarget_finalScale_mutualInformation_of_rounded_scales_explicit`, for
sites with `q` states that anchor at most `m` terms, is at most `n`. It is a maximum of the other
thresholds of this part of the proof, which are therefore at most `n` as well. -/
theorem exists_collarThreshold_le (R : ℕ) (g C_T P Ctr ct Cent eent Cen een B : ℝ) (k : ℕ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ q m : ℕ, ∀ Ce : ℝ, 1 ≤ q → 1 ≤ m →
      Real.log q ≤ B * Real.log n ^ k → (m : ℝ) ≤ B * Real.log n ^ k →
      |Ce| ≤ B * Real.log n ^ k →
      CollarScan.sourceRoundedInformationThreshold q R g C_T (3 * m) m P Ce Ctr ct Cent eent Cen
        een ≤ n := by
  obtain ⟨n₀, h⟩ := exists_of_polyLog (β := ℕ × ℕ × ℝ) {b | 1 ≤ b.2.1}
    ![fun b ↦ Real.log b.1, fun b ↦ b.2.1, fun b ↦ b.2.2] B k
    (p := fun n b ↦ CollarScan.sourceRoundedInformationThreshold b.1 R g C_T (3 * b.2.1) b.2.1 P
      b.2.2 Ctr ct Cent eent Cen een ≤ n) fun l hN hS hf ↦
    eventually_collarThreshold_le hN R g C_T P Ctr ct Cent eent Cen een
      (q := fun x ↦ x.2.1) (m := fun x ↦ x.2.2.1) (Ce := fun x ↦ x.2.2.2) (hf 0) (hf 1) hS (hf 2)
  refine ⟨n₀, fun n hn q m Ce _ hm h1 h2 h3 ↦ h n hn (q, m, Ce) hm fun i ↦ ?_⟩
  fin_cases i
  · simpa [abs_of_nonneg (Real.log_natCast_nonneg q)] using h1
  · simpa using h2
  · simpa using h3

/-- **The thresholds that contain the budget of a cut, for an arbitrary coefficient `C_B`** with
`|C_B| ≤ B (log n)^k`, for the budget `C_B n D (log n)¹²`: the typical window, the moments at the
final weight and the final error. In TNLean `C_B` is a function of `q` and `R`; for `m` constraints
at a site it contains the factor `m`. -/
theorem exists_budgetThreshold_le (ϑ C₀ A c B : ℝ) (k : ℕ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ CB : ℝ, |CB| ≤ B * Real.log n ^ k →
      typicalTailThreshold ϑ CB ≤ n ∧
      finalSharpScannerExponents.momentRadiusThreshold (Exponents.scannerOmega : ℝ) CB A c ≤ n ∧
      finalSharpErrorThreshold C₀ CB ≤ n := by
  obtain ⟨n₀, h⟩ := exists_of_polyLog (β := ℝ) Set.univ (fun (_ : Unit) b ↦ b) B k
    (p := fun n CB ↦ typicalTailThreshold ϑ CB ≤ n ∧
      finalSharpScannerExponents.momentRadiusThreshold (Exponents.scannerOmega : ℝ) CB A c ≤ n ∧
      finalSharpErrorThreshold C₀ CB ≤ n) fun l hN _ hf ↦
    (typicalTailThreshold_le hN ϑ (hf ())).and ((momentRadiusThreshold_le hN (hf ()) A c).and
      (finalSharpErrorThreshold_le hN (hf ()) C₀))
  exact ⟨n₀, fun n hn CB hCB ↦ h n hn CB (Set.mem_univ _) fun _ ↦ hCB⟩

/-- **The constant of the collar bound** is absorbed by the exponent: with `log q`,
`|C_e| ≤ B (log n)^k` it times `n^(62497/62500)`, the bound of TNLean, is at most `n^(1 - ε)`. -/
theorem exists_collarConstant_mul_rpow_le (g C_T B : ℝ) (k : ℕ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (q : ℕ) (Ce : ℝ), Real.log q ≤ B * Real.log n ^ k →
      |Ce| ≤ B * Real.log n ^ k →
      CollarScan.sourceFinalInformationConstant q g C_T Ce * (n : ℝ) ^ (62497 / 62500 : ℝ) ≤
        (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) := by
  have hd : (0 : ℝ) < 1 - (Exponents.amplificationEpsilon : ℝ) - 62497 / 62500 := by
    norm_num [Exponents.amplificationEpsilon]
  obtain ⟨n₀, h⟩ := exists_of_polyLog (β := ℕ × ℝ) Set.univ
    ![fun b ↦ Real.log b.1, fun b ↦ b.2] B k
    (p := fun n b ↦ |CollarScan.sourceFinalInformationConstant b.1 g C_T b.2| ≤
      (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ) - 62497 / 62500) ∧ 1 ≤ n)
    fun l hN _ hf ↦ ((polyLog_sourceFinalInformationConstant hN (q := fun x ↦ x.2.1)
      (Ce := fun x ↦ x.2.2) (hf 0) (hf 1) g C_T).eventually_le_rpow hN hd).and
        (hN.eventually_ge_atTop 1)
  refine ⟨n₀, fun n hn q Ce h1 h2 ↦ ?_⟩
  obtain ⟨h3, h4⟩ := h n hn (q, Ce) (Set.mem_univ _) fun i ↦ by
    fin_cases i
    · simpa [abs_of_nonneg (Real.log_natCast_nonneg q)] using h1
    · simpa using h2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h4
  calc _ ≤ (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ) - 62497 / 62500) *
        (n : ℝ) ^ (62497 / 62500 : ℝ) := by
        gcongr
        exact (le_abs_self _).trans h3
    _ = _ := by rw [← Real.rpow_add hn0, sub_add_cancel]

/-- **The thresholds of the amplification at the scale `n`.** For all constants there is `n₀` such
that for all `n ≥ n₀` and `q ≥ 1` and all `A`, `v`, `C_t` with `log q`, `|A|`, `|v|`,
`|C_t| ≤ B (log n)^k`:

* the threshold of the typical projections is at most `n`, for the budget of TNLean, and for an
  arbitrary coefficient `C_t` of the budget;
* the threshold of the time and the radius is at most `n`, for the prefactor `A` of the truncation
  and omission estimates, with the fixed decay `c`;
* the threshold of the clearance is at most `n`, for the constant of the radius that belongs to the
  rate `v` of the omission estimate, and for the constant `8 √9 (1 + C₀ log q)` of the
  conclusion. -/
theorem exists_amplificationThreshold_le (R : ℕ) (J Δ C₀ g c ϑ η s B : ℝ) {α : ℝ} (hα : 0 ≤ α)
    (K k : ℕ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (q : ℕ) (A v Ct : ℝ), 1 ≤ q → Real.log q ≤ B * Real.log n ^ k →
      |A| ≤ B * Real.log n ^ k → |v| ≤ B * Real.log n ^ k → |Ct| ≤ B * Real.log n ^ k →
      typicalProjectionThreshold q R J Δ C₀ K ≤ n ∧
      ⌈Real.stretchedExpThreshold (2 * Real.exp (Real.exp 1 / 2)) (32 * √((1 + ϑ) * Ct))⁻¹
        (1 / 10) s⌉₊ ≤ n ∧
      goodRealizationThreshold A C₀ c α ≤ n ∧
      Exponents.collarRadiusThreshold (max (amplificationRadiusCoefficient g
        (amplificationRadiusConstant g v c) C₀ α (Exponents.amplificationEpsilon : ℝ) K)
          (8 * √9 * (1 + C₀ * Real.log q))) η ≤ n := by
  obtain ⟨n₀, h⟩ := exists_of_polyLog (β := ℕ × ℝ × ℝ × ℝ) {b | 1 ≤ b.1}
    ![fun b ↦ Real.log b.1, fun b ↦ b.2.1, fun b ↦ b.2.2.1, fun b ↦ b.2.2.2] B k
    (p := fun n b ↦ typicalProjectionThreshold b.1 R J Δ C₀ K ≤ n ∧
      ⌈Real.stretchedExpThreshold (2 * Real.exp (Real.exp 1 / 2)) (32 * √((1 + ϑ) * b.2.2.2))⁻¹
        (1 / 10) s⌉₊ ≤ n ∧
      goodRealizationThreshold b.2.1 C₀ c α ≤ n ∧
      Exponents.collarRadiusThreshold (max (amplificationRadiusCoefficient g
        (amplificationRadiusConstant g b.2.2.1 c) C₀ α (Exponents.amplificationEpsilon : ℝ) K)
          (8 * √9 * (1 + C₀ * Real.log b.1))) η ≤ n) fun l hN hS hf ↦
    (typicalProjectionThreshold_le hN (q := fun x ↦ x.2.1) hS (hf 0) R J Δ C₀ K).and
      ((typicalFailureThreshold_le hN (C := fun x ↦ x.2.2.2.2) (hf 3) ϑ s).and
        ((goodRealizationThreshold_le hN (A := fun x ↦ x.2.2.1) (hf 1) C₀ c α).and
          (collarRadiusThreshold_le hN ((polyLog_amplificationRadiusCoefficient hN
            (v := fun x ↦ x.2.2.2.1) (hf 2) g c C₀ _ hα K).max hN ((PolyLog.const hN _).mul
              ((PolyLog.const hN 1).add hN ((PolyLog.const hN C₀).mul (hf 0))))) η)))
  refine ⟨n₀, fun n hn q A v Ct hq h1 h2 h3 h4 ↦ h n hn (q, A, v, Ct) hq fun i ↦ ?_⟩
  fin_cases i
  · simpa [abs_of_nonneg (Real.log_natCast_nonneg q)] using h1
  · simpa using h2
  · simpa using h3
  · simpa using h4

end CollarScales

end LGT

end
