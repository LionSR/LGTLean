/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import TNLean.PEPS.AreaLaw.Scanner.Rounds.ActualScanMeasures

/-!
# The rounds of a scan whose energy has its own labels

TNLean defines the fill round, the charge round and the entropy defect of a charge round of a
collar scan `S : CollarScan V I` for energy terms labelled by the type `I` of the constraints of
the scan. The constructions underneath, `transportScanRound` and `TransportData.energyError`, take
any label type. Here the same definitions are stated for energy terms with their own labels `ι`:
the scan runs over the constraints near a set, the energy contains all terms.

* `CollarScan.fillScanRound`, `CollarScan.chargeScanRound`, `CollarScan.scanRound`: the rounds.
* `CollarScan.chargeEntropyDefect`: the entropy defect of the good old histories.
* `CollarScan.chargeScanRound_chargeDefect`, `CollarScan.fillScanRound_energySum`,
  `CollarScan.chargeScanRound_energySum`: the fields of the rounds in terms of the transport data.
* `CollarScan.fillScanRound_eq_actual`, `CollarScan.chargeScanRound_eq_actual`,
  `CollarScan.chargeEntropyDefect_eq_actual`: for `ι = I` they are the definitions of TNLean.

The file belongs in TNLean, where the definitions of
`TNLean/PEPS/AreaLaw/Scanner/Rounds/ActualScanMeasures.lean` and `ActualEntropySampling.lean` can
take `ι` in place of `I`; the proofs are those of TNLean.
-/

open scoped Matrix.Norms.L2Operator BigOperators Matrix
open Matrix MeasureTheory Set
open TensorPower TensorPower.ReplicaTransport Entropy

noncomputable section

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

variable {V I ι : Type} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I] [Fintype ι]
  (S : CollarScan V I) (hm : 0 < S.m) (hM : 0 < S.M) (s : ℕ)
  (n : V ⊕ Bool → ℕ) [∀ v, NeZero (n v)] (E : EnergyTerms (V ⊕ Bool) n ι)

/-- The split entropy of the good old histories of a charge round, for energy terms with their
own labels. For `ι = I` it is `CollarScan.actualChargeEntropyDefect`. -/
def chargeEntropyDefect (t : ℝ) (r : ℕ) (pre : Config r (fun v => Fin (n v)) → ℂ)
    (p : ℝ) : ℝ := by
  classical
  let D := S.actualChargeData hm hM s
  exact ∑ h, if S.IsGoodOldHistory h then
    historyWeight h * D.oldFourierCoherentIntegral n t r pre p h
      (fun θ => ∑ i, D.splitEta E i ⟨h, none⟩ ((EuclideanSpace.equiv _ ℂ).symm θ))
  else 0

variable (a : ℝ) (pre : (k : ℕ) → Config k (fun v => Fin (n v)) → ℂ)

/-- The fill round, with interpolation scale `a/2` and the literal unit sphere.
The supplied family is shared by its old and new states. -/
def fillScanRound : ScanRound ι (CoherentSphere (∀ v, Fin (n v))) :=
  transportScanRound (S.actualFillData hm hM s) n E S.IsGoodOldHistory (a / 2) pre

/-- The charge round, with interpolation scale `a/2` and the literal unit sphere.
The supplied family is shared by its old and new states. -/
def chargeScanRound : ScanRound ι (CoherentSphere (∀ v, Fin (n v))) :=
  transportScanRound (S.actualChargeData hm hM s) n E S.IsGoodOldHistory (a / 2) pre

/-- The rounds of the scan: `nm` fills and `nm` charges, interleaved with a fill
first (`08-scanner.tex`, lines 106–107), so round `j` is the fill or charge after `⌊j/2⌋`
completed fill/charge pairs. Every round uses the same supplied replica vectors. -/
def scanRound (j : ℕ) : ScanRound ι (CoherentSphere (∀ v, Fin (n v))) :=
  if IsChargeRound j then S.chargeScanRound hm hM (j / 2) n E a pre
  else S.fillScanRound hm hM (j / 2) n E a pre

/-- An odd round of the scan is its charge round. -/
theorem scanRound_of_charge {j : ℕ} (hj : IsChargeRound j) :
    S.scanRound hm hM n E a pre j = S.chargeScanRound hm hM (j / 2) n E a pre := by
  simp only [scanRound, hj, ↓reduceIte]

/-- The fill old sphere integral equals the existing literal state integral. -/
theorem integral_fillScanRound_old (ha : 0 ≤ a) (k : ℕ) (p : ℝ)
    (h : History S.K S.m S.M s)
    {f : ((∀ v, Fin (n v)) → ℂ) → ℝ} (hf : Continuous f) :
    (∫ θ, f (fun x => θ.val x) ∂(S.fillScanRound hm hM s n E a pre).μOld k p h) =
      (S.actualFillData hm hM s).oldFourierCoherentIntegral n (a / 2) k (pre k) p h f :=
  integral_transportScanRound_old (S.actualFillData hm hM s) n E S.IsGoodOldHistory (a / 2) pre
    (S.actualFillData_isAdmissible hm hM s) (div_nonneg ha (by norm_num)) k
    (S.fillTransportData_crossBandCommute _ n (div_nonneg ha (by norm_num)) k) p h hf

/-- The fill new sphere integral equals the existing literal state integral. -/
theorem integral_fillScanRound_new (ha : 0 ≤ a) (k : ℕ) (p : ℝ)
    (h : History S.K S.m S.M s) (c : Unit)
    {f : ((∀ v, Fin (n v)) → ℂ) → ℝ} (hf : Continuous f) :
    (∫ θ, f (fun x => θ.val x) ∂(S.fillScanRound hm hM s n E a pre).μNew k p h c) =
      ∫ u, Transport.fourierWeight u * realCoherentIntegral k (TransportData.base n)
        ((S.actualFillData hm hM s).state n (a / 2) k (pre k) p ⟨h, some c⟩ u) f :=
  integral_transportScanRound_new (S.actualFillData hm hM s) n E S.IsGoodOldHistory (a / 2) pre
    (S.actualFillData_isAdmissible hm hM s) (div_nonneg ha (by norm_num)) k
    (S.fillTransportData_crossBandCommute _ n (div_nonneg ha (by norm_num)) k) p h c hf

/-- The fill old and new measures have Fourier mass one half in the interior.
The replica count is unrestricted, and the hypotheses concern the supplied vector. -/
theorem fillScanRound_mass (ha : 0 ≤ a) (k : ℕ)
    (hsym : pre k ∈ symmetricSubspace k (fun v => Fin (n v))) (hpre : pre k ≠ 0)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (h : History S.K S.m S.M s) :
    ((S.fillScanRound hm hM s n E a pre).μOld k p h).real univ = 1 / 2 ∧
      ∀ c, ((S.fillScanRound hm hM s n E a pre).μNew k p h c).real univ = 1 / 2 :=
  transportScanRound_mass (S.actualFillData hm hM s) n E S.IsGoodOldHistory (a / 2) pre
    (S.actualFillData_isAdmissible hm hM s) (div_nonneg ha (by norm_num)) k
    (S.fillTransportData_crossBandCommute _ n (div_nonneg ha (by norm_num)) k) hsym hpre hp h

/-- The fill choice gain is the existing transport entropy gain, at every real p. -/
theorem fillScanRound_choiceGainSum (ha : 0 ≤ a) (k : ℕ) (p : ℝ) :
    (S.fillScanRound hm hM s n E a pre).choiceGainSum k p =
      (S.actualFillData hm hM s).entropyGain n (a / 2) k (pre k) p :=
  transportScanRound_choiceGainSum (S.actualFillData hm hM s) n E S.IsGoodOldHistory (a / 2) pre
    (S.actualFillData_isAdmissible hm hM s) (div_nonneg ha (by norm_num)) k
    (S.fillTransportData_crossBandCommute _ n (div_nonneg ha (by norm_num)) k) p

/-- Both split-probability factors in the fill energy sum agree with the
existing transport error on the closed interpolation interval. -/
theorem fillScanRound_energySum (ha : 0 ≤ a) (k : ℕ)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (S.fillScanRound hm hM s n E a pre).energySum k p =
      (S.actualFillData hm hM s).energyError E (a / 2) k (pre k) p :=
  transportScanRound_energySum (S.actualFillData hm hM s) n E S.IsGoodOldHistory (a / 2) pre
    (S.actualFillData_isAdmissible hm hM s) (div_nonneg ha (by norm_num)) k
    (S.fillTransportData_crossBandCommute _ n (div_nonneg ha (by norm_num)) k) hp

/-- The charge old sphere integral equals the existing literal state integral. -/
theorem integral_chargeScanRound_old (ha : 0 ≤ a) (k : ℕ) (p : ℝ)
    (h : History S.K S.m S.M s)
    {f : ((∀ v, Fin (n v)) → ℂ) → ℝ} (hf : Continuous f) :
    (∫ θ, f (fun x => θ.val x) ∂(S.chargeScanRound hm hM s n E a pre).μOld k p h) =
      (S.actualChargeData hm hM s).oldFourierCoherentIntegral n (a / 2) k (pre k) p h f :=
  integral_transportScanRound_old (S.actualChargeData hm hM s) n E S.IsGoodOldHistory (a / 2) pre
    (S.actualChargeData_isAdmissible hm hM s) (div_nonneg ha (by norm_num)) k
    (S.chargeTransportData_crossBandCommute _ _ n (div_nonneg ha (by norm_num)) k) p h hf

/-- The charge new sphere integral equals the existing literal state integral. -/
theorem integral_chargeScanRound_new (ha : 0 ≤ a) (k : ℕ) (p : ℝ)
    (h : History S.K S.m S.M s) (c : ChargeChoices S.K S.M)
    {f : ((∀ v, Fin (n v)) → ℂ) → ℝ} (hf : Continuous f) :
    (∫ θ, f (fun x => θ.val x) ∂(S.chargeScanRound hm hM s n E a pre).μNew k p h c) =
      ∫ u, Transport.fourierWeight u * realCoherentIntegral k (TransportData.base n)
        ((S.actualChargeData hm hM s).state n (a / 2) k (pre k) p ⟨h, some c⟩ u) f :=
  integral_transportScanRound_new (S.actualChargeData hm hM s) n E S.IsGoodOldHistory (a / 2) pre
    (S.actualChargeData_isAdmissible hm hM s) (div_nonneg ha (by norm_num)) k
    (S.chargeTransportData_crossBandCommute _ _ n (div_nonneg ha (by norm_num)) k) p h c hf

/-- The charge old and new measures have Fourier mass one half in the interior.
The replica count is unrestricted, and the hypotheses concern the supplied vector. -/
theorem chargeScanRound_mass (ha : 0 ≤ a) (k : ℕ)
    (hsym : pre k ∈ symmetricSubspace k (fun v => Fin (n v))) (hpre : pre k ≠ 0)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (h : History S.K S.m S.M s) :
    ((S.chargeScanRound hm hM s n E a pre).μOld k p h).real univ = 1 / 2 ∧
      ∀ c, ((S.chargeScanRound hm hM s n E a pre).μNew k p h c).real univ = 1 / 2 :=
  transportScanRound_mass (S.actualChargeData hm hM s) n E S.IsGoodOldHistory (a / 2) pre
    (S.actualChargeData_isAdmissible hm hM s) (div_nonneg ha (by norm_num)) k
    (S.chargeTransportData_crossBandCommute _ _ n (div_nonneg ha (by norm_num)) k) hsym hpre hp h

/-- The charge choice gain is the existing transport entropy gain, at every real p. -/
theorem chargeScanRound_choiceGainSum (ha : 0 ≤ a) (k : ℕ) (p : ℝ) :
    (S.chargeScanRound hm hM s n E a pre).choiceGainSum k p =
      (S.actualChargeData hm hM s).entropyGain n (a / 2) k (pre k) p :=
  transportScanRound_choiceGainSum (S.actualChargeData hm hM s) n E S.IsGoodOldHistory (a / 2) pre
    (S.actualChargeData_isAdmissible hm hM s) (div_nonneg ha (by norm_num)) k
    (S.chargeTransportData_crossBandCommute _ _ n (div_nonneg ha (by norm_num)) k) p

/-- Both split-probability factors in the charge energy sum agree with the
existing transport error on the closed interpolation interval. -/
theorem chargeScanRound_energySum (ha : 0 ≤ a) (k : ℕ)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (S.chargeScanRound hm hM s n E a pre).energySum k p =
      (S.actualChargeData hm hM s).energyError E (a / 2) k (pre k) p :=
  transportScanRound_energySum (S.actualChargeData hm hM s) n E S.IsGoodOldHistory (a / 2) pre
    (S.actualChargeData_isAdmissible hm hM s) (div_nonneg ha (by norm_num)) k
    (S.chargeTransportData_crossBandCommute _ _ n (div_nonneg ha (by norm_num)) k) hp

/-- The literal charge-round defect is the good-history entropy defect already
used by the physical sampling inequality, for every real interpolation parameter. -/
theorem chargeScanRound_chargeDefect (ha : 0 ≤ a) (k : ℕ) (p : ℝ) :
    (S.chargeScanRound hm hM s n E a pre).chargeDefect k p =
      S.chargeEntropyDefect hm hM s n E (a / 2) k (pre k) p := by
  rw [chargeScanRound, transportScanRound_chargeDefect _ _ _ _ _ _
    (S.actualChargeData_isAdmissible hm hM s) (div_nonneg ha (by norm_num)) k
    (S.chargeTransportData_crossBandCommute _ _ n (div_nonneg ha (by norm_num)) k)]
  unfold chargeEntropyDefect
  apply Finset.sum_congr rfl
  intro h _
  have hw : (S.actualChargeData hm hM s).histTree.weight h = historyWeight h :=
    historyMeanTree_weight _ _ _ hm hM s h
  simp only [hw]

/-- For energy terms labelled by the constraints of the scan, the entropy defect is that of
TNLean. -/
theorem chargeEntropyDefect_eq_actual (E : EnergyTerms (V ⊕ Bool) n I) (t : ℝ) (r : ℕ)
    (pre : Config r (fun v => Fin (n v)) → ℂ) (p : ℝ) :
    S.chargeEntropyDefect hm hM s n E t r pre p =
      S.actualChargeEntropyDefect hm hM s n E t r pre p := rfl

/-- For energy terms labelled by the constraints of the scan, the fill round is that of
TNLean. -/
theorem fillScanRound_eq_actual (E : EnergyTerms (V ⊕ Bool) n I) :
    S.fillScanRound hm hM s n E a pre = S.actualFillScanRound hm hM s n E a pre := rfl

/-- For energy terms labelled by the constraints of the scan, the charge round is that of
TNLean. -/
theorem chargeScanRound_eq_actual (E : EnergyTerms (V ⊕ Bool) n I) :
    S.chargeScanRound hm hM s n E a pre = S.actualChargeScanRound hm hM s n E a pre := rfl

end TNLean.PEPS.AreaLaw.Scan.CollarScan

end
