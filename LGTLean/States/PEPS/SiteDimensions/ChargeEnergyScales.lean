/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Batteries.Tactic.OpenPrivate
import LGTLean.States.PEPS.SiteDimensions.EnergyBalance
import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.GenericChargeEnergy

/-!
# The energy of a charge round at the scales of the source

The bound of `EnergyBalance.lean` at the scales `m = ⌊n^μ⌋`, `D = ⌈n^κ⌉`, `K = ⌊n^(1-ℓ)⌋ / (8 m)`
and `r₀ = ⌈C_r (log n)²⌉`: with `a = W / K` and the density `Q / (K n D)` of the entropy defect `Q`,

`|C_en| a² (log-dimension)^e · error ≤ C W² n^ℓ D² (log n)^c`
`  ((1 - p) (Q / (K n D))^(1/8) + (1 - p) n^(-P) + p)`.

* `charge_energy_coefficients_of_threshold_le`: this bound, with the coefficient
  `C = actualChargeEnergyCoefficient q₀ C_r multiplicity C_en e` and the exponent
  `c = transportLogExponent e (e + 1/8)` of TNLean.
* `CollarScan.charge_defect_le_of_density_energy_bound`: the excess of the mean energy, in units of
  the gap, after the bound is inserted.

**Uniformity.** The threshold for `n` is `F.actualChargeEnergyThreshold C_r C₁ C_t multiplicity P`.
It depends on the number `multiplicity` of constraints of the scan at one anchor, and not on the
dimensions. The bound `q₀` of the dimensions within distance `2 r₀` of the truncation set enters
only the coefficient `C`. The energy consists of the terms with the designated supports of the scan;
terms that avoid the truncation set do not contribute to the error (`energyError_sum_eq`).

The definitions of the coefficient and of the thresholds are those of TNLean. The statements and
proofs are those of TNLean for one dimension at all sites
(`TNLean/PEPS/AreaLaw/CollarEntropy/ChargePoints/GenericChargeEnergy.lean`). The file belongs in
TNLean, in place of it. The estimate is that of OpenAI, *A two-dimensional area law from a global
spectral gap*, `08-scanner.tex`, as cited there.
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Filter MeasureTheory Set TensorPower TensorPower.ReplicaTransport Entropy
open ManyBody (ambientDilation planeDomainGraph ambientDepth supDist designatedSupport)

open private charge_energy_coefficient_identity from
  TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.GenericChargeEnergy

noncomputable section

namespace TNLean.PEPS.AreaLaw.Scan

/-- The error of the energy of a charge round is nonnegative. -/
theorem CollarScan.charge_energyError_nonneg
    {V I ι : Type} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I] [Fintype ι]
    (S : CollarScan V I) (hm : 0 < S.m) (hM : 0 < S.M) (s : ℕ)
    (n : V ⊕ Bool → ℕ) [∀ v, NeZero (n v)] (E : EnergyTerms (V ⊕ Bool) n ι)
    {a : ℝ} (ha : 0 ≤ a) (k : ℕ)
    (pre : Config k (fun v ↦ Fin (n v)) → ℂ) (p : ℝ) :
    0 ≤ (S.actualChargeData hm hM s).energyError E (a / 2) k pre p := by
  classical
  let D := S.actualChargeData hm hM s
  let T := D.tree (Set.projIcc (0 : ℝ) 1 zero_le_one p)
  have hadm : D.IsAdmissible := S.actualChargeData_isAdmissible hm hM s
  have ha2 : 0 ≤ a / 2 := div_nonneg ha (by norm_num)
  have hcomm : D.CrossBandCommute n (a / 2) k :=
    S.chargeTransportData_crossBandCommute
      (historyMeanTree S.K S.m S.M hm hM s)
      (fun _ ↦ chargeChoiceTree S.K S.M hM) n ha2 k
  change 0 ≤ D.energyError E (a / 2) k pre p
  unfold TransportData.energyError
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ ?_
  · exact Finset.sum_nonneg fun j _ ↦ T.weight_nonneg j
  · refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (T.weight_nonneg j) ?_
    refine MeasureTheory.integral_nonneg fun u ↦ mul_nonneg
      (Real.sinhRatioDensity_pos ⟨by norm_num, by norm_num⟩ u).le ?_
    exact TensorPower.realCoherentIntegral_nonneg _
      (D.posSemidef_state hadm ha2 hcomm pre p j u)
      (fun _ ↦ rpow_one_div_eight_nonneg _)

/-- The excess of the mean energy at a charge round, after the bound of the error of the energy is
inserted. The first hypothesis is the bound from the transport, in units of the gap `g / 2`; the
second one is the conclusion of `charge_energy_coefficients_of_threshold_le`. -/
theorem CollarScan.charge_defect_le_of_density_energy_bound
    {V I ι : Type} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I] [Fintype ι]
    (S : CollarScan V I) (hm : 0 < S.m) (hM : 0 < S.M) (s : ℕ)
    (dims : V ⊕ Bool → ℕ) [∀ v, NeZero (dims v)] (E : EnergyTerms (V ⊕ Bool) dims ι)
    {q₀ : ℕ} (hq₀ : 1 ≤ q₀) {g W : ℝ} (hg : 0 < g) (hW : 0 ≤ W) (Cen een cap rem e₀ μ : ℝ)
    (pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ) (k : ℕ) (p : ℝ) :
    let a := W / (S.K : ℝ)
    let ℓ := transportLogDimBound q₀ S.r₀
    let err := (S.actualChargeData hm hM s).energyError E (a / 2) k (pre k) p
    (μ - e₀) / (g / 2) ≤ (e₀ + Cen * a ^ 2 * ℓ ^ een * err + rem) / (g / 2) →
    |Cen| * a ^ 2 * ℓ ^ een * err ≤ cap →
    (μ - e₀) / (g / 2) ≤ (e₀ + cap + rem) / (g / 2) := by
  intro a ℓ err htransport hcoefficient
  have ha : 0 ≤ a := div_nonneg hW (Nat.cast_nonneg S.K)
  have herr : 0 ≤ err := S.charge_energyError_nonneg hm hM s dims E ha k (pre k) p
  have hℓ : 0 ≤ ℓ := zero_le_one.trans (one_le_transportLogDimBound hq₀ S.r₀)
  have hcoef : Cen * a ^ 2 * ℓ ^ een * err ≤ |Cen| * a ^ 2 * ℓ ^ een * err :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self Cen) (sq_nonneg a))
        (Real.rpow_nonneg hℓ een)) herr
  exact htransport.trans (div_le_div_of_nonneg_right
    (_root_.add_le_add (_root_.add_le_add le_rfl (hcoef.trans hcoefficient)) le_rfl)
    (half_pos hg).le)

end TNLean.PEPS.AreaLaw.Scan

namespace LGT.SiteDimensions

open TNLean.PEPS.AreaLaw.Scan TNLean.PEPS.AreaLaw.Scan.CollarScan

open Classical in
/-- The bound of the energy of a charge round at the scales of the source, from the explicit
threshold `F.badOldHistoryThreshold Cr C1 Ct multiplicity P` on. The threshold does not depend on
the dimensions. -/
theorem charge_energyError_le_of_threshold_le
    (F : ScannerExponents) {q₀ : ℕ} (hq₀ : 1 ≤ q₀) {Cr C1 Ct : ℝ}
    (hCr : 0 < Cr) (hC1 : 0 < C1) (hCt : 0 ≤ Ct)
    (multiplicity : ℕ) (P : ℝ) {n : ℕ}
    (hthr : F.badOldHistoryThreshold Cr C1 Ct multiplicity P ≤ n) :
    ∀ (I : Type) [Fintype I] [LinearOrder I] (Λ T : Finset (ℤ × ℤ)) (hT : T.Nonempty)
      (S : CollarScan ↥Λ I),
      S.n = n → S.m = ⌊(n : ℝ) ^ F.mu⌋₊ →
      S.K = ⌊(n : ℝ) ^ (1 - F.ell)⌋₊ / (8 * S.m) →
      S.D = ⌈(n : ℝ) ^ F.kappa⌉₊ →
      S.r₀ = roundedLogRadius Cr n → S.C₁ = C1 →
      (T.card : ℝ) ≤ Ct * (n : ℝ) ^ 2 →
      S.graph = planeDomainGraph Λ → S.depth = (fun x ↦ ambientDepth T hT x.val) →
      (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
        ((2 * ⌊(n : ℝ) ^ (1 - F.ell)⌋₊ +
          10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
      (∀ d : ℕ, 1 ≤ d → d ≤ ⌊(n : ℝ) ^ (1 - F.ell)⌋₊ →
        (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n) →
      (∀ y, (Finset.univ.filter fun i ↦ S.anchor i = y).card ≤ multiplicity) →
      ∃ (hm : 0 < S.m) (hM : 0 < S.M),
        ∀ (dims : ↥Λ ⊕ Bool → ℕ) [∀ v, NeZero (dims v)] (E : EnergyTerms (↥Λ ⊕ Bool) dims I),
          (∀ i, E.support i = (designatedSupport S.graph
            (S.truncationSet ⌊(n : ℝ) ^ (1 - F.ell)⌋₊) S.r₀ (S.anchor i)).map
              ⟨Sum.inl, Sum.inl_injective⟩) →
          (∀ y ∈ S.truncationSet ⌊(n : ℝ) ^ (1 - F.ell)⌋₊, ∀ x,
            S.graph.edist y x ≤ (2 * S.r₀ : ℕ) → dims (Sum.inl x) ≤ q₀) →
          ∀ (s : ℕ), s + 1 ≤ S.n * S.m →
          ∀ (a : ℝ), 0 ≤ a → ∀ (k : ℕ)
          (pre : (r : ℕ) → Config r (fun v ↦ Fin (dims v)) → ℂ),
          pre k ∈ symmetricSubspace k (fun v ↦ Fin (dims v)) →
          pre k ≠ 0 → ∀ p ∈ Ioo (0 : ℝ) 1,
          let A : ℝ := 10 * S.K * S.n * S.D * multiplicity
          let ℓ := transportLogDimBound q₀ S.r₀
          (S.actualChargeData hm hM s).energyError E (a / 2) k (pre k) p ≤
            (10 * (S.D : ℝ) / S.m) *
              ((1 - p) * A ^ (7 / 8 : ℝ) *
                (S.actualChargeEntropyDefect hm hM s dims E
                  (a / 2) k (pre k) p) ^ (1 / 8 : ℝ) +
                A * (2 * ℓ) ^ (1 / 8 : ℝ) / 2 *
                  ((1 - p) * (n : ℝ) ^ (-P) + p)) := by
  intro I _ _ Λ T hT S hSn hsm hK hD hr hC ht hgraph hdepth hclear hrows hmult
  obtain ⟨hnS, hrS, hDpos, hmargin, hL, htail⟩ :=
    F.badOldHistory_of_badOldHistoryThreshold_le.{0} hCr hC1 hCt multiplicity P hthr
      I Λ T hT S hSn hsm hK hD hr hC ht hgraph hdepth hclear hrows hmult
  have hm : 0 < S.m := by omega
  have hCpos : 0 < S.C₁ := by simpa only [hC] using hC1
  have hM : 0 < S.M := chargeSlotCount_pos hCpos (by omega) hDpos
  refine ⟨hm, hM, ?_⟩
  intro dims _ E hE hdim s hs a ha k pre hsym hpre p hp
  let A : ℝ := 10 * S.K * S.n * S.D * multiplicity
  let ℓ := transportLogDimBound q₀ S.r₀
  let b := ∑ hist : History S.K S.m S.M s,
    if S.IsGoodOldHistory hist then 0 else historyWeight hist
  have hbad : (1 - p) * b + p ≤ (1 - p) * (n : ℝ) ^ (-P) + p :=
    add_le_add
      (mul_le_mul_of_nonneg_left (htail s (by omega)) (sub_nonneg.mpr hp.2.le)) (le_refl p)
  have hℓ : 0 ≤ ℓ := zero_le_one.trans (one_le_transportLogDimBound hq₀ S.r₀)
  calc
    _ ≤ (10 * (S.D : ℝ) / S.m) *
        ((1 - p) * A ^ (7 / 8 : ℝ) *
          (S.actualChargeEntropyDefect hm hM s dims E
            (a / 2) k (pre k) p) ^ (1 / 8 : ℝ) +
          A * (2 * ℓ) ^ (1 / 8 : ℝ) / 2 * ((1 - p) * b + p)) :=
      S.actualCharge_energyError_le_sites hT hgraph hdepth dims E hq₀ hE hdim
        hnS hs hrS hDpos hmargin hL hCpos hrows hmult hclear hm hM ha k pre hsym hpre hp
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hbad (by positivity)))
        (by positivity)

open Classical in
/-- **The energy of a charge round in the form of the source**, with the explicit coefficient
`actualChargeEnergyCoefficient q₀ Cr multiplicity Cen een` and the explicit exponent
`transportLogExponent een (een + 1 / 8)` of the logarithm, at every `n` from the explicit threshold
`F.actualChargeEnergyThreshold Cr C1 Ct multiplicity P` on. The threshold does not depend on the
dimensions; the coefficient depends on their bound `q₀` near the target. -/
theorem charge_energy_coefficients_of_threshold_le
    (F : ScannerExponents) {q₀ : ℕ} (hq₀ : 1 ≤ q₀)
    {Cr C1 Ct : ℝ} (hCr : 0 < Cr) (hC1 : 0 < C1) (hCt : 0 ≤ Ct)
    (multiplicity : ℕ) (P Cen een : ℝ) {n : ℕ}
    (hthr : F.actualChargeEnergyThreshold Cr C1 Ct multiplicity P ≤ n) :
      ∀ (I : Type) [Fintype I] [LinearOrder I] (Λ T : Finset (ℤ × ℤ)) (hT : T.Nonempty)
      (S : CollarScan ↥Λ I),
      S.n = n → S.m = ⌊(n : ℝ) ^ F.mu⌋₊ →
      S.K = ⌊(n : ℝ) ^ (1 - F.ell)⌋₊ / (8 * S.m) →
      S.D = ⌈(n : ℝ) ^ F.kappa⌉₊ →
      S.r₀ = roundedLogRadius Cr n → S.C₁ = C1 →
      (T.card : ℝ) ≤ Ct * (n : ℝ) ^ 2 →
      S.graph = planeDomainGraph Λ → S.depth = (fun x ↦ ambientDepth T hT x.val) →
      (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
        ((2 * ⌊(n : ℝ) ^ (1 - F.ell)⌋₊ +
          10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
      (∀ d : ℕ, 1 ≤ d → d ≤ ⌊(n : ℝ) ^ (1 - F.ell)⌋₊ →
        (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n) →
      (∀ y, (Finset.univ.filter fun i ↦ S.anchor i = y).card ≤ multiplicity) →
      ∃ (hm : 0 < S.m) (hM : 0 < S.M),
        ∀ (dims : ↥Λ ⊕ Bool → ℕ) [∀ v, NeZero (dims v)] (E : EnergyTerms (↥Λ ⊕ Bool) dims I),
          (∀ i, E.support i = (designatedSupport S.graph
            (S.truncationSet ⌊(n : ℝ) ^ (1 - F.ell)⌋₊) S.r₀ (S.anchor i)).map
              ⟨Sum.inl, Sum.inl_injective⟩) →
          (∀ y ∈ S.truncationSet ⌊(n : ℝ) ^ (1 - F.ell)⌋₊, ∀ x,
            S.graph.edist y x ≤ (2 * S.r₀ : ℕ) → dims (Sum.inl x) ≤ q₀) →
          ∀ (s : ℕ), s + 1 ≤ S.n * S.m →
          ∀ (W : ℝ), 0 ≤ W → ∀ (k : ℕ)
          (pre : (r : ℕ) → Config r (fun v ↦ Fin (dims v)) → ℂ),
          pre k ∈ symmetricSubspace k (fun v ↦ Fin (dims v)) →
          pre k ≠ 0 → ∀ p ∈ Ioo (0 : ℝ) 1,
          let a := W / (S.K : ℝ)
          let ℓ := transportLogDimBound q₀ S.r₀
          |Cen| * a ^ 2 * ℓ ^ een *
            (S.actualChargeData hm hM s).energyError E (a / 2) k (pre k) p ≤
              actualChargeEnergyCoefficient q₀ Cr multiplicity Cen een * W ^ 2 *
                (n : ℝ) ^ F.ell * (S.D : ℝ) ^ 2 *
                (Real.log n) ^ transportLogExponent een (een + 1 / 8) *
                ((1 - p) * (S.actualChargeEntropyDefect hm hM s dims E
                  (a / 2) k (pre k) p / (S.K * n * S.D : ℝ)) ^ (1 / 8 : ℝ) +
                  (1 - p) * (n : ℝ) ^ (-P) + p) := by
  simp only [ScannerExponents.actualChargeEnergyThreshold, max_le_iff] at hthr
  obtain ⟨hbad, hsf, hn3⟩ := hthr
  obtain ⟨hCd, -, hcoeff⟩ := transport_coefficients_log_bound hq₀ hCr.le
    (10 * (10 * (multiplicity : ℝ)) ^ (7 / 8 : ℝ) * |Cen|) een
    (50 * (multiplicity : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) * |Cen|) (een + 1 / 8)
  have hF := scaleFacts_of_scaleFactsThreshold_le F hsf
  have hlogn := Real.one_le_log_natCast_of_three_le hn3
  rw [actualChargeEnergyCoefficient]
  generalize transportLogCoefficient q₀ Cr _ een _ (een + 1 / 8) = Cd at hCd hcoeff ⊢
  generalize transportLogExponent een (een + 1 / 8) = Cl at hcoeff ⊢
  generalize (32 : ℝ) = Cs at hF ⊢
  intro I _ _ Λ T hT S hSn hsm hK hD hr hC ht hgraph hdepth hclear hrows hmult
  obtain ⟨hm, hM, henergy⟩ := charge_energyError_le_of_threshold_le F hq₀ hCr hC1 hCt
    multiplicity P hbad I Λ T hT S hSn hsm hK hD hr hC ht hgraph hdepth hclear hrows hmult
  have hmX : S.m = F.m n := hsm
  have hKX : S.K = F.K n := by
    simpa only [ScannerExponents.K, ScannerExponents.L, hmX] using hK
  have hDX : S.D = F.D n := hD
  have hKpos : (0 : ℝ) < S.K := by
    exact_mod_cast (show 0 < S.K by rw [hKX]; exact lt_of_lt_of_le Nat.zero_lt_one hF.one_le_K)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := hF.two_le_n; omega)
  have hDpos : (0 : ℝ) < S.D := by
    exact_mod_cast (show 0 < S.D by rw [hDX]; exact lt_of_lt_of_le Nat.zero_lt_one hF.one_le_D)
  have hmpos : (0 : ℝ) < S.m := by exact_mod_cast hm
  have hscale : (n : ℝ) * (S.D : ℝ) ^ 2 / (S.m * S.K : ℝ) ≤
      Cs * (n : ℝ) ^ F.ell * (S.D : ℝ) ^ 2 := by
    simpa only [hmX, hKX, hDX] using hF.coefficient_le
  refine ⟨hm, hM, ?_⟩
  intro dims _ E hE hdim s hs W hW k pre hsym hpre p hp
  let a := W / (S.K : ℝ)
  let ℓ := transportLogDimBound q₀ S.r₀
  let Q := S.actualChargeEntropyDefect hm hM s dims E (a / 2) k (pre k) p
  let B : ℝ := S.K * n * S.D
  let U := (1 - p) * (Q / B) ^ (1 / 8 : ℝ)
  let Z := (1 - p) * (n : ℝ) ^ (-P) + p
  have ha : 0 ≤ a := div_nonneg hW hKpos.le
  have hℓ : 1 ≤ ℓ := one_le_transportLogDimBound hq₀ S.r₀
  have hℓpos : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hQ : 0 ≤ Q := S.actualChargeEntropyDefect_nonneg hm hM s dims E ha k pre p
  have hB : 0 < B := mul_pos (mul_pos hKpos hnpos) hDpos
  have hU : 0 ≤ U := mul_nonneg (sub_nonneg.mpr hp.2.le)
    (Real.rpow_nonneg (div_nonneg hQ hB.le) _)
  have hZ : 0 ≤ Z := add_nonneg
    (mul_nonneg (sub_nonneg.mpr hp.2.le) (Real.rpow_nonneg hnpos.le _)) hp.1.le
  obtain ⟨hcgood, hcbad⟩ := hcoeff n hlogn ℓ hℓ (by simp only [ℓ, hr]; exact le_rfl)
  have hcombined :
      (10 * (10 * (multiplicity : ℝ)) ^ (7 / 8 : ℝ) * |Cen| * ℓ ^ een) * U +
        (50 * (multiplicity : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) * |Cen| *
          ℓ ^ (een + 1 / 8)) * Z ≤ Cd * (Real.log n) ^ Cl * (U + Z) := by
    calc
      _ ≤ (Cd * (Real.log n) ^ Cl) * U + (Cd * (Real.log n) ^ Cl) * Z :=
        add_le_add (mul_le_mul_of_nonneg_right hcgood hU)
          (mul_le_mul_of_nonneg_right hcbad hZ)
      _ = _ := by ring
  calc
    _ ≤ |Cen| * a ^ 2 * ℓ ^ een * ((10 * (S.D : ℝ) / S.m) *
        ((1 - p) * (10 * S.K * n * S.D * multiplicity : ℝ) ^ (7 / 8 : ℝ) *
          Q ^ (1 / 8 : ℝ) + (10 * S.K * n * S.D * multiplicity : ℝ) *
          (2 * ℓ) ^ (1 / 8 : ℝ) / 2 * Z)) := by
      exact mul_le_mul_of_nonneg_left
        (by simpa only [hSn] using henergy dims E hE hdim s hs a ha k pre hsym hpre p hp)
        (by positivity)
    _ = W ^ 2 * ((n : ℝ) * (S.D : ℝ) ^ 2 / (S.m * S.K : ℝ)) *
        ((10 * (10 * (multiplicity : ℝ)) ^ (7 / 8 : ℝ) * |Cen| * ℓ ^ een) * U +
          (50 * (multiplicity : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) * |Cen| *
            ℓ ^ (een + 1 / 8)) * Z) :=
      charge_energy_coefficient_identity hKpos hmpos hB hℓpos (Nat.cast_nonneg _) hQ
        W p Z Cen een
    _ ≤ W ^ 2 * ((n : ℝ) * (S.D : ℝ) ^ 2 / (S.m * S.K : ℝ)) *
        (Cd * (Real.log n) ^ Cl * (U + Z)) :=
      mul_le_mul_of_nonneg_left hcombined (by positivity)
    _ ≤ W ^ 2 * (Cs * (n : ℝ) ^ F.ell * (S.D : ℝ) ^ 2) *
        (Cd * (Real.log n) ^ Cl * (U + Z)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (sq_nonneg W))
        (by positivity)
    _ = _ := by dsimp only [U, Z, Q, B]; ring

end LGT.SiteDimensions

end
