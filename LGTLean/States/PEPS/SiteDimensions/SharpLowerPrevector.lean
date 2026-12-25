/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.SiteDimensions.RoughLowerPrevector
import TNLean.PEPS.AreaLaw.CollarEntropy.NormComparisons.ActualSharpLowerPrevector

/-!
# The sharp lower comparison for sites of different dimensions

Let `H` be a matrix on sites with dimensions `q v`, with a gap above a state `Ωt`, and let the
moments of the surprisal of `Ωt` be bounded by `log E e^{u K_U} ≤ u S_U + Kmom u²` for `|u| ≤ rMom`,
for the regions `U` of all statuses of a collar scan. If `10 a ≤ min(rMom, 1)`, then the squared
norm `Nsq` of the filtered vector of a round satisfies

`(a / 2) ∑_g (2 s + (1 - τ) G_g - 2 τ log d - (3 + 1 / a) h(τ) - 25 Kmom a`
`  - (δ / τ) max(0, 2 s + G_max) - remainder) ≤ - log Nsq / k`,

where `G_g` is the mean over the terminal partitions of `S(Q_g) + S((Q_g ∪ Y_g)ᶜ) - S(Y_g)`, `s` the
entropy per copy of the auxiliary labels and `δ` the excess of the mean energy in units of the gap.

* `terminalPartition_statusMarginalMoments`: the moments for the terminal partitions.
* `exists_scan_sharp_lower_norm`: the comparison for a finite number of copies.
* `exists_scan_suppliedPrevector_sharp_lower`: the comparison for the replica prevectors of one
  state.

The gap of `H` and the bound of the moments are hypotheses; the second one is supplied by
`HasStatusMoments` with `Kmom = 512 e (2 / g) B` and `rMom = (32 √(1 + 2 / g))⁻¹ / √B`, where `B` is
the budget of the cuts. The dimensions `q v` enter only through this budget. The energy `E` has its
own labels `ι` and enters through `∑ i, E.term i = H ⊗ 1`.

The statements and proofs are those of TNLean for one dimension at all sites
(`TNLean/PEPS/AreaLaw/CollarEntropy/NormComparisons/ActualSharpLowerPrevector.lean`). The file
belongs in TNLean, in place of it. The comparison is that of OpenAI, *A two-dimensional area law
from a global spectral gap*, `07-comparators.tex` and `08-scanner.tex`, as cited there.
-/

noncomputable section

open Matrix TensorPower TensorPower.ReplicaTransport PermutationRepresentation Filter
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator Topology
open TNLean.PEPS.AreaLaw.Scan TNLean.PEPS.AreaLaw.Scan.CollarScan

open private sharp_lower_rate_of_finite_copy from
  TNLean.PEPS.AreaLaw.CollarEntropy.NormComparisons.ActualSharpLowerPrevector

namespace LGT.SiteDimensions

open ActualTerminals

open Classical in
/-- Bounds of the moments for the regions of all statuses, before and after a charge, are bounds for
the regions of the terminal partitions. -/
theorem terminalPartition_statusMarginalMoments
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I] {q : V → ℕ}
    (S : CollarScan V I) (Ωt : EuclideanSpace ℂ (∀ v : V, Fin (q v))) (Kmom rMom : ℝ)
    (hmom : ∀ (s : ℕ) (hist : History S.K S.m S.M s) (g : Fin S.K),
      (s ≤ S.n * S.m → ∀ Q ∈ statusMarginalRegions S.depth (S.state hist g),
        ∀ u : ℝ, |u| ≤ rMom →
          Real.log (Entropy.surprisalMoment
            (ManyBody.regionState_isHermitian Q Ωt).eigenvalues u) ≤
            u * ManyBody.regionEntropy Ωt Q + Kmom * u ^ 2) ∧
      (s + 1 ≤ S.n * S.m →
        ∀ Q ∈ statusMarginalRegions S.depth (S.oldChargeState hist g),
          ∀ u : ℝ, |u| ≤ rMom →
            Real.log (Entropy.surprisalMoment
              (ManyBody.regionState_isHermitian Q Ωt).eigenvalues u) ≤
              u * ManyBody.regionEntropy Ωt Q + Kmom * u ^ 2)) :
    let σ := terminalPartition S (S.n * S.m)
    ∀ j g (U : Finset V),
      U ∈ statusMarginalRegions S.depth (σ j g) →
      ∀ u : ℝ, |u| ≤ rMom →
        Real.log (Entropy.surprisalMoment
          (ManyBody.regionState_posSemidef U Ωt).isHermitian.eigenvalues u) ≤
          u * ManyBody.regionEntropy Ωt U + Kmom * u ^ 2 := by
  classical
  intro σ j g U hU u hu
  cases j with
  | inl s => exact (hmom s.fst.val s.snd g).left (Nat.le_of_lt_succ s.fst.isLt) U hU u hu
  | inr s => exact (hmom s.fst.val s.snd g).right (Nat.succ_le_of_lt s.fst.isLt) U hU u hu

open Classical in
/-- **The sharp lower comparison** for `k` copies. The matrix `H` has a gap above `Ωt` by
hypothesis, `E` is any family of terms with sum `H ⊗ 1`, and the moments of the regions are bounded
by hypothesis, with the coefficient `K` for `|v| ≤ rMom`. -/
theorem exists_scan_sharp_lower_norm
    {V I ι : Type} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I] [Fintype ι]
    {q : V → ℕ} {d : ℕ} [∀ v, NeZero (q v)] [NeZero d] (a : ℝ) (ha : 0 < a) :
    ∃ c Cf : ℝ, 0 ≤ c ∧ 0 ≤ Cf ∧
      ∀ (S : CollarScan V I)
        (hm : 0 < S.m) (hM : 0 < S.M) (Horizon : ℕ)
        (H : Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ)
        (E : EnergyTerms (V ⊕ Bool) (augmentedDims q fun _ => d) ι)
        (_ : ∑ i, E.term i = augmentOperator q (fun _ => d) H)
        (Ωt : EuclideanSpace ℂ (∀ v : V, Fin (q v))) (e₀ gap : ℝ),
      ‖Ωt‖ = 1 →
      (H - (e₀ : ℂ) • 1 -
        (gap : ℂ) • (1 - vecMulVec Ωt.ofLp (star Ωt.ofLp))).PosSemidef →
      0 < gap →
      let β := fun v : V => Fin (q v)
      let ι₀ := addedSiteSpace (addedSiteSpace β (Fin d)) (Fin d)
      let n := augmentedDims q (fun _ => d)
      let σ := terminalPartition S Horizon
      let Q := fun j g => receiving (σ j g) false
      let Y := fun j g => middle (σ j g)
      ∀ K rMom : ℝ,
      (∀ (j : terminalFamily S.K S.m S.M Horizon) (g : Fin S.K)
          (b : Fin 3) (v : ℝ), |v| ≤ rMom →
        let U := ManyBody.regionalPhysicalRegion (Q j g) (Y j g) b
        Real.log (Entropy.surprisalMoment
          (ManyBody.regionState_posSemidef U Ωt).isHermitian.eigenvalues v) ≤
            v * ManyBody.regionEntropy Ωt U + K * v ^ 2) →
      10 * a ≤ rMom → 10 * a ≤ 1 → 0 ≤ K →
      ∀ (pre : (k : ℕ) → Config k (fun v => Fin (n v)) → ℂ)
        (k : ℕ), 0 < k → pre k ≠ 0 → ‖WithLp.toLp 2 (pre k)‖ ≤ 1 →
      symProj (copyPerm ((v : V ⊕ Bool) → Fin (n v)) k) *ᵥ pre k = pre k →
      ∀ (ellC ellR : IrrepLabel (Equiv.Perm (Fin k))) (Sent ε : ℝ),
      let e := augmentedReplicaConfigurationEquiv q d k
      labelProj (subsystemPerm k ι₀ {some none}) ellC *ᵥ (pre k ∘ e) = pre k ∘ e →
      labelProj (subsystemPerm k ι₀ {none}) ellR *ᵥ (pre k ∘ e) = pre k ∘ e →
      2 * (k : ℝ) * Sent - ε ≤ Real.log ellC.dim + Real.log ellR.dim →
      let entropyGap := fun j g =>
        ManyBody.regionEntropy Ωt (Q j g) +
          ManyBody.regionEntropy Ωt (Q j g ∪ Y j g)ᶜ -
          ManyBody.regionEntropy Ωt (Y j g)
      let gaps := (Finset.univ :
        Finset (terminalFamily S.K S.m S.M Horizon × Fin S.K)).image
          (fun j => entropyGap j.fst j.snd)
      let gmax := (insert (0 : ℝ) gaps).max' (Finset.insert_nonempty _ _)
      let r := Real.log ((k : ℝ) + 1) + c * Real.log ((k : ℝ) + 2) + a * ε
      let b := ((k : ℝ) + 2) ^ (-Cf) / 2
      let lower := fun (Nsq μ : ℝ)
          (T : MeanTree (terminalFamily S.K S.m S.M Horizon)) =>
        0 < Nsq ∧ 0 ≤ (μ - e₀) / gap ∧
          ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
            let rate := fun g => 2 * Sent +
              (1 - τ) * (∑ j, T.weight j * entropyGap j g) -
                τ * (2 * Real.log (d : ℝ)) -
                (3 + 1 / a) * Real.binEntropy τ - 25 * K * a
            (1 / 2) * (∑ g,
              (a * (k : ℝ) * (rate g - (μ - e₀) / gap / τ *
                max 0 (2 * Sent + gmax)) -
                (2 * |r| + |Real.log b| + Real.log 2 + Real.log (3 / 2)))) ≤
              -Real.log Nsq
      ∀ (s : Fin Horizon) (p : ℝ),
        let Dfill := S.actualFillData hm hM s.val
        let Dcharge := S.actualChargeData hm hM s.val
        let Tfill := (Dfill.tree (Set.projIcc (0 : ℝ) 1 zero_le_one p)).map
          (fillTerminalIndex S.K S.m S.M Horizon s)
        let Tcharge := (Dcharge.tree (Set.projIcc (0 : ℝ) 1 zero_le_one p)).map
          (chargeTerminalIndex S.K S.m S.M Horizon s)
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dfill.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dfill.rootPath n (a / 2) k p) (pre k))
            ((S.fillScanRound hm hM s.val n E a pre).meanEnergy k p) Tfill) ∧
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dcharge.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dcharge.rootPath n (a / 2) k p) (pre k))
            ((S.chargeScanRound hm hM s.val n E a pre).meanEnergy k p) Tcharge) := by
  classical
  obtain ⟨c, Cf, hc, hCf, hlower⟩ :=
    exists_replicaMetric_symProj_bandProduct_sharp_lower_norm
      (fun v : V => Fin (q v)) (Fin d) (Fin d) (div_pos ha zero_lt_two)
  refine ⟨c, Cf, hc, hCf, ?_⟩
  intro S hm hM Horizon H E hE Ωt e₀ gap hΩt hgap hgap_pos β ι₀ n σ Q Y
    K rMom hmoment har haone hK pre k hk hpre hprenorm hsym ellC ellR Sent ε e
    hC hR hlabel entropyGap gaps gmax r b lower s p Dfill Dcharge Tfill Tcharge
  let : DecidableEq (Config k ι₀) := Fintype.decidablePiFintype
  obtain ⟨hdisj, hnest, hfar⟩ := terminalPartition_geometry S Horizon
  obtain ⟨N, ZO, hZO, hSymm, hZOZO, ⟨hfNorm, hfVec, hfVNorm⟩, ⟨hcNorm, hcVec, hcVNorm⟩⟩ :=
    scan_root_compressed_bandProduct S hm hM Horizon a ha k (pre k) hsym
      Q (fun j g => (Q j g ∪ Y j g)ᶜ) Y (fun _ _ => rfl) hfar (fun _ _ => rfl) s p
  obtain ⟨hξ, hξnorm, hsymO⟩ :=
    augmented_prevector_pullback q d k (pre k) hpre hprenorm hsym hSymm
  have hsmall : 20 * (a / 2) = 10 * a := by ring
  have htwo : 2 * (a / 2) = a := by ring
  have hvariance : 50 * K * (a / 2) = 25 * K * a := by ring
  have hhalf : 2 * (1 / 4 : ℝ) = 1 / 2 := by norm_num
  have hest (T : MeanTree (terminalFamily S.K S.m S.M Horizon)) :=
    hlower k N hk H Ωt.ofLp e₀ gap
      hgap hΩt hgap_pos ZO hZO hZOZO (terminalFamily S.K S.m S.M Horizon) S.K Q Y hdisj hnest
      K rMom hmoment (hsmall.symm ▸ har) (hsmall.symm ▸ haone) hK T ellC ellR Sent ε (1 / 4)
      hlabel (by norm_num) (WithLp.toLp 2 (pre k ∘ e)) hξ hξnorm hsymO hC hR
  obtain ⟨hfwne, hfvnorm, hfδ, hfrate⟩ := hest Tfill
  obtain ⟨hcwne, hcvnorm, hcδ, hcrate⟩ := hest Tcharge
  refine ⟨⟨hfVNorm.trans hfvnorm, ?_⟩, ⟨hcVNorm.trans hcvnorm, ?_⟩⟩
  · rw [hfNorm, fillScanRound_meanEnergy_eq S hm hM s.val E a pre H hE k p]
    dsimp only [lower]
    rw [hfVec]
    refine ⟨sq_pos_of_pos (norm_pos_iff.mpr hfwne), hfδ, fun τ hτ hτhalf => ?_⟩
    simpa only [htwo, hvariance, hhalf, Fintype.card_fin, ← two_mul,
      r, b, entropyGap, gaps, gmax] using! hfrate τ hτ hτhalf
  · rw [hcNorm, chargeScanRound_meanEnergy_eq S hm hM s.val E a pre H hE k p]
    dsimp only [lower]
    rw [hcVec]
    refine ⟨sq_pos_of_pos (norm_pos_iff.mpr hcwne), hcδ, fun τ hτ hτhalf => ?_⟩
    simpa only [htwo, hvariance, hhalf, Fintype.card_fin, ← two_mul,
      r, b, entropyGap, gaps, gmax] using! hcrate τ hτ hτhalf

open Classical in
/-- The sharp lower comparison for the replica prevectors of `Ωt` with labels `ell k`, at every fill
and charge round and every parameter `p`, with one remainder that tends to zero. The coefficient
`Kmom` of the moments is explicit. -/
theorem exists_scan_suppliedPrevector_sharp_lower
    {V I ι : Type} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I] [Fintype ι]
    {q : V → ℕ} {d : ℕ} [∀ v, NeZero (q v)] [NeZero d]
    (S : CollarScan V I)
    (hm : 0 < S.m) (hM : 0 < S.M)
    (H : Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ)
        (E : EnergyTerms (V ⊕ Bool) (augmentedDims q fun _ => d) ι)
        (hE : ∑ i, E.term i = augmentOperator q (fun _ => d) H)
    (Ωt : EuclideanSpace ℂ (∀ v : V, Fin (q v))) (e₀ gap : ℝ) (hΩt : ‖Ωt‖ = 1)
    (hgap : (H - (e₀ : ℂ) • 1 -
      (gap : ℂ) • (1 - vecMulVec Ωt.ofLp (star Ωt.ofLp))).PosSemidef)
    (hgap_pos : 0 < gap)
    (a Kmom rMom : ℝ) (ha : 0 < a) (har : 10 * a ≤ rMom)
    (haone : 10 * a ≤ 1) (hK : 0 ≤ Kmom)
    (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))) (Sent : ℝ)
    (hpre : ∀ k : ℕ, 0 < k →
      let β := fun v : V => Fin (q v)
      let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
        globalReplicaCopiesEquiv β (Fin d) (Fin d) k)
      ξ ≠ 0 ∧ ‖ξ‖ ≤ 1)
    (hdim : Asymptotics.IsLittleO atTop
      (fun k : ℕ => Real.log (ell k).dim - (k : ℝ) * Sent)
      (fun k : ℕ => (k : ℝ)))
    (hmom : ∀ (s : ℕ) (hist : History S.K S.m S.M s) (g : Fin S.K),
      (s ≤ S.n * S.m → ∀ Q ∈ statusMarginalRegions S.depth (S.state hist g),
        ∀ u : ℝ, |u| ≤ rMom →
          Real.log (Entropy.surprisalMoment
            (ManyBody.regionState_isHermitian Q Ωt).eigenvalues u) ≤
            u * ManyBody.regionEntropy Ωt Q + Kmom * u ^ 2) ∧
      (s + 1 ≤ S.n * S.m →
        ∀ Q ∈ statusMarginalRegions S.depth (S.oldChargeState hist g),
          ∀ u : ℝ, |u| ≤ rMom →
            Real.log (Entropy.surprisalMoment
              (ManyBody.regionState_isHermitian Q Ωt).eigenvalues u) ≤
              u * ManyBody.regionEntropy Ωt Q + Kmom * u ^ 2)) :
    let n := augmentedDims q (fun _ => d)
    let pre : (k : ℕ) → Config k (fun v => Fin (n v)) → ℂ := fun k =>
      replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
    let σ := terminalPartition S (S.n * S.m)
    let Q := fun j g => receiving (σ j g) false
    let Y := fun j g => middle (σ j g)
    let entropyGap := fun j g =>
      ManyBody.regionEntropy Ωt (Q j g) +
        ManyBody.regionEntropy Ωt (Q j g ∪ Y j g)ᶜ -
        ManyBody.regionEntropy Ωt (Y j g)
    let gaps := (Finset.univ :
      Finset (terminalFamily S.K S.m S.M (S.n * S.m) × Fin S.K)).image
        (fun j => entropyGap j.fst j.snd)
    let gmax := (insert (0 : ℝ) gaps).max' (Finset.insert_nonempty _ _)
    ∃ c Cf : ℝ, 0 ≤ c ∧ 0 ≤ Cf ∧
      Tendsto (sharpLowerRemainder a c Cf ell Sent) atTop (𝓝 0) ∧
      ∀ k : ℕ, 0 < k → ∀ (s : Fin (S.n * S.m)) (p : ℝ),
        let lower := fun (Nsq μ : ℝ)
            (T : MeanTree (terminalFamily S.K S.m S.M (S.n * S.m))) =>
          0 < Nsq ∧ 0 ≤ (μ - e₀) / gap ∧
            ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
              let rate := fun g => 2 * Sent +
                (1 - τ) * (∑ j, T.weight j * entropyGap j g) -
                  τ * (2 * Real.log (d : ℝ)) -
                  (3 + 1 / a) * Real.binEntropy τ - 25 * Kmom * a
              (a / 2) * (∑ g,
                (rate g - (μ - e₀) / gap / τ * max 0 (2 * Sent + gmax) -
                  sharpLowerRemainder a c Cf ell Sent k)) ≤
                -Real.log Nsq / (k : ℝ)
        let Dfill := S.actualFillData hm hM s.val
        let Dcharge := S.actualChargeData hm hM s.val
        let Tfill := (Dfill.tree (Set.projIcc (0 : ℝ) 1 zero_le_one p)).map
          (fillTerminalIndex S.K S.m S.M (S.n * S.m) s)
        let Tcharge := (Dcharge.tree (Set.projIcc (0 : ℝ) 1 zero_le_one p)).map
          (chargeTerminalIndex S.K S.m S.M (S.n * S.m) s)
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dfill.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dfill.rootPath n (a / 2) k p) (pre k))
            ((S.fillScanRound hm hM s.val n E a pre).meanEnergy k p) Tfill) ∧
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dcharge.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dcharge.rootPath n (a / 2) k p) (pre k))
            ((S.chargeScanRound hm hM s.val n E a pre).meanEnergy k p) Tcharge) := by
  classical
  intro n pre σ Q Y entropyGap gaps gmax
  obtain ⟨c, Cf, hc, hCf, hlower⟩ :=
    exists_scan_sharp_lower_norm (V := V) (I := I) (ι := ι) (q := q) (d := d) a ha
  refine ⟨c, Cf, hc, hCf,
    tendsto_sharpLowerRemainder_of_label_dimension ell Sent hdim a c Cf, ?_⟩
  obtain ⟨_, _, hfar⟩ := terminalPartition_geometry S (S.n * S.m)
  have hmomStatus := terminalPartition_statusMarginalMoments S Ωt Kmom rMom hmom
  have hmomQ : ∀ j g (b : Fin 3) (u : ℝ), |u| ≤ rMom →
      let U := ManyBody.regionalPhysicalRegion (Q j g) (Y j g) b
      Real.log (Entropy.surprisalMoment
        (ManyBody.regionState_posSemidef U Ωt).isHermitian.eigenvalues u) ≤
          u * ManyBody.regionEntropy Ωt U + Kmom * u ^ 2 := by
    intro j g b u hu U
    have hmem : U ∈ statusMarginalRegions S.depth (σ j g) := by
      fin_cases b
      · simp [U, ManyBody.regionalPhysicalRegion, statusMarginalRegions, Q]
      · simp [U, ManyBody.regionalPhysicalRegion, statusMarginalRegions, Y]
      · change (Q j g ∪ Y j g)ᶜ ∈ statusMarginalRegions S.depth (σ j g)
        rw [← hfar]
        simp [statusMarginalRegions, σ]
    exact hmomStatus j g U hmem u hu
  intro k hk s p lower Dfill Dcharge Tfill Tcharge
  obtain ⟨hprenonzero, hprenorm, hsym, hC, hR⟩ :=
    suppliedPrevector_augmented_properties q d k Ωt (ell k) (hpre k hk)
  obtain ⟨⟨hfnorm, hfpos, hfδ, hf⟩, ⟨hcnorm, hcpos, hcδ, hcharge⟩⟩ :=
    hlower S hm hM (S.n * S.m) H E hE Ωt e₀ gap hΩt hgap hgap_pos
      Kmom rMom hmomQ har haone hK pre k hk hprenonzero hprenorm hsym
      (ell k) (ell k) Sent (labelDimensionDefect ell Sent k) hC hR
      (labelDimensionDefect_label_bound ell Sent k).right s p
  refine ⟨⟨hfnorm, hfpos, hfδ, ?_⟩, ⟨hcnorm, hcpos, hcδ, ?_⟩⟩
  · intro τ hτ hτhalf
    simpa only [sharpLowerRemainder] using
      sharp_lower_rate_of_finite_copy ha hk _ (hf τ hτ hτhalf)
  · intro τ hτ hτhalf
    simpa only [sharpLowerRemainder] using
      sharp_lower_rate_of_finite_copy ha hk _ (hcharge τ hτ hτhalf)

end LGT.SiteDimensions

end
