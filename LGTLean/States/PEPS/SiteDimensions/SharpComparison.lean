/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.SiteDimensions.SharpUpper
import LGTLean.States.PEPS.SiteDimensions.StatusMoments
import TNLean.PEPS.AreaLaw.CollarEntropy.NormComparisons.ActualSharpComparison

/-!
# The sharp comparison for sites of different dimensions

The upper and the lower estimate of the norm of one filtered vector are subtracted. This bounds the
entropy of the auxiliary labels and the mean difference of the entropies before and after a charge,

`2 s + G - G' ≤ 2 (2 log d - log z) / W + τ G + 2 τ log d + (3 + 1 / a) h(τ) + 37 Kmom a`
`  - log z / a + (δ / τ) max(0, 2 s + G_max) + remainders`,

at every charge round of a collar scan and for all large numbers of copies.

* `suppliedTarget_charge_norm_bounds`: the rough lower, the sharp upper and the sharp lower estimate
  for the same prevectors, for a state with the moments `HasStatusMoments S Ωt g B`.
* `eventually_charge_suppliedPrevector_sharp_comparison`: the difference.

The dimensions `q v` enter only through the budget `B`. In TNLean the first theorem has the form
`B = C_B n D (log n)¹²` with a constant `C_B` that depends on the common dimension `q`; here `B` is
free, and for dimensions at most `q₀` and at most `μ` constraints near the target,
`hasStatusMoments_of_gapped` supplies `B = statusBudgetConstant q₀ μ C_r · n D (log n)¹²`. The gap
of the matrix `H` is a hypothesis. The energy has its own labels `ι`.

The proofs are those of TNLean for one dimension at all sites
(`TNLean/PEPS/AreaLaw/CollarEntropy/NormComparisons/ActualSharpComparison.lean`); its lemmas on
numbers, `sharp_comparison_subtraction` and `sharpSmallness_le_moment_radius`, are used as they are.
The file belongs in TNLean, in place of it. The comparison is that of OpenAI, *A two-dimensional
area law from a global spectral gap*, `08-scanner.tex`, as cited there.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

open Matrix TensorPower TensorPower.ReplicaTransport PermutationRepresentation Filter
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder Topology
open ManyBody (ambientDepth)
open TNLean.PEPS.AreaLaw.Scan TNLean.PEPS.AreaLaw.Scan.CollarScan

namespace LGT.SiteDimensions

open ActualTerminals

open Classical in
/-- **The three bounds of the norm at a charge round**, for the replica prevectors of one state `Ωt`
and a target `X`: the rough lower comparison if `a r₀² ≤ 1/2`, and the sharp upper and lower ones if
in addition `a √B ≤ min(c₀, 1) / 10`. The matrix `H` has the gap `g / 2` above `Ωt`, and `Ωt` has
the moments at every status with the budget `B`; both are hypotheses. The energy `Etot` is any
family of terms with sum `H ⊗ 1`. -/
theorem suppliedTarget_charge_norm_bounds
    {I ι : Type} [Fintype I] [LinearOrder I] [Fintype ι]
    {Λ T : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ} [∀ v, NeZero (q v)] (hT : T.Nonempty)
    (S : CollarScan ↥Λ I) (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val)
    (hm : 0 < S.m) (hM : 0 < S.M) (hK : 0 < S.K) (hr₀ : 1 ≤ S.r₀)
    (L : ℕ) (hL : 8 * S.K * S.m ≤ L)
    (H : Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ)
    (Ωt : EuclideanSpace ℂ (∀ v, Fin (q v))) (hΩt : ‖Ωt‖ = 1) {e g B : ℝ} (hg : 0 < g)
    (hgap : (H - (e : ℂ) • 1 -
      ((g / 2 : ℝ) : ℂ) • (1 - vecMulVec Ωt.ofLp (star Ωt.ofLp))).PosSemidef)
    (hB : 1 ≤ B) (hmom : HasStatusMoments S Ωt g B)
    (E : Finset (ManyBody.RegionConfig (fun v : ↥Λ ↦ Fin (q v))
      (S.A.filter fun x ↦ x.val ∈ T)))
    [NeZero E.card]
    (Etot : EnergyTerms (↥Λ ⊕ Bool) (augmentedDims q fun _ ↦ E.card) ι)
    (hE : ∑ i, Etot.term i = augmentOperator q (fun _ ↦ E.card) H) :
    let C₀ := 512 * Real.exp 1 * (2 / g)
    let c₀ := 1 / (32 * Real.sqrt (1 + 2 / g))
    let X := S.A.filter fun x ↦ x.val ∈ T
    let β := fun v : ↥Λ ↦ Fin (q v)
    let d := E.card
    let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (ManyBody.cutEquiv β X) Ωt
    let z := Matrix.IsHermitian.spectralRestrictionMass
      (posSemidef_vecMulVec_self_star ΩX).partialTraceRight.isHermitian E
    0 < z →
    let ψ : ManyBody.ComplConfig β X × Fin d → ℂ := fun x ↦
      compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
    let Sent := vonNeumannEntropy (Matrix.partialTraceLeft (Matrix.vecMulVec ψ
      (star ψ))) (Matrix.posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian
    ∀ ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)),
    (∀ k : ℕ, 0 < k →
      let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
        globalReplicaCopiesEquiv β (Fin d) (Fin d) k)
      ξ ≠ 0 ∧ ‖ξ‖ ≤ 1) →
    (∀ᶠ k : ℕ in atTop,
      (2 * (((k + 1) ^ (d ^ 2) : ℕ) : ℝ))⁻¹ ≤
        ‖WithLp.toLp 2
          (((1 : Matrix (Fin k → ManyBody.ComplConfig β X)
            (Fin k → ManyBody.ComplConfig β X) ℂ) ⊗ₖ
            labelProj (copyPerm (Fin d) k) (ell k)) *ᵥ
            (fun x : (Fin k → ManyBody.ComplConfig β X) ×
              (Fin k → Fin d) ↦ ∏ i, ψ (x.1 i, x.2 i)))‖ ^ 2) →
    Asymptotics.IsLittleO atTop
      (fun k : ℕ ↦ Real.log (ell k).dim - (k : ℝ) * Sent)
      (fun k : ℕ ↦ (k : ℝ)) →
    let dims := augmentedDims q (fun _ ↦ d)
    let pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ := fun k ↦
      replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
    let σ := terminalPartition S (S.n * S.m)
    let Q := fun j band ↦ receiving (σ j band) false
    let Y := fun j band ↦ middle (σ j band)
    let gpre := fun j band ↦ ManyBody.regionEntropy Ωt (Q j band) +
      ManyBody.regionEntropy Ωt (Q j band ∪ Y j band)ᶜ -
        ManyBody.regionEntropy Ωt (Y j band)
    let gpost := fun j band ↦
      ManyBody.regionEntropy Ωt (positiveNear S.depth (σ j band)) +
        ManyBody.regionEntropy Ωt (positiveNearMiddle S.depth (σ j band)) -
          ManyBody.regionEntropy Ωt (middle (σ j band))
    let gaps := (Finset.univ :
      Finset (terminalFamily S.K S.m S.M (S.n * S.m) × Fin S.K)).image
        (fun j ↦ gpre j.1 j.2)
    let gmax := (insert (0 : ℝ) gaps).max' (Finset.insert_nonempty _ _)
    ∀ W : ℝ, 1 ≤ W →
    let a := W / (S.K : ℝ)
    a * (S.r₀ : ℝ) ^ 2 ≤ 1 / 2 →
    (∃ cR CfR : ℝ, 0 ≤ cR ∧ 0 ≤ CfR ∧
      Tendsto (roughLowerRemainderAtWeight S.K a cR CfR ell Sent)
        atTop (𝓝 0) ∧
      ∀ k : ℕ, 0 < k → ∀ (s : Fin (S.n * S.m)) (p : ℝ),
        let D := S.actualChargeData hm hM s.val
        let Nsq := Transport.filteredNormSq (D.rootPath dims (a / 2) k p) (pre k)
        let μ := (S.chargeScanRound hm hM s.val dims Etot a pre).meanEnergy k p
        let defect := (μ - e) / (g / 2)
        ‖WithLp.toLp 2
          (Transport.filteredVector (D.rootPath dims (a / 2) k p) (pre k))‖ = 1 ∧
        0 < Nsq ∧ 0 ≤ defect ∧
        ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
          (W / 4) *
              (4 * Sent - 6 * (τ * Real.log (d : ℝ) + Real.binEntropy τ / a) -
                3 * (defect / τ) * max 0 (2 * Sent)) -
              roughLowerRemainderAtWeight S.K a cR CfR ell Sent k ≤
                -Real.log Nsq / (k : ℝ)) ∧
    (a * Real.sqrt B ≤ min c₀ 1 / 10 →
      ∃ cU cL CfL : ℝ, 0 ≤ cU ∧ 0 ≤ cL ∧ 0 ≤ CfL ∧
        Tendsto (Real.bellOverlapRemainder d cU S.K) atTop (𝓝 0) ∧
        Tendsto (sharpLowerRemainder a cL CfL ell Sent) atTop (𝓝 0) ∧
        ∀ᶠ k : ℕ in atTop, ∀ (s : Fin (S.n * S.m)) (p : ℝ),
          let D := S.actualChargeData hm hM s.val
          let tree := (D.tree (Set.projIcc (0 : ℝ) 1 zero_le_one p)).map
            (chargeTerminalIndex S.K S.m S.M (S.n * S.m) s)
          let Nsq := Transport.filteredNormSq (D.rootPath dims (a / 2) k p) (pre k)
          let μ :=
            (S.chargeScanRound hm hM s.val dims Etot a pre).meanEnergy k p
          let defect := (μ - e) / (g / 2)
          0 < Nsq ∧
          -Real.log Nsq / (k : ℝ) ≤
            2 * Real.log (d : ℝ) - Real.log z +
              (a / 2) * (∑ band, ∑ j, tree.weight j * gpost j band) +
                6 * (S.K : ℝ) * (C₀ * B) * a ^ 2 -
                  (S.K : ℝ) / 2 * Real.log z +
                    Real.bellOverlapRemainder d cU S.K k ∧
          ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
            let rate := fun band ↦ 2 * Sent +
              (1 - τ) * (∑ j, tree.weight j * gpre j band) -
                τ * (2 * Real.log (d : ℝ)) -
                (3 + 1 / a) * Real.binEntropy τ - 25 * (C₀ * B) * a
            (a / 2) * (∑ band,
              (rate band - defect / τ * max 0 (2 * Sent + gmax) -
                sharpLowerRemainder a cL CfL ell Sent k)) ≤
                  -Real.log Nsq / (k : ℝ)) := by
  intro C₀ c₀ X β d ΩX z hz ψ Sent ell
    hpre hmass hdim dims pre σ Q Y gpre gpost gaps gmax W hW a haradius
  have hC₀ : 0 < 512 * Real.exp 1 * (2 / g) := by positivity
  have hgap2 : 0 < g / 2 := half_pos hg
  have ha : 0 < a := div_pos (lt_of_lt_of_le zero_lt_one hW) (Nat.cast_pos.mpr hK)
  have haHalf : a ≤ 1 / 2 :=
    (le_mul_of_one_le_right ha.le (one_le_pow₀ (by exact_mod_cast hr₀))).trans haradius
  obtain ⟨cR, CfR, hcR, hCfR, hrough⟩ :=
    exists_scan_suppliedPrevector_rough_lower_of_weight
      (V := ↥Λ) (I := I) (ι := ι) (q := q) (d := d) S.K a ha haHalf
  obtain ⟨hlimR, hlowerR⟩ := hrough S rfl hm hM H Etot hE Ωt e (g / 2)
    hΩt hgap hgap2 ell Sent hpre hdim
  refine ⟨⟨cR, CfR, hcR, hCfR, hlimR, fun k hk s p ↦ ?_⟩, ?_⟩
  · simpa only [show a * (S.K : ℝ) = W from
      div_mul_cancel₀ W (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK))] using (hlowerR k hk s p).2
  · intro hsharp
    obtain ⟨har10, haone10⟩ := sharpSmallness_le_moment_radius hB hsharp
    obtain ⟨cU, hcU, hlimU, hupper⟩ :=
      eventually_scan_suppliedPrevector_sharp_upper hT S hdepth hm hM
        a (C₀ * B) (c₀ / Real.sqrt B) ha
        (by linarith only [har10, ha]) (by linarith only [haone10, ha])
        L hL Ωt hΩt E ell hmom hz hmass
    obtain ⟨cL, CfL, hcL, hCfL, hlimL, hlowerL⟩ :=
      exists_scan_suppliedPrevector_sharp_lower S hm hM H Etot hE Ωt e (g / 2)
        hΩt hgap hgap2 a (C₀ * B) (c₀ / Real.sqrt B) ha har10 haone10
        (mul_nonneg hC₀.le (zero_le_one.trans hB)) ell Sent hpre hdim hmom
    refine ⟨cU, cL, CfL, hcU, hcL, hCfL, hlimU, hlimL, ?_⟩
    filter_upwards [hupper, eventually_gt_atTop (0 : ℕ)] with k hu hk
    intro s p
    exact ⟨(hu s.val (Nat.succ_le_of_lt s.isLt) p).2.1,
      (hu s.val (Nat.succ_le_of_lt s.isLt) p).2.2, (hlowerL k hk s p).2.2.2.2⟩

open Classical in
/-- **The sharp comparison at a charge round**: the difference of the sharp upper and lower
estimates of one norm, for all large numbers `k` of copies. The gap of `H`, the bound of the moments
and the properties of the prevectors are hypotheses. The energy `Etot` is any family of terms with
sum `H ⊗ 1`. -/
theorem eventually_charge_suppliedPrevector_sharp_comparison
    {I ι : Type} [Fintype I] [LinearOrder I] [Fintype ι]
    {Λ T : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ} [∀ v, NeZero (q v)] (hT : T.Nonempty)
    (S : CollarScan ↥Λ I)
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val)
    (hm : 0 < S.m) (hM : 0 < S.M) (hKpos : 0 < S.K)
    (H : Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ)
    (L : ℕ) (hL : 8 * S.K * S.m ≤ L)
    (Ωt : EuclideanSpace ℂ (∀ v : ↥Λ, Fin (q v))) (e₀ gap : ℝ) (hΩt : ‖Ωt‖ = 1)
    (hgap : (H - (e₀ : ℂ) • 1 -
      (gap : ℂ) • (1 - vecMulVec Ωt.ofLp (star Ωt.ofLp))).PosSemidef)
    (hgap_pos : 0 < gap)
    (a Kmom rMom : ℝ) (ha : 0 < a) (har : 10 * a ≤ rMom)
    (haone : 10 * a ≤ 1) (hKmom : 0 ≤ Kmom)
    (E : Finset (ManyBody.RegionConfig (fun v : ↥Λ ↦ Fin (q v))
      (S.A.filter fun x ↦ x.val ∈ T)))
    [NeZero E.card]
    (Etot : EnergyTerms (↥Λ ⊕ Bool) (augmentedDims q fun _ ↦ E.card) ι)
    (hE : ∑ i, Etot.term i = augmentOperator q (fun _ ↦ E.card) H)
    (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)))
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
    let X := S.A.filter fun x ↦ x.val ∈ T
    let β := fun v : ↥Λ ↦ Fin (q v)
    let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (ManyBody.cutEquiv β X) Ωt
    let z := Matrix.IsHermitian.spectralRestrictionMass
      (posSemidef_vecMulVec_self_star ΩX).partialTraceRight.isHermitian E
    0 < z →
    let d := E.card
    let ψ : ManyBody.ComplConfig β X × Fin d → ℂ := fun x ↦
      compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
    let Sent := vonNeumannEntropy (Matrix.partialTraceLeft (Matrix.vecMulVec ψ (star ψ)))
      (Matrix.posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian
    (∀ k : ℕ, 0 < k →
      let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
        globalReplicaCopiesEquiv β (Fin d) (Fin d) k)
      ξ ≠ 0 ∧ ‖ξ‖ ≤ 1) →
    (∀ᶠ k : ℕ in atTop,
      (2 * (((k + 1) ^ (d ^ 2) : ℕ) : ℝ))⁻¹ ≤
        ‖WithLp.toLp 2
          (((1 : Matrix (Fin k → ManyBody.ComplConfig β X)
            (Fin k → ManyBody.ComplConfig β X) ℂ) ⊗ₖ
            labelProj (copyPerm (Fin d) k) (ell k)) *ᵥ
            (fun x : (Fin k → ManyBody.ComplConfig β X) ×
              (Fin k → Fin d) ↦ ∏ i, ψ (x.1 i, x.2 i)))‖ ^ 2) →
    Asymptotics.IsLittleO atTop
      (fun k : ℕ ↦ Real.log (ell k).dim - (k : ℝ) * Sent)
      (fun k : ℕ ↦ (k : ℝ)) →
    let dims := augmentedDims q (fun _ ↦ d)
    let pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ := fun k ↦
      replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
    let σ := terminalPartition S (S.n * S.m)
    let Q := fun j g ↦ receiving (σ j g) false
    let Y := fun j g ↦ middle (σ j g)
    let gpre := fun j g ↦
      ManyBody.regionEntropy Ωt (Q j g) +
        ManyBody.regionEntropy Ωt (Q j g ∪ Y j g)ᶜ -
        ManyBody.regionEntropy Ωt (Y j g)
    let gpost := fun j g ↦
      ManyBody.regionEntropy Ωt (positiveNear S.depth (σ j g)) +
        ManyBody.regionEntropy Ωt (positiveNearMiddle S.depth (σ j g)) -
        ManyBody.regionEntropy Ωt (middle (σ j g))
    let gaps := (Finset.univ :
      Finset (terminalFamily S.K S.m S.M (S.n * S.m) × Fin S.K)).image
        (fun j ↦ gpre j.1 j.2)
    let gmax := (insert (0 : ℝ) gaps).max' (Finset.insert_nonempty _ _)
    let W := a * (S.K : ℝ)
    ∃ cU cL Cf : ℝ, 0 ≤ cU ∧ 0 ≤ cL ∧ 0 ≤ Cf ∧
      Tendsto (Real.bellOverlapRemainder d cU S.K) atTop (𝓝 0) ∧
      Tendsto (sharpLowerRemainder a cL Cf ell Sent) atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (s : Fin (S.n * S.m)) (p : ℝ),
        let D := S.actualChargeData hm hM s.val
        let tree := (D.tree (Set.projIcc (0 : ℝ) 1 zero_le_one p)).map
          (chargeTerminalIndex S.K S.m S.M (S.n * S.m) s)
        let Gpre := (∑ g, ∑ j, tree.weight j * gpre j g) / (S.K : ℝ)
        let Gpost := (∑ g, ∑ j, tree.weight j * gpost j g) / (S.K : ℝ)
        let μ := (S.chargeScanRound hm hM s.val dims Etot a pre).meanEnergy k p
        let δ := (μ - e₀) / gap
        0 < Transport.filteredNormSq (D.rootPath dims (a / 2) k p) (pre k) ∧
          0 ≤ δ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
            2 * Sent + Gpre - Gpost ≤
              2 * (2 * Real.log (d : ℝ) - Real.log z) / W +
                τ * Gpre + 2 * τ * Real.log (d : ℝ) +
                (3 + 1 / a) * Real.binEntropy τ + 37 * Kmom * a - Real.log z / a +
                δ / τ * max 0 (2 * Sent + gmax) +
                2 * Real.bellOverlapRemainder d cU S.K k / W +
                  sharpLowerRemainder a cL Cf ell Sent k := by
  classical
  intro X β ΩX z hz d ψ Sent hpre hmass hdim dims pre σ Q Y gpre gpost gaps gmax W
  have har6 : 6 * a ≤ rMom := (show 6 * a ≤ 10 * a by linarith).trans har
  have haone6 : 6 * a ≤ 1 := (show 6 * a ≤ 10 * a by linarith).trans haone
  obtain ⟨cU, hcU, hlimU, hupper⟩ :=
    eventually_scan_suppliedPrevector_sharp_upper hT S hdepth hm hM
      a Kmom rMom ha har6 haone6 L hL Ωt hΩt E ell hmom hz hmass
  obtain ⟨cL, Cf, hcL, hCf, hlimL, hlower⟩ :=
    exists_scan_suppliedPrevector_sharp_lower S hm hM H Etot hE Ωt e₀ gap
      hΩt hgap hgap_pos a Kmom rMom ha har haone hKmom ell Sent hpre hdim hmom
  have hKr : (0 : ℝ) < S.K := Nat.cast_pos.mpr hKpos
  have hW : 0 < W := mul_pos ha hKr
  refine ⟨cU, cL, Cf, hcU, hcL, hCf, hlimU, hlimL, ?_⟩
  filter_upwards [hupper, eventually_gt_atTop 0] with k hupperK hk
  intro s p D tree Gpre Gpost μ δ
  have hs : s.val + 1 ≤ S.n * S.m := Nat.succ_le_of_lt s.isLt
  obtain ⟨hN, hU⟩ := (hupperK s.val hs p).2
  obtain ⟨_, _, hδ, hLower⟩ := (hlower k hk s p).2
  refine ⟨hN, hδ, ?_⟩
  intro τ hτ hτhalf
  have hpreSum : (∑ g, ∑ j, tree.weight j * gpre j g) = (S.K : ℝ) * Gpre :=
    (mul_div_cancel₀ _ hKr.ne').symm
  have hpostSum : (∑ g, ∑ j, tree.weight j * gpost j g) = (S.K : ℝ) * Gpost :=
    (mul_div_cancel₀ _ hKr.ne').symm
  let rate := -Real.log (Transport.filteredNormSq (D.rootPath dims (a / 2) k p) (pre k)) /
    (k : ℝ)
  let rU := Real.bellOverlapRemainder d cU S.K k
  let rL := sharpLowerRemainder a cL Cf ell Sent k
  have hupperRate : rate ≤ 2 * Real.log (d : ℝ) - Real.log z + W / 2 * Gpost +
      6 * W * Kmom * a - W / (2 * a) * Real.log z + rU := by
    have hcoeff : W / (2 * a) = (S.K : ℝ) / 2 := by
      dsimp only [W]
      field_simp [ha.ne']
    change rate ≤ 2 * Real.log (d : ℝ) - Real.log z +
      (a / 2) * (∑ g, ∑ j, tree.weight j * gpost j g) +
        6 * (S.K : ℝ) * Kmom * a ^ 2 - (S.K : ℝ) / 2 * Real.log z + rU at hU
    rw [hpostSum] at hU
    rw [hcoeff]
    convert hU using 1
    dsimp only [W]
    ring
  have hlowerRate : W / 2 *
      (2 * Sent + (1 - τ) * Gpre - 2 * τ * Real.log (d : ℝ) -
        (3 + 1 / a) * Real.binEntropy τ - 25 * Kmom * a -
          δ / τ * max 0 (2 * Sent + gmax)) - W / 2 * rL ≤ rate := by
    have hLowerτ := hLower τ hτ hτhalf
    change (a / 2) * (∑ g,
      (2 * Sent + (1 - τ) * (∑ j, tree.weight j * gpre j g) -
        τ * (2 * Real.log (d : ℝ)) - (3 + 1 / a) * Real.binEntropy τ -
          25 * Kmom * a - δ / τ * max 0 (2 * Sent + gmax) - rL)) ≤ rate at hLowerτ
    convert hLowerτ using 1
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hpreSum]
    dsimp only [W]
    ring
  have hcompare := sharp_comparison_subtraction ha hW hτ Sent Gpre Gpost
    (Real.log (d : ℝ)) (Real.log z) Kmom δ (max 0 (2 * Sent + gmax))
    rate rU (W / 2 * rL) hlowerRate hupperRate
  have hremainders : 2 * (rU + W / 2 * rL) / W = 2 * rU / W + rL := by
    field_simp [hW.ne']
  simpa only [hremainders, rU, rL, add_assoc] using hcompare

end LGT.SiteDimensions

end
