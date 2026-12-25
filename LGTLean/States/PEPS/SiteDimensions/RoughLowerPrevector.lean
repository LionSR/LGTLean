/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Batteries.Tactic.OpenPrivate
import LGTLean.States.PEPS.SiteDimensions.AugmentedCoordinates
import LGTLean.States.PEPS.SiteDimensions.ScanRounds
import TNLean.PEPS.AreaLaw.CollarEntropy.NormComparisons.ActualRoughLowerPrevector

/-!
# The rough lower comparison for sites of different dimensions

Let `H` be a matrix on sites with dimensions `q v`, with a gap `gap` above a state `Ωt`:
`H - e₀ - gap (1 - |Ωt⟩⟨Ωt|) ≥ 0`. The filtered vector of a fill or a charge round of a collar scan,
started from the replica prevector of `Ωt`, has a squared norm `Nsq` with

`(W / 4) (4 s - 6 (τ log d + h(τ) / a) - 3 (δ / τ) max(0, 2 s)) - remainder ≤ - log Nsq / k`,

where `W = a K` is the total weight, `s` the entropy per copy of the auxiliary labels,
`δ = (μ - e₀) / gap` the excess of the mean energy `μ` in units of the gap, `0 < τ ≤ 1/2`, `h` the
binary entropy, and the remainder tends to zero with the number `k` of copies.

* `fillScanRound_meanEnergy_eq`, `chargeScanRound_meanEnergy_eq`: the mean
  energy of a round is the expectation of the replica mean of `H`.
* `scan_root_compressed_bandProduct`: the root of a round, compressed to the symmetric
  subspace.
* `exists_scan_rough_lower_norm_of_weight`, `exists_scan_rough_lower_norm`:
  the comparison for a finite number of copies.
* `exists_scan_suppliedPrevector_rough_lower_of_weight`,
  `exists_scan_suppliedPrevector_rough_lower`: the comparison for the replica prevectors
  of one state.

The gap of `H` is a hypothesis. The energy `E` has its own labels `ι`, different from the labels `I`
of the constraints of the scan, and enters only through the hypothesis `∑ i, E.term i = H ⊗ 1`;
neither the supports of its terms nor a bound of the dimensions is used.

The statements and proofs are those of TNLean for one dimension at all sites and the truncated
terms of a finite-range interaction
(`TNLean/PEPS/AreaLaw/CollarEntropy/NormComparisons/ActualRoughLowerPrevector.lean`). The file
belongs in TNLean, in place of it. The comparison is that of OpenAI, *A two-dimensional area law
from a global spectral gap*, `07-comparators.tex` and `08-scanner.tex`, as cited there.
-/

noncomputable section

open Matrix TensorPower TensorPower.ReplicaTransport PermutationRepresentation Filter
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator Topology
open TNLean.PEPS.AreaLaw.Scan TNLean.PEPS.AreaLaw.Scan.CollarScan

open private rough_lower_rate_of_finite_copy from
  TNLean.PEPS.AreaLaw.CollarEntropy.NormComparisons.ActualRoughLowerPrevector

namespace LGT.SiteDimensions

open ActualTerminals

local instance siteLowerConfigDecidableEq
    {V : Type} [Fintype V] [DecidableEq V] (q : V → ℕ) (d k : ℕ) :
    DecidableEq (Config k
      (addedSiteSpace (addedSiteSpace (fun v : V => Fin (q v)) (Fin d)) (Fin d))) :=
  Fintype.decidablePiFintype

section MeanEnergy

variable {V I ι : Type} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I] [Fintype ι]
  {q : V → ℕ} {d : ℕ} [∀ v, NeZero (q v)] [NeZero d]
  (S : CollarScan V I) (hm : 0 < S.m) (hM : 0 < S.M) (s : ℕ)
  (E : EnergyTerms (V ⊕ Bool) (augmentedDims q fun _ => d) ι) (a : ℝ)
  (pre : (k : ℕ) → Config k (fun v => Fin (augmentedDims q (fun _ => d) v)) → ℂ)
  (H : Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ)
  (hE : ∑ i, E.term i = augmentOperator q (fun _ => d) H)

include hE in
omit [DecidableEq V] [NeZero d] [∀ v, NeZero (q v)] in
/-- The energy on `k` copies is the mean over the copies of the sum of the terms. -/
theorem replicaEnergy_eq_copyMean (k : ℕ) :
    E.replicaEnergy k = copyMean (augmentedDims q fun _ => d) k
      (augmentOperator q (fun _ => d) H) := by
  rw [← hE]
  simp only [EnergyTerms.replicaEnergy, copyMean, siteOp_sum, Finset.smul_sum]
  rw [Finset.sum_comm]

include hE in
/-- The mean energy of a fill round is the expectation of the replica mean of `H` in the filtered
vector, in the original coordinates. -/
theorem fillScanRound_meanEnergy_eq (k : ℕ) (p : ℝ) :
    (S.fillScanRound hm hM s (augmentedDims q fun _ => d) E a pre).meanEnergy k p =
      let vO := Matrix.Transport.filteredVector ((S.actualFillData hm hM s).rootPath
        (augmentedDims q fun _ => d) (a / 2) k p) (pre k) ∘
          augmentedReplicaConfigurationEquiv q d k
      (star vO ⬝ᵥ (Matrix.globalReplicaMeanHamiltonian (fun v : V => Fin (q v)) (Fin d) (Fin d)
        H k *ᵥ vO)).re := by
  dsimp only [CollarScan.fillScanRound, transportScanRound]
  rw [replicaEnergy_eq_copyMean E H hE k]
  exact congrArg Complex.re
    (star_dotProduct_copyMean_augmentOperator q d k H _)

include hE in
/-- The mean energy of a charge round is the expectation of the replica mean of `H` in the filtered
vector, in the original coordinates. -/
theorem chargeScanRound_meanEnergy_eq (k : ℕ) (p : ℝ) :
    (S.chargeScanRound hm hM s (augmentedDims q fun _ => d) E a pre).meanEnergy k p =
      let vO := Matrix.Transport.filteredVector ((S.actualChargeData hm hM s).rootPath
        (augmentedDims q fun _ => d) (a / 2) k p) (pre k) ∘
          augmentedReplicaConfigurationEquiv q d k
      (star vO ⬝ᵥ (Matrix.globalReplicaMeanHamiltonian (fun v : V => Fin (q v)) (Fin d) (Fin d)
        H k *ᵥ vO)).re := by
  dsimp only [CollarScan.chargeScanRound, transportScanRound]
  rw [replicaEnergy_eq_copyMean E H hE k]
  exact congrArg Complex.re
    (star_dotProduct_copyMean_augmentOperator q d k H _)

end MeanEnergy

/-- The replica prevector of the augmented system, in the original coordinates. -/
theorem augmentedReplicaPrevector_comp_equiv
    {V : Type} [Fintype V] [DecidableEq V] (q : V → ℕ) (d k : ℕ)
    (Ω : (∀ v : V, Fin (q v)) → ℂ) (ell : IrrepLabel (Equiv.Perm (Fin k))) :
    (replicaPrevector Ω d k ell ∘ augmentedSumReplicaCopiesEquiv q d k) ∘
        augmentedReplicaConfigurationEquiv q d k =
      replicaPrevector Ω d k ell ∘
        globalReplicaCopiesEquiv (fun v : V => Fin (q v)) (Fin d) (Fin d) k := by
  simp only [augmentedSumReplicaCopiesEquiv, Equiv.coe_trans,
    Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

open Classical in
/-- If the replica prevector is nonzero and has norm at most one, the same holds in the coordinates
of the scan; it is symmetric under the permutations of the copies, and each auxiliary factor has the
label `ell`. -/
theorem suppliedPrevector_augmented_properties
    {V : Type} [Fintype V] [DecidableEq V] (q : V → ℕ) (d k : ℕ)
    (Ωt : EuclideanSpace ℂ (∀ v : V, Fin (q v)))
    (ell : IrrepLabel (Equiv.Perm (Fin k)))
    (hpre :
      let β := fun v : V => Fin (q v)
      let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k ell ∘
        globalReplicaCopiesEquiv β (Fin d) (Fin d) k)
      ξ ≠ 0 ∧ ‖ξ‖ ≤ 1) :
    let β := fun v : V => Fin (q v)
    let n := augmentedDims q (fun _ => d)
    let pre : Config k (fun v => Fin (n v)) → ℂ :=
      replicaPrevector Ωt d k ell ∘ augmentedSumReplicaCopiesEquiv q d k
    let e := augmentedReplicaConfigurationEquiv q d k
    let ι₀ := addedSiteSpace (addedSiteSpace β (Fin d)) (Fin d)
    pre ≠ 0 ∧ ‖WithLp.toLp 2 pre‖ ≤ 1 ∧
      symProj (copyPerm ((v : V ⊕ Bool) → Fin (n v)) k) *ᵥ pre = pre ∧
      labelProj (subsystemPerm k ι₀ {some none}) ell *ᵥ (pre ∘ e) = pre ∘ e ∧
      labelProj (subsystemPerm k ι₀ {none}) ell *ᵥ (pre ∘ e) = pre ∘ e := by
  classical
  intro β n pre e ι₀
  have hpreEq : pre ∘ e = replicaPrevector Ωt d k ell ∘
      globalReplicaCopiesEquiv β (Fin d) (Fin d) k :=
    augmentedReplicaPrevector_comp_equiv q d k Ωt ell
  have haux := labelProj_globalReplicaCopiesEquiv_auxiliary β (Fin d) (Fin d) k ell ell
  have hfixed := replicaPrevector_auxiliary_label_fixed Ωt d k ell
  refine ⟨(augmentedReplicaPrevector_ne_zero_iff_global q d k Ωt ell).mpr hpre.left,
    (norm_augmentedReplicaPrevector_eq_global q d k Ωt ell).trans_le hpre.right,
    symProj_mulVec_augmentedReplicaPrevector q d k Ωt ell, ?_, ?_⟩
  · rw [hpreEq, ← haux.left]
    simpa only [Matrix.submatrix_mulVec_equiv, Function.comp_assoc,
      Equiv.self_comp_symm, Function.comp_id] using
      congrArg (fun v => v ∘ globalReplicaCopiesEquiv β (Fin d) (Fin d) k) hfixed.left
  · rw [hpreEq, ← haux.right]
    simpa only [Matrix.submatrix_mulVec_equiv, Function.comp_assoc,
      Equiv.self_comp_symm, Function.comp_id] using
      congrArg (fun v => v ∘ globalReplicaCopiesEquiv β (Fin d) (Fin d) k) hfixed.right

open Classical in
/-- A nonzero vector of norm at most one that is symmetric under the permutations of the copies has
the same properties in the original coordinates. -/
theorem augmented_prevector_pullback
    {V : Type} [Fintype V] [DecidableEq V] (q : V → ℕ) (d k : ℕ)
    (pre : Config k (fun v => Fin (augmentedDims q (fun _ => d) v)) → ℂ)
    (hpre : pre ≠ 0) (hprenorm : ‖WithLp.toLp 2 pre‖ ≤ 1)
    (hsym : symProj (copyPerm ((v : V ⊕ Bool) →
      Fin (augmentedDims q (fun _ => d) v)) k) *ᵥ pre = pre)
    (hSymm :
      symProj (copyPerm ((o : Option (Option V)) →
        addedSiteSpace (addedSiteSpace (fun v : V => Fin (q v)) (Fin d)) (Fin d) o) k) =
      (symProj (copyPerm ((v : V ⊕ Bool) →
        Fin (augmentedDims q (fun _ => d) v)) k)).submatrix
        (augmentedReplicaConfigurationEquiv q d k)
        (augmentedReplicaConfigurationEquiv q d k)) :
    let β := fun v : V => Fin (q v)
    let ι₀ := addedSiteSpace (addedSiteSpace β (Fin d)) (Fin d)
    let e := augmentedReplicaConfigurationEquiv q d k
    let ξ : EuclideanSpace ℂ (Config k ι₀) := WithLp.toLp 2 (pre ∘ e)
    ξ ≠ 0 ∧ ‖ξ‖ ≤ 1 ∧ symProj (copyPerm ((o : Option (Option V)) → ι₀ o) k) *ᵥ ξ = ξ := by
  classical
  intro β ι₀ e ξ
  refine ⟨?_, ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm).norm_map
      (WithLp.toLp 2 pre)).trans_le hprenorm, ?_⟩
  · intro hzero
    apply hpre
    funext x
    change pre x = 0
    have hx : pre (e (e.symm x)) = 0 :=
      congrArg (fun v : EuclideanSpace ℂ (Config k ι₀) => v (e.symm x)) hzero
    simpa only [Equiv.apply_symm_apply] using hx
  · change symProj (copyPerm ((o : Option (Option V)) → ι₀ o) k) *ᵥ (pre ∘ e) = pre ∘ e
    rw [show symProj (copyPerm ((o : Option (Option V)) → ι₀ o) k) =
      (symProj (copyPerm ((v : V ⊕ Bool) →
        Fin (augmentedDims q (fun _ => d) v)) k)).submatrix e e from hSymm]
    simpa only [Matrix.submatrix_mulVec_equiv, Function.comp_assoc,
      Equiv.self_comp_symm, Function.comp_id] using
      congrArg (fun v : Config k (fun x =>
        Fin (augmentedDims q (fun _ => d) x)) → ℂ => v ∘ e) hsym

open Classical in
/-- The roots of the fill round and of the charge round, compressed to the symmetric subspace of `k`
copies with one isometry `ZO` for both, in the original coordinates. The regions `QP`, `QF` and `QY`
are those of the terminal partitions. -/
theorem scan_root_compressed_bandProduct
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]
    {q : V → ℕ} {d : ℕ} [∀ v, NeZero (q v)] [NeZero d]
    (S : CollarScan V I) (hm : 0 < S.m) (hM : 0 < S.M) (Horizon : ℕ)
    (a : ℝ) (ha : 0 < a) (k : ℕ)
    (pre : Config k (fun v => Fin (augmentedDims q (fun _ => d) v)) → ℂ)
    (hsym : symProj (copyPerm ((v : V ⊕ Bool) →
      Fin (augmentedDims q (fun _ => d) v)) k) *ᵥ pre = pre)
    (QP QF QY : terminalFamily S.K S.m S.M Horizon → Fin S.K → Finset V)
    (hQP : ∀ j g, receiving (terminalPartition S Horizon j g) false = QP j g)
    (hQF : ∀ j g, receiving (terminalPartition S Horizon j g) true = QF j g)
    (hQY : ∀ j g, middle (terminalPartition S Horizon j g) = QY j g)
    (s : Fin Horizon) (p : ℝ) :
    let β := fun v : V => Fin (q v)
    let ι₀ := addedSiteSpace (addedSiteSpace β (Fin d)) (Fin d)
    let n := augmentedDims q (fun _ => d)
    let e := augmentedReplicaConfigurationEquiv q d k
    let ξ : EuclideanSpace ℂ (Config k ι₀) := WithLp.toLp 2 (pre ∘ e)
    let metric := replicaMetric ι₀ (a / 2) k
    let A := fun j g =>
      ((metric (insert (some none) ((QP j g).image fun x => some (some x))))⁻¹ *
        (metric (insert none ((QF j g).image fun x => some (some x))))⁻¹ *
        metric ((QY j g).image fun x => some (some x))) ^ 2
    let p₀ := Set.projIcc (0 : ℝ) 1 zero_le_one p
    let Dfill := S.actualFillData hm hM s.val
    let Dcharge := S.actualChargeData hm hM s.val
    let Tfill := (Dfill.tree p₀).map (fillTerminalIndex S.K S.m S.M Horizon s)
    let Tcharge := (Dcharge.tree p₀).map (chargeTerminalIndex S.K S.m S.M Horizon s)
    ∃ (N : ℕ) (ZO : Matrix (Config k ι₀) (Fin N) ℂ),
      ZOᴴ * ZO = 1 ∧
      symProj (copyPerm ((o : Option (Option V)) → ι₀ o) k) =
        (symProj (copyPerm ((v : V ⊕ Bool) → Fin (n v)) k)).submatrix e e ∧
      ZO * ZOᴴ = symProj (copyPerm ((o : Option (Option V)) → ι₀ o) k) ∧
      let M := fun T : MeanTree (terminalFamily S.K S.m S.M Horizon) =>
        (List.ofFn fun g : Fin S.K => T.eval (fun j => ZOᴴ * A j g * ZO)).prod
      let w := fun T : MeanTree (terminalFamily S.K S.m S.M Horizon) =>
        toEuclideanLin ((M T) ^ (-(1 / 4 : ℝ))) (toEuclideanLin ZOᴴ ξ)
      let v := fun T : MeanTree (terminalFamily S.K S.m S.M Horizon) =>
        toEuclideanLin ZO ((‖w T‖⁻¹ : ℂ) • w T)
      (Transport.filteredNormSq (Dfill.rootPath n (a / 2) k p) pre = ‖w Tfill‖ ^ 2 ∧
        Transport.filteredVector (Dfill.rootPath n (a / 2) k p) pre ∘ e = (v Tfill).ofLp ∧
        ‖WithLp.toLp 2 (Transport.filteredVector (Dfill.rootPath n (a / 2) k p) pre)‖ =
          ‖v Tfill‖) ∧
      (Transport.filteredNormSq (Dcharge.rootPath n (a / 2) k p) pre = ‖w Tcharge‖ ^ 2 ∧
        Transport.filteredVector (Dcharge.rootPath n (a / 2) k p) pre ∘ e = (v Tcharge).ofLp ∧
        ‖WithLp.toLp 2 (Transport.filteredVector (Dcharge.rootPath n (a / 2) k p) pre)‖ =
          ‖v Tcharge‖) := by
  classical
  intro β ι₀ n e ξ metric A p₀ Dfill Dcharge Tfill Tcharge
  obtain ⟨N, ZS, hZS, hZSZS⟩ :=
    (isStarProjection_symProj
      (copyPerm ((v : V ⊕ Bool) → Fin (n v)) k)).exists_matrix_range_isometry
  let ZO := ZS.submatrix e (id : Fin N → Fin N)
  have hZO : ZOᴴ * ZO = 1 :=
    Matrix.IsIsometry.reindex ZS hZS e.symm (Equiv.refl (Fin N))
  have hSymm : symProj (copyPerm ((o : Option (Option V)) → ι₀ o) k) =
      (symProj (copyPerm ((v : V ⊕ Bool) → Fin (n v)) k)).submatrix e e := by
    simpa only [Matrix.reindex_apply, Equiv.symm_symm] using
      (symProj_of_intertwine e.symm
        (φ := copyPerm ((v : V ⊕ Bool) → Fin (n v)) k)
        (ψ := copyPerm ((o : Option (Option V)) → ι₀ o) k)
        (fun _ _ => funext fun _ => rfl))
  have hZOZO : ZO * ZOᴴ = symProj (copyPerm ((o : Option (Option V)) → ι₀ o) k) := by
    simpa only [ZO, Matrix.conjTranspose_submatrix, Equiv.coe_refl] using
      ((Matrix.submatrix_mul_equiv ZS ZSᴴ e (Equiv.refl (Fin N)) e).trans
        (congrArg (fun P : Matrix (Config k (fun v => Fin (n v)))
          (Config k (fun v => Fin (n v))) ℂ => P.submatrix e e) hZSZS)).trans hSymm.symm
  refine ⟨N, ZO, hZO, hSymm, hZOZO, ?_⟩
  intro M w v
  have hroot {Hist : Type} [DecidableEq Hist] {Choice : Hist → Type}
      [∀ hist, DecidableEq (Choice hist)]
      (D : TransportData (V ⊕ Bool) S.K Hist Choice)
      (hD : D.IsAdmissible) (hcomm : D.CrossBandCommute n (a / 2) k)
      (f : (Σ hist, Option (Choice hist)) → terminalFamily S.K S.m S.M Horizon)
      (hparts : ∀ j g, D.leafPart j g = augmentedPartition (terminalPartition S Horizon (f j) g)) :
      let T := (D.tree p₀).map f
      Transport.filteredNormSq (D.rootPath n (a / 2) k p) pre = ‖w T‖ ^ 2 ∧
        Transport.filteredVector (D.rootPath n (a / 2) k p) pre ∘ e = (v T).ofLp ∧
        ‖WithLp.toLp 2 (Transport.filteredVector (D.rootPath n (a / 2) k p) pre)‖ = ‖v T‖ := by
    intro T
    have hP (j : Σ hist, Option (Choice hist)) (g : Fin S.K) :
        (D.leafPart j g).P.image augmentedSiteEquiv.symm =
          insert (some none) ((QP (f j) g).image fun x => some (some x)) := by
      rw [hparts, augmentedPartition_eq_images]
      simp only [Finset.image_insert, Finset.image_image]
      change insert (some none)
        ((receiving (terminalPartition S Horizon (f j) g) false).image fun x => some (some x)) = _
      rw [hQP]
    have hF (j : Σ hist, Option (Choice hist)) (g : Fin S.K) :
        (D.leafPart j g).F.image augmentedSiteEquiv.symm =
          insert none ((QF (f j) g).image fun x => some (some x)) := by
      rw [hparts, augmentedPartition_eq_images]
      simp only [Finset.image_insert, Finset.image_image]
      change insert none
        ((receiving (terminalPartition S Horizon (f j) g) true).image fun x => some (some x)) = _
      rw [hQF]
    have hY (j : Σ hist, Option (Choice hist)) (g : Fin S.K) :
        (D.leafPart j g).Y.image augmentedSiteEquiv.symm =
          (QY (f j) g).image (fun x => some (some x)) := by
      rw [hparts, augmentedPartition_eq_images]
      simp only [Finset.image_image]
      change (middle (terminalPartition S Horizon (f j) g)).image (fun x => some (some x)) = _
      rw [hQY]
    obtain ⟨_, _, _, hrNorm, hrVec⟩ := rootPath_augmented_compressed_bandProduct q d D hD
      (div_pos ha zero_lt_two).le k N hcomm ZS hZS hZSZS pre hsym p
    have hnormEq : Transport.filteredNormSq (D.rootPath n (a / 2) k p) pre = ‖w T‖ ^ 2 := by
      simpa only [T, MeanTree.eval_map, Function.comp_def, hP, hF, hY, p₀, M, w, A, metric,
        ZO, ξ, e, toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp] using! hrNorm
    have hvecEq :
        Transport.filteredVector (D.rootPath n (a / 2) k p) pre ∘ e = (v T).ofLp := by
      have hv0 : Transport.filteredVector (D.rootPath n (a / 2) k p) pre =
          ZS *ᵥ ((‖w T‖⁻¹ : ℂ) • w T).ofLp := by
        simpa only [T, MeanTree.eval_map, Function.comp_def, hP, hF, hY, p₀, M, w, A, metric,
          ZO, ξ, e, toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp] using! hrVec
      rw [hv0]
      rfl
    have hvNorm :
        ‖WithLp.toLp 2 (Transport.filteredVector (D.rootPath n (a / 2) k p) pre)‖ = ‖v T‖ := by
      have hn := (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm).norm_map
        (WithLp.toLp 2 (Transport.filteredVector (D.rootPath n (a / 2) k p) pre))
      exact hn.symm.trans (by
        change ‖WithLp.toLp 2 (Transport.filteredVector (D.rootPath n (a / 2) k p) pre ∘ e)‖ = _
        rw [hvecEq, WithLp.toLp_ofLp])
    exact ⟨hnormEq, hvecEq, hvNorm⟩
  exact
    ⟨hroot Dfill (S.actualFillData_isAdmissible hm hM s.val)
      (S.fillTransportData_crossBandCommute
        (historyMeanTree S.K S.m S.M hm hM s.val) n (div_pos ha zero_lt_two).le k)
      (fillTerminalIndex S.K S.m S.M Horizon s)
      (fun j g => actualFillData_leafPart_terminalPartition S hm hM Horizon s j g),
    hroot Dcharge (S.actualChargeData_isAdmissible hm hM s.val)
      (S.chargeTransportData_crossBandCommute
        (historyMeanTree S.K S.m S.M hm hM s.val)
        (fun _ => chargeChoiceTree S.K S.M hM) n (div_pos ha zero_lt_two).le k)
      (chargeTerminalIndex S.K S.m S.M Horizon s)
      (fun j g => actualChargeData_leafPart_terminalPartition S hm hM Horizon s j g)⟩

open Classical in
/-- **The rough lower comparison** for `k` copies and total weight `W = a K`, with `a ≤ 1/2`. The
matrix `H` has a gap above `Ωt` by hypothesis, and `E` is any family of terms with sum `H ⊗ 1`. -/
theorem exists_scan_rough_lower_norm_of_weight
    {V I ι : Type} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I] [Fintype ι]
    {q : V → ℕ} {d : ℕ} [∀ v, NeZero (q v)] [NeZero d] (Kband : ℕ)
    (a : ℝ) (ha : 0 < a) (haSmall : a ≤ 1 / 2) :
    ∃ c Cf : ℝ, 0 ≤ c ∧ 0 ≤ Cf ∧
      ∀ (S : CollarScan V I), S.K = Kband →
      ∀ (hm : 0 < S.m) (hM : 0 < S.M) (Horizon : ℕ)
        (H : Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ)
        (E : EnergyTerms (V ⊕ Bool) (augmentedDims q fun _ => d) ι)
        (_ : ∑ i, E.term i = augmentOperator q (fun _ => d) H)
        (Ωt : EuclideanSpace ℂ (∀ v : V, Fin (q v))) (e₀ gap : ℝ),
      ‖Ωt‖ = 1 →
      (H - (e₀ : ℂ) • 1 -
        (gap : ℂ) • (1 - vecMulVec Ωt.ofLp (star Ωt.ofLp))).PosSemidef →
      0 < gap →
      let W := a * (Kband : ℝ)
      let n := augmentedDims q (fun _ => d)
      ∀ (pre : (k : ℕ) → Config k (fun v => Fin (n v)) → ℂ)
        (k : ℕ), 0 < k → pre k ≠ 0 → ‖WithLp.toLp 2 (pre k)‖ ≤ 1 →
      symProj (copyPerm ((v : V ⊕ Bool) → Fin (n v)) k) *ᵥ pre k = pre k →
      ∀ (ell : IrrepLabel (Equiv.Perm (Fin k))) (Sent ε : ℝ),
      let β := fun v : V => Fin (q v)
      let ι₀ := addedSiteSpace (addedSiteSpace β (Fin d)) (Fin d)
      let e := augmentedReplicaConfigurationEquiv q d k
      labelProj (subsystemPerm k ι₀ {some none}) ell *ᵥ (pre k ∘ e) = pre k ∘ e →
      labelProj (subsystemPerm k ι₀ {none}) ell *ᵥ (pre k ∘ e) = pre k ∘ e →
      2 * (k : ℝ) * Sent - ε ≤ Real.log ell.dim + Real.log ell.dim →
      let r := Real.log ((k : ℝ) + 1) + c * Real.log ((k : ℝ) + 2) + a * ε
      let remainder := ((Kband : ℝ) / 2 * (2 * |r| + Cf * Real.log ((k : ℝ) + 2) +
        2 * Real.log 2 + Real.log (3 / 2))) / (k : ℝ)
      let lower := fun (Nsq μ : ℝ) =>
        0 < Nsq ∧ 0 ≤ (μ - e₀) / gap ∧
          ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
            (W / 4) *
                (4 * Sent - 6 * (τ * Real.log (d : ℝ) + Real.binEntropy τ / a) -
                  3 * (((μ - e₀) / gap) / τ) * max 0 (2 * Sent)) - remainder ≤
                -Real.log Nsq / (k : ℝ)
      ∀ (s : Fin Horizon) (p : ℝ),
        let Dfill := S.actualFillData hm hM s.val
        let Dcharge := S.actualChargeData hm hM s.val
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dfill.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dfill.rootPath n (a / 2) k p) (pre k))
            ((S.fillScanRound hm hM s.val n E a pre).meanEnergy k p)) ∧
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dcharge.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dcharge.rootPath n (a / 2) k p) (pre k))
            ((S.chargeScanRound hm hM s.val n E a pre).meanEnergy k p)) := by
  classical
  obtain ⟨c, Cf, hc, hCf, hlower⟩ :=
    exists_replicaMetric_symProj_bandProduct_rough_lower_norm
      (fun v : V => Fin (q v)) (Fin d) (Fin d)
      (div_pos ha zero_lt_two) (by linarith only [haSmall])
  refine ⟨c, Cf, hc, hCf, ?_⟩
  intro S hSK hm hM Horizon H E hE Ωt e₀ gap hΩt hgap hgap_pos W n
    pre k hk hpre hprenorm hsym ell Sent ε β ι₀ e hC hR hlabel r remainder lower
    s p Dfill Dcharge
  subst Kband
  let σ := terminalPartition S Horizon
  let Q := fun j g => receiving (σ j g) false
  let Y := fun j g => middle (σ j g)
  obtain ⟨hdisj, hnest, hfar⟩ := terminalPartition_geometry S Horizon
  obtain ⟨N, ZO, hZO, hSymm, hZOZO, ⟨hfNorm, hfVec, hfVNorm⟩, ⟨hcNorm, hcVec, hcVNorm⟩⟩ :=
    scan_root_compressed_bandProduct S hm hM Horizon a ha k (pre k) hsym
      Q (fun j g => (Q j g ∪ Y j g)ᶜ) Y (fun _ _ => rfl) hfar (fun _ _ => rfl) s p
  obtain ⟨hξ, hξnorm, hsymO⟩ :=
    augmented_prevector_pullback q d k (pre k) hpre hprenorm hsym hSymm
  have hest (T : MeanTree (terminalFamily S.K S.m S.M Horizon)) :=
    hlower k N hk H Ωt.ofLp e₀ gap
      hgap hΩt hgap_pos ZO hZO hZOZO (terminalFamily S.K S.m S.M Horizon) S.K Q Y hdisj hnest
      T ell ell Sent ε (1 / 4 : ℝ) hlabel (by norm_num)
      (WithLp.toLp 2 (pre k ∘ e)) hξ hξnorm hsymO hC hR
  obtain ⟨hfwne, hfvnorm, hfδ, hfrate⟩ := hest _
  obtain ⟨hcwne, hcvnorm, hcδ, hcrate⟩ := hest _
  refine ⟨⟨hfVNorm.trans hfvnorm, ?_⟩, ⟨hcVNorm.trans hcvnorm, ?_⟩⟩
  · rw [hfNorm, fillScanRound_meanEnergy_eq S hm hM s.val E a pre H hE k p]
    dsimp only
    rw [hfVec]
    exact ⟨sq_pos_of_pos (norm_pos_iff.mpr hfwne), hfδ, fun τ hτ hτhalf =>
      rough_lower_rate_of_finite_copy ha haSmall hk hCf hfδ hτ hτhalf (hfrate τ hτ hτhalf)⟩
  · rw [hcNorm, chargeScanRound_meanEnergy_eq S hm hM s.val E a pre H hE k p]
    dsimp only
    rw [hcVec]
    exact ⟨sq_pos_of_pos (norm_pos_iff.mpr hcwne), hcδ, fun τ hτ hτhalf =>
      rough_lower_rate_of_finite_copy ha haSmall hk hCf hcδ hτ hτhalf (hcrate τ hτ hτhalf)⟩

open Classical in
/-- The rough lower comparison for `k` copies at total weight four. -/
theorem exists_scan_rough_lower_norm
    {V I ι : Type} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I] [Fintype ι]
    {q : V → ℕ} {d : ℕ} [∀ v, NeZero (q v)] [NeZero d] (Kband : ℕ) (hKband : 8 ≤ Kband) :
    ∃ c Cf : ℝ, 0 ≤ c ∧ 0 ≤ Cf ∧
      ∀ (S : CollarScan V I), S.K = Kband →
      ∀ (hm : 0 < S.m) (hM : 0 < S.M) (Horizon : ℕ)
        (H : Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ)
        (E : EnergyTerms (V ⊕ Bool) (augmentedDims q fun _ => d) ι)
        (_ : ∑ i, E.term i = augmentOperator q (fun _ => d) H)
        (Ωt : EuclideanSpace ℂ (∀ v : V, Fin (q v))) (e₀ gap : ℝ),
      ‖Ωt‖ = 1 →
      (H - (e₀ : ℂ) • 1 -
        (gap : ℂ) • (1 - vecMulVec Ωt.ofLp (star Ωt.ofLp))).PosSemidef →
      0 < gap →
      let a := 4 / (Kband : ℝ)
      let n := augmentedDims q (fun _ => d)
      ∀ (pre : (k : ℕ) → Config k (fun v => Fin (n v)) → ℂ)
        (k : ℕ), 0 < k → pre k ≠ 0 → ‖WithLp.toLp 2 (pre k)‖ ≤ 1 →
      symProj (copyPerm ((v : V ⊕ Bool) → Fin (n v)) k) *ᵥ pre k = pre k →
      ∀ (ell : IrrepLabel (Equiv.Perm (Fin k))) (Sent ε : ℝ),
      let β := fun v : V => Fin (q v)
      let ι₀ := addedSiteSpace (addedSiteSpace β (Fin d)) (Fin d)
      let e := augmentedReplicaConfigurationEquiv q d k
      labelProj (subsystemPerm k ι₀ {some none}) ell *ᵥ (pre k ∘ e) = pre k ∘ e →
      labelProj (subsystemPerm k ι₀ {none}) ell *ᵥ (pre k ∘ e) = pre k ∘ e →
      2 * (k : ℝ) * Sent - ε ≤ Real.log ell.dim + Real.log ell.dim →
      let r := Real.log ((k : ℝ) + 1) + c * Real.log ((k : ℝ) + 2) + a * ε
      let remainder := ((Kband : ℝ) / 2 * (2 * |r| + Cf * Real.log ((k : ℝ) + 2) +
        2 * Real.log 2 + Real.log (3 / 2))) / (k : ℝ)
      let lower := fun (Nsq μ : ℝ) =>
        0 < Nsq ∧ 0 ≤ (μ - e₀) / gap ∧
          ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
            4 * Sent - 6 * (τ * Real.log (d : ℝ) + Real.binEntropy τ / a) -
              3 * (((μ - e₀) / gap) / τ) * max 0 (2 * Sent) - remainder ≤
                -Real.log Nsq / (k : ℝ)
      ∀ (s : Fin Horizon) (p : ℝ),
        let Dfill := S.actualFillData hm hM s.val
        let Dcharge := S.actualChargeData hm hM s.val
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dfill.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dfill.rootPath n (a / 2) k p) (pre k))
            ((S.fillScanRound hm hM s.val n E a pre).meanEnergy k p)) ∧
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dcharge.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dcharge.rootPath n (a / 2) k p) (pre k))
            ((S.chargeScanRound hm hM s.val n E a pre).meanEnergy k p)) := by
  have hKpos : (0 : ℝ) < Kband := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 8) hKband)
  have ha : 0 < (4 : ℝ) / Kband := div_pos (by norm_num) hKpos
  have haSmall : (4 : ℝ) / Kband ≤ 1 / 2 := (div_le_iff₀ hKpos).mpr (by
    have hK8 : (8 : ℝ) ≤ Kband := by exact_mod_cast hKband
    linarith)
  simpa only [div_mul_cancel₀ (4 : ℝ) (ne_of_gt hKpos),
    div_self (by norm_num : (4 : ℝ) ≠ 0), _root_.one_mul] using
    exists_scan_rough_lower_norm_of_weight (V := V) (I := I) (ι := ι) (q := q) (d := d)
      Kband (4 / (Kband : ℝ)) ha haSmall

open Classical in
/-- The rough lower comparison for the replica prevectors of `Ωt` with labels `ell k`, at every
fill and charge round and every parameter `p`, with one remainder that tends to zero. -/
theorem exists_scan_suppliedPrevector_rough_lower_of_weight
    {V I ι : Type} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I] [Fintype ι]
    {q : V → ℕ} {d : ℕ} [∀ v, NeZero (q v)] [NeZero d] (Kband : ℕ)
    (a : ℝ) (ha : 0 < a) (haSmall : a ≤ 1 / 2) :
    ∃ c Cf : ℝ, 0 ≤ c ∧ 0 ≤ Cf ∧
      ∀ (S : CollarScan V I), S.K = Kband →
      ∀ (hm : 0 < S.m) (hM : 0 < S.M)
        (H : Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ)
        (E : EnergyTerms (V ⊕ Bool) (augmentedDims q fun _ => d) ι)
        (_ : ∑ i, E.term i = augmentOperator q (fun _ => d) H)
        (Ωt : EuclideanSpace ℂ (∀ v : V, Fin (q v))) (e₀ gap : ℝ),
      ‖Ωt‖ = 1 →
      (H - (e₀ : ℂ) • 1 -
        (gap : ℂ) • (1 - vecMulVec Ωt.ofLp (star Ωt.ofLp))).PosSemidef →
      0 < gap →
      ∀ (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))) (Sent : ℝ),
      (∀ k : ℕ, 0 < k →
        let β := fun v : V => Fin (q v)
        let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
          globalReplicaCopiesEquiv β (Fin d) (Fin d) k)
        ξ ≠ 0 ∧ ‖ξ‖ ≤ 1) →
      Asymptotics.IsLittleO atTop
        (fun k : ℕ => Real.log (ell k).dim - (k : ℝ) * Sent)
        (fun k : ℕ => (k : ℝ)) →
      let W := a * (Kband : ℝ)
      let n := augmentedDims q (fun _ => d)
      let pre : (k : ℕ) → Config k (fun v => Fin (n v)) → ℂ := fun k =>
        replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
      Tendsto (roughLowerRemainderAtWeight Kband a c Cf ell Sent) atTop (𝓝 0) ∧
      ∀ k : ℕ, 0 < k → ∀ (s : Fin (S.n * S.m)) (p : ℝ),
        let lower := fun (Nsq μ : ℝ) =>
          0 < Nsq ∧ 0 ≤ (μ - e₀) / gap ∧
            ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
              (W / 4) *
                  (4 * Sent - 6 * (τ * Real.log (d : ℝ) + Real.binEntropy τ / a) -
                    3 * (((μ - e₀) / gap) / τ) * max 0 (2 * Sent)) -
                  roughLowerRemainderAtWeight Kband a c Cf ell Sent k ≤
                    -Real.log Nsq / (k : ℝ)
        let Dfill := S.actualFillData hm hM s.val
        let Dcharge := S.actualChargeData hm hM s.val
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dfill.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dfill.rootPath n (a / 2) k p) (pre k))
            ((S.fillScanRound hm hM s.val n E a pre).meanEnergy k p)) ∧
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dcharge.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dcharge.rootPath n (a / 2) k p) (pre k))
            ((S.chargeScanRound hm hM s.val n E a pre).meanEnergy k p)) := by
  classical
  obtain ⟨c, Cf, hc, hCf, hlower⟩ :=
    exists_scan_rough_lower_norm_of_weight (V := V) (I := I) (ι := ι) (q := q) (d := d)
      Kband a ha haSmall
  refine ⟨c, Cf, hc, hCf, ?_⟩
  intro S hSK hm hM H E hE Ωt e₀ gap hΩt hgap hgap_pos ell Sent hpre hdim
    W n pre
  refine ⟨tendsto_roughLowerRemainderAtWeight_of_label_dimension ell Sent hdim Kband a c Cf, ?_⟩
  intro k hk s p lower Dfill Dcharge
  obtain ⟨hprenonzero, hprenorm, hsym, hC, hR⟩ :=
    suppliedPrevector_augmented_properties q d k Ωt (ell k) (hpre k hk)
  simpa only [roughLowerRemainderAtWeight] using!
    hlower S hSK hm hM (S.n * S.m) H E hE Ωt e₀ gap hΩt hgap hgap_pos
      pre k hk hprenonzero hprenorm hsym
      (ell k) Sent (labelDimensionDefect ell Sent k) hC hR
      (labelDimensionDefect_label_bound ell Sent k).right s p

open Classical in
/-- The rough lower comparison for the replica prevectors of `Ωt` at total weight four. The
constants `c` and `Cf` are chosen before the scan and the state. -/
theorem exists_scan_suppliedPrevector_rough_lower
    {V I ι : Type} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I] [Fintype ι]
    {q : V → ℕ} {d : ℕ} [∀ v, NeZero (q v)] [NeZero d] (Kband : ℕ) (hKband : 8 ≤ Kband) :
    ∃ c Cf : ℝ, 0 ≤ c ∧ 0 ≤ Cf ∧
      ∀ (S : CollarScan V I), S.K = Kband →
      ∀ (hm : 0 < S.m) (hM : 0 < S.M)
        (H : Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ)
        (E : EnergyTerms (V ⊕ Bool) (augmentedDims q fun _ => d) ι)
        (_ : ∑ i, E.term i = augmentOperator q (fun _ => d) H)
        (Ωt : EuclideanSpace ℂ (∀ v : V, Fin (q v))) (e₀ gap : ℝ),
      ‖Ωt‖ = 1 →
      (H - (e₀ : ℂ) • 1 -
        (gap : ℂ) • (1 - vecMulVec Ωt.ofLp (star Ωt.ofLp))).PosSemidef →
      0 < gap →
      ∀ (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))) (Sent : ℝ),
      (∀ k : ℕ, 0 < k →
        let β := fun v : V => Fin (q v)
        let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
          globalReplicaCopiesEquiv β (Fin d) (Fin d) k)
        ξ ≠ 0 ∧ ‖ξ‖ ≤ 1) →
      Asymptotics.IsLittleO atTop
        (fun k : ℕ => Real.log (ell k).dim - (k : ℝ) * Sent)
        (fun k : ℕ => (k : ℝ)) →
      let a := 4 / (Kband : ℝ)
      let _β := fun v : V => Fin (q v)
      let n := augmentedDims q (fun _ => d)
      let pre : (k : ℕ) → Config k (fun v => Fin (n v)) → ℂ := fun k =>
        replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
      Tendsto (roughLowerRemainder Kband c Cf ell Sent) atTop (𝓝 0) ∧
      ∀ k : ℕ, 0 < k → ∀ (s : Fin (S.n * S.m)) (p : ℝ),
        let lower := fun (Nsq μ : ℝ) =>
          0 < Nsq ∧ 0 ≤ (μ - e₀) / gap ∧
            ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
              4 * Sent - 6 * (τ * Real.log (d : ℝ) + Real.binEntropy τ / a) -
                3 * (((μ - e₀) / gap) / τ) * max 0 (2 * Sent) -
                  roughLowerRemainder Kband c Cf ell Sent k ≤
                    -Real.log Nsq / (k : ℝ)
        let Dfill := S.actualFillData hm hM s.val
        let Dcharge := S.actualChargeData hm hM s.val
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dfill.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dfill.rootPath n (a / 2) k p) (pre k))
            ((S.fillScanRound hm hM s.val n E a pre).meanEnergy k p)) ∧
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dcharge.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dcharge.rootPath n (a / 2) k p) (pre k))
            ((S.chargeScanRound hm hM s.val n E a pre).meanEnergy k p)) := by
  have hKpos : (0 : ℝ) < Kband := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 8) hKband)
  simpa only [roughLowerRemainder, roughLowerRemainderAtWeight,
    div_mul_cancel₀ (4 : ℝ) (ne_of_gt hKpos),
    div_self (by norm_num : (4 : ℝ) ≠ 0), _root_.one_mul] using!
    exists_scan_suppliedPrevector_rough_lower_of_weight
      (V := V) (I := I) (ι := ι) (q := q) (d := d) Kband (4 / (Kband : ℝ))
      (div_pos (by norm_num) hKpos)
      ((div_le_iff₀ hKpos).mpr (by
        have hK8 : (8 : ℝ) ≤ Kband := by exact_mod_cast hKband
        linarith))

end LGT.SiteDimensions

end
