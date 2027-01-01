/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.SiteDimensions.RoughLowerPrevector

/-!
# The low-defect mass of a charge round, for sites of different dimensions

Let `H` be a matrix on sites with dimensions `q v`, with a gap `g` above a unit vector `Ωt`:
`H - e₀ - g (1 - |Ωt⟩⟨Ωt|) ≥ 0`. If the mean energy per copy of the filtered vector of a charge
round is `μ`, the vector has weight at least `1 - (μ - e₀) / (g τ)` in the span of the vectors in
which at most the fraction `τ` of the copies differ from `Ωt`
(`one_sub_le_chargeScanRound_lowDefect`).

The gap, the symmetry under the permutations of the copies and the labels of the auxiliary sites are
hypotheses. The filtered vector has norm one by positive definiteness of the matrix at the
root of the mean tree and `Matrix.Transport.star_dotProduct_filteredVector`. The energy enters only through `∑ i, E.term i = H ⊗ 1`.

Together with `ScanRounds.lean` and the mean energies in `RoughLowerPrevector.lean`, this is the
content of `TNLean/PEPS/AreaLaw/Scanner/Rounds/ActualScanMeasures.lean` for sites of different
dimensions and energies with their own labels. The file belongs in TNLean. The estimate is that of
OpenAI, *A two-dimensional area law from a global spectral gap*, `07-comparators.tex`,
`comparator:defect-mass`, as cited there.
-/

noncomputable section

open Matrix TensorPower TensorPower.ReplicaTransport PermutationRepresentation
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
open TNLean.PEPS.AreaLaw.Scan TNLean.PEPS.AreaLaw.Scan.CollarScan

namespace LGT.SiteDimensions

open Classical in
/-- **The low-defect mass**: the filtered vector of a charge round has weight at least
`1 - (μ - e₀) / (g τ)` in the low-defect space of `Ωt` with cutoff `τ`, where `μ` is the mean energy
of the round. -/
theorem one_sub_le_chargeScanRound_lowDefect
    {V I ι : Type} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I] [Fintype ι]
    {q : V → ℕ} {d : ℕ} [∀ v, NeZero (q v)] [NeZero d]
    (S : CollarScan V I) (hm : 0 < S.m) (hM : 0 < S.M) (s : ℕ)
    (E : EnergyTerms (V ⊕ Bool) (augmentedDims q fun _ => d) ι)
    (H : Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ)
    (hE : ∑ i, E.term i = augmentOperator q (fun _ => d) H)
    (Ωt : EuclideanSpace ℂ (∀ v, Fin (q v))) (e₀ g : ℝ) (hΩt : ‖Ωt‖ = 1)
    (hgap : (H - (e₀ : ℂ) • 1 -
      (g : ℂ) • (1 - Matrix.vecMulVec Ωt.ofLp (star Ωt.ofLp))).PosSemidef)
    (hg : 0 < g) (a : ℝ) (ha : 0 ≤ a)
    (pre : (k : ℕ) → Config k (fun v => Fin (augmentedDims q (fun _ => d) v)) → ℂ)
    {k : ℕ} (hk : 0 < k) (hpre : pre k ≠ 0) (p : ℝ)
    (ellC ellR : IrrepLabel (Equiv.Perm (Fin k))) {τ : ℝ} (hτ : 0 < τ) :
    let β := fun v : V => Fin (q v)
    let ι₀ := addedSiteSpace (addedSiteSpace β (Fin d)) (Fin d)
    let n := augmentedDims q (fun _ => d)
    let v := Matrix.Transport.filteredVector
      ((S.actualChargeData hm hM s).rootPath n (a / 2) k p) (pre k)
    let vO : EuclideanSpace ℂ (Config k ι₀) :=
      WithLp.toLp 2 (v ∘ augmentedReplicaConfigurationEquiv q d k)
    symProj (copyPerm ((x : Option (Option V)) → ι₀ x) k) *ᵥ vO = vO.ofLp →
    labelProj (subsystemPerm k ι₀ {some none}) ellC *ᵥ vO = vO.ofLp →
    labelProj (subsystemPerm k ι₀ {none}) ellR *ᵥ vO = vO.ofLp →
    1 - ((S.chargeScanRound hm hM s n E a pre).meanEnergy k p - e₀) / g / τ ≤
      (star vO ⬝ᵥ
        (Matrix.globalReplicaLowDefectProjection β (Fin d) (Fin d) Ωt.ofLp
          k ellC ellR τ *ᵥ vO)).re := by
  classical
  intro β ι₀ n v vO hsym hC hR
  have hroot : ((S.actualChargeData hm hM s).rootPath n (a / 2) k p).PosDef :=
    Matrix.MeanTree.posDef_eval
      ((S.actualChargeData hm hM s).posDef_input
        (S.actualChargeData_isAdmissible hm hM s) (div_nonneg ha (by norm_num))
        (S.chargeTransportData_crossBandCommute _ _ n (div_nonneg ha (by norm_num)) k))
      ((S.actualChargeData hm hM s).tree (Set.projIcc (0 : ℝ) 1 zero_le_one p))
  have hsquare : ‖WithLp.toLp 2 v‖ ^ 2 = 1 :=
    (Matrix.re_star_dotProduct_self_eq_norm_sq _).symm.trans
      (congrArg Complex.re (Matrix.Transport.star_dotProduct_filteredVector hroot hpre))
  have hvO : ‖vO‖ = 1 :=
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (augmentedReplicaConfigurationEquiv q d k).symm).norm_map
        (WithLp.toLp 2 v)).trans
      ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hsquare.trans (one_pow 2).symm))
  rw [chargeScanRound_meanEnergy_eq S hm hM s E a pre H hE k p]
  exact Matrix.globalReplicaLowDefectProjection_gap_mass_ge β (Fin d) (Fin d)
    hgap hΩt hg hk ellC ellR hτ vO hvO hsym hC hR

end LGT.SiteDimensions

end
