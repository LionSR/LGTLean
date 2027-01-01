/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.SiteDimensions.SharpLowerPrevector
import TNLean.PEPS.AreaLaw.CollarEntropy.NormComparisons.ActualSharpUpper

/-!
# The sharp upper estimate for sites of different dimensions

Let `Ωt` be a unit vector on sites with dimensions `q v`, with the bound
`log E e^{u K_U} ≤ u S_U + Kmom u²`, `|u| ≤ r`, of the moments of the surprisal for the regions of
all statuses of a collar scan, and let `6 a ≤ min(r, 1)`. Then the squared norm `Nsq` of the
filtered vector of a round satisfies, for all large numbers `k` of copies,

`- log Nsq / k ≤ 2 log d - log z + (a / 2) ∑_g G'_g + 6 K Kmom a² - (K / 2) log z + remainder`,

where `G'_g` is the mean over the terminal partitions of `S(U_g) + S(U_g ∪ Y_g) - S(Y_g)` with `U_g`
the near region outside the target, `z` the weight of the typical set `E` of `d` configurations of
the target, and `K` the number of bands (`eventually_scan_suppliedPrevector_sharp_upper`). No energy
occurs, and the dimensions enter only through `Kmom` and `r`.

The statement and proof are those of TNLean for one dimension at all sites
(`TNLean/PEPS/AreaLaw/CollarEntropy/NormComparisons/ActualSharpUpper.lean`), whose second theorem,
on the choice of the labels, is not generalized here. The file belongs in TNLean. The estimate is
that of OpenAI, *A two-dimensional area law from a global spectral gap*, `07-comparators.tex`,
`comparator:sharp-upper`, as cited there.
-/

noncomputable section

open Matrix TensorPower PermutationRepresentation Filter
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator Topology symmDiff
open ManyBody (ambientDepth)
open TNLean.PEPS.AreaLaw.Scan TNLean.PEPS.AreaLaw.Scan.CollarScan

namespace LGT.SiteDimensions

open ActualTerminals

open Classical in
/-- **The sharp upper estimate** for the replica prevectors of `Ωt` with labels `ell k`, at every
fill and charge round and every parameter `p`, for all large `k`. The bound of the moments, with
coefficient `Kmom` for `|u| ≤ r`, and the lower bound of the overlap with the Bell vector are
hypotheses. -/
theorem eventually_scan_suppliedPrevector_sharp_upper
    {I : Type} [Fintype I] [LinearOrder I]
    {Λ T : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ} [∀ v, NeZero (q v)] (hT : T.Nonempty)
    (S : CollarScan ↥Λ I)
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val)
    (hm : 0 < S.m) (hM : 0 < S.M)
    (a Kmom r : ℝ) (ha : 0 < a) (har : 6 * a ≤ r) (ha1 : 6 * a ≤ 1)
    (L : ℕ) (hL : 8 * S.K * S.m ≤ L)
    (Ωt : EuclideanSpace ℂ (∀ v : ↥Λ, Fin (q v))) (hΩt : ‖Ωt‖ = 1)
    (E : Finset (ManyBody.RegionConfig (fun v : ↥Λ ↦ Fin (q v))
      (S.A.filter fun x ↦ x.val ∈ T)))
    (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)))
    (hmom : ∀ (s : ℕ) (hist : History S.K S.m S.M s) (g : Fin S.K),
      (s ≤ S.n * S.m → ∀ Q ∈ statusMarginalRegions S.depth (S.state hist g),
        ∀ u : ℝ, |u| ≤ r →
          Real.log (Entropy.surprisalMoment
            (ManyBody.regionState_isHermitian Q Ωt).eigenvalues u) ≤
            u * ManyBody.regionEntropy Ωt Q + Kmom * u ^ 2) ∧
      (s + 1 ≤ S.n * S.m →
        ∀ Q ∈ statusMarginalRegions S.depth (S.oldChargeState hist g),
          ∀ u : ℝ, |u| ≤ r →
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
    let n := augmentedDims q (fun _ ↦ d)
    let pre : (k : ℕ) → Config k (fun v ↦ Fin (n v)) → ℂ := fun k ↦
      replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
    let ψ : ManyBody.ComplConfig β X × Fin E.card → ℂ := fun x ↦
      compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.snd, x.fst)
    (∀ᶠ k : ℕ in atTop,
      (2 * (((k + 1) ^ (E.card ^ 2) : ℕ) : ℝ))⁻¹ ≤
        ‖WithLp.toLp 2
          (((1 : Matrix (Fin k → ManyBody.ComplConfig β X)
            (Fin k → ManyBody.ComplConfig β X) ℂ) ⊗ₖ
            labelProj (copyPerm (Fin E.card) k) (ell k)) *ᵥ
            (fun x : (Fin k → ManyBody.ComplConfig β X) ×
              (Fin k → Fin E.card) ↦ ∏ i, ψ (x.fst i, x.snd i)))‖ ^ 2) →
    ∃ c : ℝ, 0 ≤ c ∧
      Tendsto (Real.bellOverlapRemainder d c S.K) atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (s : ℕ) (hs : s + 1 ≤ S.n * S.m) (p : ℝ),
        let σ := terminalPartition S (S.n * S.m)
        let gpost := fun j g ↦
          ManyBody.regionEntropy Ωt (positiveNear S.depth (σ j g)) +
            ManyBody.regionEntropy Ωt (positiveNearMiddle S.depth (σ j g)) -
              ManyBody.regionEntropy Ωt (middle (σ j g))
        let p₀ := Set.projIcc (0 : ℝ) 1 zero_le_one p
        let bound := fun (tree : MeanTree (terminalFamily S.K S.m S.M (S.n * S.m))) ↦
          2 * Real.log (d : ℝ) - Real.log z +
            (a / 2) * (∑ g, ∑ j, tree.weight j * gpost j g) +
              6 * (S.K : ℝ) * Kmom * a ^ 2 - (S.K : ℝ) / 2 * Real.log z +
                Real.bellOverlapRemainder d c S.K k
        let step : Fin (S.n * S.m) := ⟨s, Nat.lt_of_succ_le hs⟩
        let Nfill := Matrix.Transport.filteredNormSq
          ((S.actualFillData hm hM s).rootPath n (a / 2) k p) (pre k)
        let Ncharge := Matrix.Transport.filteredNormSq
          ((S.actualChargeData hm hM s).rootPath n (a / 2) k p) (pre k)
        (0 < Nfill ∧ -Real.log Nfill / (k : ℝ) ≤
          bound (((S.actualFillData hm hM s).tree p₀).map
            (fillTerminalIndex S.K S.m S.M (S.n * S.m) step))) ∧
        (0 < Ncharge ∧ -Real.log Ncharge / (k : ℝ) ≤
          bound (((S.actualChargeData hm hM s).tree p₀).map
            (chargeTerminalIndex S.K S.m S.M (S.n * S.m) step))) := by
  classical
  intro X β ΩX z hz d n pre ψ hmass
  obtain ⟨_, hUYeq, hnest, hUY, hXY, hregions⟩ :=
    actualTerminal_positiveDepth_geometry hT S hdepth L hL
  have hzQ :
      0 < (ManyBody.regionState_posSemidef X Ωt).isHermitian.spectralRestrictionMass E :=
    hz
  have hd : 0 < d := Finset.card_pos.mpr
    (Finset.ne_empty_iff_nonempty.mp fun hE ↦ by
      simp [hE, Matrix.IsHermitian.spectralRestrictionMass] at hzQ)
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let σ := terminalPartition S (S.n * S.m)
  let U := fun j g ↦ positiveNear S.depth (σ j g)
  let Y := fun j g ↦ middle (σ j g)
  have hmomStatus := terminalPartition_statusMarginalMoments S Ωt Kmom r hmom
  have hmomQ : ∀ j g (Q : Finset ↥Λ),
      Q = U j g ∨ Q = U j g ∪ Y j g ∨ Q = Y j g →
      ∀ u : ℝ, |u| ≤ r →
        Real.log (Entropy.surprisalMoment
          (ManyBody.regionState_posSemidef Q Ωt).isHermitian.eigenvalues u) ≤
          u * vonNeumannEntropy (ManyBody.regionState Ωt Q)
            (ManyBody.regionState_posSemidef Q Ωt).isHermitian + Kmom * u ^ 2 := by
    intro j g Q hQ u hu
    have hmem : Q ∈ statusMarginalRegions S.depth (σ j g) := by
      simp only [statusMarginalRegions, Finset.mem_insert, Finset.mem_singleton]
      rcases hQ with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hUYeq j g))))
      · exact Or.inr (Or.inr (Or.inl rfl))
    exact hmomStatus j g Q hmem u hu
  have hgeneric := ManyBody.eventually_suppliedReplicaPrevector_sharp_upper β
  specialize hgeneric Ωt X E hΩt hzQ (a := a) (K := Kmom) (r := r) ha har ha1 ell
  obtain ⟨c, hc, hlim, hu⟩ := hgeneric hmass
  have hcoef : 2 * (1 / 4 : ℝ) * a = a / 2 := by ring
  have hquad : 24 * (1 / 4 : ℝ) * (S.K : ℝ) * Kmom * a ^ 2 =
      6 * (S.K : ℝ) * Kmom * a ^ 2 := by ring
  have hmasscoef : 2 * (1 / 4 : ℝ) * (S.K : ℝ) = (S.K : ℝ) / 2 := by ring
  have hunion (j : terminalFamily S.K S.m S.M (S.n * S.m)) (g : Fin S.K) :
      ManyBody.regionEntropy Ωt (U j g ∪ Y j g) =
        ManyBody.regionEntropy Ωt (positiveNearMiddle S.depth (σ j g)) :=
    congrArg (ManyBody.regionEntropy Ωt) (hUYeq j g)
  refine ⟨c, hc, hlim S.K, hu.mono fun k hk s hs p ↦ ?_⟩
  intro σ' gpost p₀ bound step Nfill Ncharge
  obtain ⟨N, ZO, hZO, _, hZOZO, ⟨hfNorm, _, _⟩, ⟨hcNorm, _, _⟩⟩ :=
    scan_root_compressed_bandProduct (q := q) (d := d) S hm hM (S.n * S.m) a ha k (pre k)
      (symProj_mulVec_augmentedReplicaPrevector q d k Ωt (ell k))
      (fun j g ↦ X ∪ U j g) (fun j g ↦ (X ∪ (U j g ∪ Y j g))ᶜ) (fun j g ↦ Y j g \ X)
      (fun j g ↦ (hregions j g).left)
      (fun j g ↦ (hregions j g).right.right.trans (by rw [hUYeq]))
      (fun j g ↦ (Finset.sdiff_eq_self_of_disjoint
        (Finset.disjoint_union_right.mp (hXY j g)).right.symm).symm)
      step p
  have hpre : pre k ∘ augmentedReplicaConfigurationEquiv q d k =
      replicaPrevector Ωt d k (ell k) ∘ globalReplicaCopiesEquiv β (Fin d) (Fin d) k :=
    augmentedReplicaPrevector_comp_equiv q d k Ωt (ell k)
  have htree (tree : MeanTree (terminalFamily S.K S.m S.M (S.n * S.m))) :=
    hk N ZO hZO hZOZO S.K U Y
      (fun j g ↦ (Finset.disjoint_union_right.mp (hXY j g)).left)
      (fun j g ↦ (Finset.disjoint_union_right.mp (hXY j g)).right)
      hUY hnest hmomQ tree (1 / 4) (by norm_num)
  have hbound (tree : MeanTree (terminalFamily S.K S.m S.M (S.n * S.m))) :
      2 * Real.log (d : ℝ) - Real.log z +
        2 * (1 / 4 : ℝ) * a * (∑ g, ∑ j, tree.weight j *
          (ManyBody.regionEntropy Ωt (U j g) + ManyBody.regionEntropy Ωt (U j g ∪ Y j g) -
            ManyBody.regionEntropy Ωt (Y j g))) +
        24 * (1 / 4 : ℝ) * S.K * Kmom * a ^ 2 - 2 * (1 / 4 : ℝ) * S.K * Real.log z +
          Real.bellOverlapRemainder d c S.K k = bound tree := by
    simp only [hcoef, hquad, hmasscoef, gpost, bound, hunion, d, U, Y, σ, σ']
  dsimp only [Nfill, Ncharge]
  rw [hfNorm, hcNorm]
  dsimp only
  rw [hpre]
  obtain ⟨hfpos, hfle⟩ := htree _
  obtain ⟨hcpos, hcle⟩ := htree _
  exact ⟨⟨hfpos, hfle.trans_eq (hbound _)⟩, ⟨hcpos, hcle.trans_eq (hbound _)⟩⟩

end LGT.SiteDimensions

end
