/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.SiteDimensions.RoughLowerPrevector
import TNLean.PEPS.AreaLaw.CollarEntropy.NormComparisons.ActualEndpointRoughBudget

/-!
# The rough upper estimate and the budget of a scan, for sites of different dimensions

Let `Ωt` be a unit vector on sites with dimensions `q v`, and let `Bsh` bound its entropy on the
sites of the scan with depth in `[1, j]`, for all `j ≤ L`. The squared norm `Nsq` of the filtered
vector of every fill and charge round of a collar scan satisfies, for all large numbers `k` of
copies,

`- log Nsq / k ≤ 2 log d - log z + a K (Bsh / z + 1 + 3 n D log q₀) + remainder`,

where `z` is the weight of the typical set of `d` configurations of the target, `K` the number of
bands, `n` the bound on the number of sites at one depth and `D` the width of the smallest shells.
The difference of `log Nsq / k` between the beginning and the end of the scan has the same bound.

* `log_card_regionConfig_le`: a region whose sites have at most `q₀` states has at most
  `q₀ ^ |B|` configurations.
* `eventually_scan_suppliedPrevector_rough_upper`: the estimate at every round.
* `eventually_scan_suppliedPrevector_endpoint_budget`: the bound of the difference.

The dimensions enter only through `q₀`, which has to bound `q v` on the truncation set of the scan,
that is for the sites of the domain with depth at most `L`. The regions of the scan are compared
with the sets of the sites of depth in `[1, j]`, and all of them lie in the truncation set. The
dimensions of the other sites are arbitrary. No energy occurs.

The statements and proofs are those of TNLean for one dimension at all sites
(`TNLean/PEPS/AreaLaw/CollarEntropy/NormComparisons/ActualEndpointRoughBudget.lean`), from which the
geometry of the terminal regions and the remainder are used as they are. The file belongs in TNLean,
in place of the two estimates there. They are those of OpenAI, *A two-dimensional area law from a
global spectral gap*, `07-comparators.tex` and `08-scanner.tex`, as cited there.
-/

noncomputable section

open Matrix TensorPower TensorPower.ReplicaTransport PermutationRepresentation Filter
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator Topology symmDiff
open ManyBody (ambientDilation planeDomainGraph ambientDepth)
open TNLean.PEPS.AreaLaw.Scan TNLean.PEPS.AreaLaw.Scan.CollarScan

namespace LGT.SiteDimensions

open ActualTerminals

/-- A region `B` whose sites have at most `q₀` states satisfies `log dim ≤ |B| log q₀`. -/
theorem log_card_regionConfig_le {V : Type*} [DecidableEq V] (q : V → ℕ) [∀ v, NeZero (q v)]
    (B : Finset V) (q₀ : ℕ) (hq : ∀ v ∈ B, q v ≤ q₀) :
    Real.log (Fintype.card (ManyBody.RegionConfig (fun v => Fin (q v)) B)) ≤
      (B.card : ℝ) * Real.log (q₀ : ℝ) := by
  have hcard : Fintype.card (ManyBody.RegionConfig (fun v => Fin (q v)) B) ≤ q₀ ^ B.card := by
    simp only [ManyBody.RegionConfig, Fintype.card_pi, Fintype.card_fin]
    exact (Finset.prod_le_pow_card _ _ q₀ fun v _ => hq v.val v.property).trans_eq
      (by rw [Finset.card_univ, Fintype.card_coe])
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hcard)

open Classical in
/-- **The rough upper estimate** for the replica prevectors of `Ωt` with labels `ell k`, at every
fill and charge round and every parameter `p`, for all large `k`. The constant `c` and the threshold
of `k` do not depend on the round. The bound `Bsh` of the entropies, the bound `q₀` of the
dimensions on the truncation set and the lower bound of the overlap with the Bell vector are
hypotheses. -/
theorem eventually_scan_suppliedPrevector_rough_upper
    {I : Type} [Fintype I] [LinearOrder I]
    {Λ T : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ} [∀ v, NeZero (q v)] (hT : T.Nonempty)
    (S : CollarScan ↥Λ I)
    (hgraph : S.graph = planeDomainGraph Λ)
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val)
    (hm : 0 < S.m) (hM : 0 < S.M)
    (a : ℝ) (ha : 0 < a)
    (hn : 0 < S.n) (hr : S.r₀ ≤ S.D)
    (hDpos : 1 ≤ S.D) (hD : 4 * S.D ≤ S.m)
    (L : ℕ) (hL : 8 * S.K * S.m ≤ L)
    (hrows : ∀ j : ℕ, 1 ≤ j → j ≤ L →
      (ambientDilation T j \ ambientDilation T (j - 1)).card ≤ S.n)
    (q₀ : ℕ) (hdim : ∀ v ∈ S.truncationSet L, q v ≤ q₀)
    (Ωt : EuclideanSpace ℂ (∀ v : ↥Λ, Fin (q v))) (hΩt : ‖Ωt‖ = 1)
    (E : Finset (ManyBody.RegionConfig (fun v : ↥Λ ↦ Fin (q v))
      (S.A.filter fun x ↦ x.val ∈ T)))
    (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))) (Bsh : ℝ)
    (hsh : ∀ j : Fin (L + 1),
      ManyBody.regionEntropy Ωt
        (positiveDepthPrefix S.A S.depth (j.val : ℤ)) ≤ Bsh) :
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
      ∀ᶠ k : ℕ in atTop, ∀ s : ℕ, s + 1 ≤ S.n * S.m → ∀ p : ℝ,
        let Nfill := Matrix.Transport.filteredNormSq
          ((S.actualFillData hm hM s).rootPath n (a / 2) k p) (pre k)
        let Ncharge := Matrix.Transport.filteredNormSq
          ((S.actualChargeData hm hM s).rootPath n (a / 2) k p) (pre k)
        let B := 2 * Real.log (d : ℝ) - Real.log z +
          (a * (S.K : ℝ)) * (Bsh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log (q₀ : ℝ))) +
            Real.bellOverlapRemainder d c S.K k
        (0 < Nfill ∧ -Real.log Nfill / (k : ℝ) ≤ B) ∧
        (0 < Ncharge ∧ -Real.log Ncharge / (k : ℝ) ≤ B) := by
  classical
  intro X β ΩX z hz d n pre ψ hmass
  obtain ⟨hdepthX, hUYeq, hnest, hUY, hXY, hregions⟩ :=
    actualTerminal_positiveDepth_geometry hT S hdepth L hL
  let regions := List.ofFn fun j : Fin (L + 1) ↦
    positiveDepthPrefix S.A S.depth (j.val : ℤ)
  have hnested : regions.Pairwise (fun D D' ↦ D ⊆ D' ∨ D' ⊆ D) :=
    List.pairwise_ofFn.mpr (fun {i j} hij ↦ Or.inl
      (positiveDepthPrefix_mono S.A S.depth (by exact_mod_cast (Nat.le_of_lt hij))))
  have hzQ :
      0 < (ManyBody.regionState_posSemidef X Ωt).isHermitian.spectralRestrictionMass E :=
    hz
  have hu :=
    ManyBody.eventually_suppliedReplicaPrevector_rough_upper
      (S := terminalFamily S.K S.m S.M (S.n * S.m)) β Ωt X E hΩt hzQ
  specialize hu regions
  have hdisjoint : ∀ D ∈ regions, Disjoint X D :=
    List.forall_mem_ofFn_iff.mpr fun j ↦ Finset.disjoint_left.mpr fun x hx hx' ↦
      (not_lt_of_ge (hdepthX x hx)) (Finset.mem_filter.mp hx').right.left
  specialize hu hnested hdisjoint ell (t := a / 2) (div_pos ha zero_lt_two)
  obtain ⟨c, hc, hu⟩ := hu (hmass.mono fun k hk ↦ by
    simpa only [Nat.cast_pow, one_div,
      TensorPower.norm_sq_labelProj_compressedTypicalSite_prod β X k Ωt E (ell k)] using! hk)
  have hd : 0 < d := Finset.card_pos.mpr
    (Finset.ne_empty_iff_nonempty.mp fun hE ↦ by
      simp [hE, Matrix.IsHermitian.spectralRestrictionMass] at hzQ)
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let σ := terminalPartition S (S.n * S.m)
  let U := fun j g ↦ positiveNear S.depth (σ j g)
  let Y := fun j g ↦ middle (σ j g)
  have hlogCard (B : Finset ↥Λ) (hBs : B ⊆ S.truncationSet L) (hB : B.card ≤ 3 * S.n * S.D) :
      1 + Real.log (Fintype.card (ManyBody.RegionConfig β B)) ≤
        1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log (q₀ : ℝ) := by
    refine add_le_add le_rfl ((log_card_regionConfig_le q B q₀ fun v hv => hdim v (hBs hv)).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg q₀)))
    exact_mod_cast hB
  have hpref : ∀ j g, ∃ Dnear ∈ regions, ∃ Dfar ∈ regions,
      Dnear ⊆ positiveNear S.depth (σ j g) ∧
      positiveNearMiddle S.depth (σ j g) ⊆ Dfar ∧
      (positiveNear S.depth (σ j g) ∆ Dnear).card ≤ 3 * S.n * S.D ∧
      (positiveNearMiddle S.depth (σ j g) ∆ Dfar).card ≤ 3 * S.n * S.D := fun
    | Sum.inl ⟨r, h⟩, g => by
      obtain ⟨hnear, hfar, _, _, hnearCard, hfarCard⟩ :=
        S.state_prefix_approximation_planeDomainGraph hT hgraph hdepth h g hn
          (Nat.le_of_lt_succ r.isLt) hr hDpos hD hL hrows
      have hmem := S.front_positiveDepthPrefix_mem_fixed_family hn hL g (h.fst g) r.val
        (Nat.le_of_lt_succ r.isLt)
      exact ⟨_, (List.mem_ofFn' _ _).mpr hmem.left, _, (List.mem_ofFn' _ _).mpr hmem.right,
        hnear, hfar, hnearCard, hfarCard⟩
    | Sum.inr ⟨r, h⟩, g => by
      obtain ⟨hnear, hfar, _, _, hnearCard, hfarCard⟩ :=
        S.oldChargeState_prefix_approximation_planeDomainGraph hT hgraph hdepth h g hn
          (Nat.succ_le_of_lt r.isLt) hr hDpos hD hL hrows
      have hmem := S.front_positiveDepthPrefix_mem_fixed_family hn hL g (h.fst g) (r.val + 1)
        (Nat.succ_le_of_lt r.isLt)
      exact ⟨_, (List.mem_ofFn' _ _).mpr hmem.left, _, (List.mem_ofFn' _ _).mpr hmem.right,
        hnear, hfar, hnearCard, hfarCard⟩
  have hmatch : ∀ j g (Q : Finset ↥Λ),
      Q = U j g ∨ Q = U j g ∪ Y j g →
      ∃ D ∈ regions, (D ⊆ Q ∨ Q ⊆ D) ∧
        1 + Real.log (Fintype.card (ManyBody.RegionConfig β (D ∆ Q))) ≤
          1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log (q₀ : ℝ) := fun j g Q hQ => by
    obtain ⟨Dnear, hDnear, Dfar, hDfar, hnear, hfar, hnearCard, hfarCard⟩ := hpref j g
    have hDs : ∀ D ∈ regions, D ⊆ S.truncationSet L := List.forall_mem_ofFn_iff.mpr fun j x hx =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).left,
        (Finset.mem_filter.mp hx).right.right.trans (by exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩
    have hsub : positiveNearMiddle S.depth (σ j g) ⊆ S.truncationSet L :=
      hfar.trans (hDs Dfar hDfar)
    have hUs : U j g ⊆ S.truncationSet L :=
      (Finset.subset_union_left.trans_eq (hUYeq j g)).trans hsub
    have hsymm : ∀ {P Q : Finset ↥Λ}, P ⊆ S.truncationSet L → Q ⊆ S.truncationSet L →
        P ∆ Q ⊆ S.truncationSet L := fun hP hQ =>
      symmDiff_le_sup.trans (Finset.union_subset hP hQ)
    rcases hQ with rfl | rfl
    · exact ⟨Dnear, hDnear, Or.inl hnear,
        hlogCard _ (hsymm (hDs Dnear hDnear) hUs)
          (by simpa only [U, symmDiff_comm] using hnearCard)⟩
    · exact ⟨Dfar, hDfar, Or.inr (by simpa only [hUYeq, U, Y, σ] using hfar),
        hlogCard _ (hsymm (hDs Dfar hDfar) ((hUYeq j g).trans_subset hsub))
          (by simpa only [hUYeq, symmDiff_comm, U, Y, σ] using hfarCard)⟩
  have hsh' : ∀ D ∈ regions, ManyBody.regionEntropy Ωt D ≤ Bsh :=
    List.forall_mem_ofFn_iff.mpr hsh
  have hcoef : 8 * (1 / 4 : ℝ) * (a / 2) * (S.K : ℝ) = a * (S.K : ℝ) := by ring
  refine ⟨c, hc, Real.tendsto_bellOverlapRemainder d c S.K, ?_⟩
  filter_upwards [hu] with k hk
  intro s hs p Nfill Ncharge B
  obtain ⟨N, ZO, hZO, _, hZOZO, ⟨hfNorm, _, _⟩, ⟨hcNorm, _, _⟩⟩ :=
    scan_root_compressed_bandProduct (q := q) (d := d) S hm hM (S.n * S.m) a ha k (pre k)
      (symProj_mulVec_augmentedReplicaPrevector q d k Ωt (ell k))
      (fun j g ↦ X ∪ U j g) (fun j g ↦ (X ∪ (U j g ∪ Y j g))ᶜ) (fun j g ↦ Y j g \ X)
      (fun j g ↦ (hregions j g).left)
      (fun j g ↦ (hregions j g).right.right.trans (by rw [hUYeq]))
      (fun j g ↦ (Finset.sdiff_eq_self_of_disjoint
        (Finset.disjoint_union_right.mp (hXY j g)).right.symm).symm)
      ⟨s, Nat.lt_of_succ_le hs⟩ p
  have hpre : pre k ∘ augmentedReplicaConfigurationEquiv q d k =
      replicaPrevector Ωt d k (ell k) ∘ globalReplicaCopiesEquiv β (Fin d) (Fin d) k :=
    augmentedReplicaPrevector_comp_equiv q d k Ωt (ell k)
  have htree (tree : MeanTree (terminalFamily S.K S.m S.M (S.n * S.m))) :=
    hk N ZO hZO hZOZO S.K U Y hUY hnest hXY tree Bsh
      (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log (q₀ : ℝ)) hsh' hmatch (1 / 4) (by norm_num)
  have hB : 2 * Real.log (d : ℝ) - Real.log z +
      8 * (1 / 4 : ℝ) * (a / 2) * (S.K : ℝ) *
        (Bsh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log (q₀ : ℝ))) +
      Real.bellOverlapRemainder d c S.K k = B := by rw [hcoef]
  dsimp only [Nfill, Ncharge]
  rw [hfNorm, hcNorm]
  dsimp only
  rw [hpre]
  obtain ⟨hfpos, hfle⟩ := htree _
  obtain ⟨hcpos, hcle⟩ := htree _
  exact ⟨⟨hfpos, hfle.trans_eq hB⟩, ⟨hcpos, hcle.trans_eq hB⟩⟩

open Classical in
/-- **The budget of the scan**: the squared norm of the filtered vector at the beginning of the
scan and the one at the end differ by a factor whose logarithm, per copy, has the bound of the rough
upper estimate. The end of the scan is the end of the last charge round. -/
theorem eventually_scan_suppliedPrevector_endpoint_budget
    {I : Type} [Fintype I] [LinearOrder I]
    {Λ T : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ} [∀ v, NeZero (q v)] (hT : T.Nonempty)
    (S : CollarScan ↥Λ I)
    (hgraph : S.graph = planeDomainGraph Λ)
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val)
    (hm : 0 < S.m) (hM : 0 < S.M)
    (a : ℝ) (ha : 0 < a)
    (hn : 0 < S.n) (hr : S.r₀ ≤ S.D)
    (hDpos : 1 ≤ S.D) (hD : 4 * S.D ≤ S.m)
    (L : ℕ) (hL : 8 * S.K * S.m ≤ L)
    (hrows : ∀ j : ℕ, 1 ≤ j → j ≤ L →
      (ambientDilation T j \ ambientDilation T (j - 1)).card ≤ S.n)
    (q₀ : ℕ) (hdim : ∀ v ∈ S.truncationSet L, q v ≤ q₀)
    (Ωt : EuclideanSpace ℂ (∀ v : ↥Λ, Fin (q v))) (hΩt : ‖Ωt‖ = 1)
    (E : Finset (ManyBody.RegionConfig (fun v : ↥Λ ↦ Fin (q v))
      (S.A.filter fun x ↦ x.val ∈ T)))
    (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))) (Bsh : ℝ)
    (hsh : ∀ j : Fin (L + 1),
      ManyBody.regionEntropy Ωt
        (positiveDepthPrefix S.A S.depth (j.val : ℤ)) ≤ Bsh) :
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
    (∀ k : ℕ, 0 < k →
      ‖WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
        globalReplicaCopiesEquiv β (Fin d) (Fin d) k)‖ ≤ 1) →
    (∀ᶠ k : ℕ in atTop,
      (2 * (((k + 1) ^ (E.card ^ 2) : ℕ) : ℝ))⁻¹ ≤
        ‖WithLp.toLp 2
          (((1 : Matrix (Fin k → ManyBody.ComplConfig β X)
            (Fin k → ManyBody.ComplConfig β X) ℂ) ⊗ₖ
            labelProj (copyPerm (Fin E.card) k) (ell k)) *ᵥ
            (fun x : (Fin k → ManyBody.ComplConfig β X) ×
              (Fin k → Fin E.card) ↦ ∏ i, ψ (x.fst i, x.snd i)))‖ ^ 2) →
    ∃ c Ci : ℝ, 0 ≤ c ∧ 0 ≤ Ci ∧
      Tendsto (roughEndpointRemainder d c S.K Ci) atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop,
        let Ninitial := Transport.filteredNormSq
          ((S.actualFillData hm hM 0).rootPath n (a / 2) k 0) (pre k)
        let Nfinal := Transport.filteredNormSq
          ((S.actualFillData hm hM (S.n * S.m)).rootPath n (a / 2) k 0) (pre k)
        0 < Nfinal ∧ (Real.log Ninitial - Real.log Nfinal) / (k : ℝ) ≤
          2 * Real.log (d : ℝ) - Real.log z + a * (S.K : ℝ) *
            (Bsh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log (q₀ : ℝ))) +
              roughEndpointRemainder d c S.K Ci k := by
  classical
  intro X β ΩX z hz d n pre ψ hpre hmass
  have hzQ :
      0 < (ManyBody.regionState_posSemidef X Ωt).isHermitian.spectralRestrictionMass E :=
    hz
  have hd : 0 < d := Finset.card_pos.mpr
    (Finset.ne_empty_iff_nonempty.mp fun hE ↦ by
      simp [hE, Matrix.IsHermitian.spectralRestrictionMass] at hzQ)
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  obtain ⟨c, hc, _, hupper⟩ :=
    eventually_scan_suppliedPrevector_rough_upper hT S hgraph hdepth hm hM a ha
      hn hr hDpos hD L hL hrows q₀ hdim Ωt hΩt E ell Bsh hsh hz hmass
  obtain ⟨Ci, hCi, hinitial⟩ :=
    S.exists_actualFillData_initial_log_filteredNormSq_bound hm hM n ha
  refine ⟨c, Ci, hc, hCi, tendsto_roughEndpointRemainder d c S.K Ci, ?_⟩
  filter_upwards [hupper, eventually_gt_atTop 0] with k hupperK hk
  intro Ninitial Nfinal
  have hlast : S.n * S.m - 1 + 1 = S.n * S.m := by
    have hnm := Nat.mul_pos hn hm
    omega
  have hendpoint :
      (S.actualChargeData hm hM (S.n * S.m - 1)).rootPath n (a / 2) k 1 =
        (S.actualFillData hm hM (S.n * S.m)).rootPath n (a / 2) k 0 := by
    exact (S.charge_rootPath_one_eq_actualFillData_zero hm hM (S.n * S.m - 1) n
      (half_pos ha).le k).trans
        (congrArg (fun s : ℕ ↦ (S.actualFillData hm hM s).rootPath n (a / 2) k 0) hlast)
  obtain ⟨hN, hfinal⟩ := (hupperK (S.n * S.m - 1) (by omega) 1).right
  rw [hendpoint] at hN hfinal
  have hprenorm : ‖WithLp.toLp 2 (pre k)‖ ≤ 1 :=
    (norm_augmentedReplicaPrevector_eq_global q d k Ωt (ell k)).trans_le (hpre k hk)
  have hinitialK := hinitial k (pre k) hprenorm
  have hinitialDiv := div_le_div_of_nonneg_right hinitialK (Nat.cast_nonneg k)
  refine ⟨hN, ?_⟩
  calc
    (Real.log Ninitial - Real.log Nfinal) / (k : ℝ) =
        Real.log Ninitial / (k : ℝ) + -Real.log Nfinal / (k : ℝ) := by ring
    _ ≤ Ci * Real.log ((k : ℝ) + 2) / (k : ℝ) +
        (2 * Real.log (d : ℝ) - Real.log z + a * (S.K : ℝ) *
          (Bsh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log (q₀ : ℝ))) +
            Real.bellOverlapRemainder d c S.K k) := add_le_add hinitialDiv hfinal
    _ = _ := by simp only [roughEndpointRemainder]; ring

end LGT.SiteDimensions

end
