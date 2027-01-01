/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.SiteDimensions.RoundTransport
import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.EnergyBalance

/-!
# The error of the energy at a charge of the scan, for sites of different dimensions

At a charge of the scan of a collar the error of the energy is bounded by the entropy defect of the
charge and by the weight of the histories with too many charges
(`TNLean.PEPS.AreaLaw.Scan.CollarScan.actualCharge_energyError_le_sites`). A dimension enters
through the supports of the terms that split. They lie within distance `2 r₀` of the truncation set
(`TNLean.PEPS.AreaLaw.Scan.CollarScan.logDim_support_le_of_splitLeaves`), so an upper bound `q` of
the dimensions there is enough.

The statements mention no gauge theory and belong in TNLean, in place of
`actualCharge_energyError_le_planeDomainGraph` in `CollarEntropy/ChargePoints/EnergyBalance.lean`,
whose proof is followed. The bounds of single leaves in that file are used as they are.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, Section 9, as
  formalized in TNLean. The manuscript was not consulted for this file; the number is that recorded
  in TNLean.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix Set MeasureTheory PermutationRepresentation Entropy
open ManyBody (ambientDilation planeDomainGraph ambientDepth supDist designatedSupport)

noncomputable section

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

open TensorPower TensorPower.ReplicaTransport

variable {Λ T : Finset (ℤ × ℤ)} {I : Type} [Fintype I] [LinearOrder I]

/-- **The dimension of the support of a term that splits** in a charge is bounded with the
dimensions within distance `2 r₀` of the truncation set. -/
theorem logDim_support_le_of_splitLeaves (S : CollarScan ↥Λ I)
    (hgraph : S.graph = planeDomainGraph Λ) (n : ↥Λ ⊕ Bool → ℕ) [∀ v, NeZero (n v)]
    (E : EnergyTerms (↥Λ ⊕ Bool) n I) {L q : ℕ} (hq : 1 ≤ q)
    (hE : ∀ i, E.support i = (designatedSupport S.graph (S.truncationSet L) S.r₀
        (S.anchor i)).map ⟨Sum.inl, Sum.inl_injective⟩)
    (hdim : ∀ y ∈ S.truncationSet L, ∀ x, S.graph.edist y x ≤ (2 * S.r₀ : ℕ) → n (Sum.inl x) ≤ q)
    (hL : 8 * S.K * S.m ≤ L) (hm : 0 < S.m) (hM : 0 < S.M) (s : ℕ) (i : I)
    (hi : ((S.actualChargeData hm hM s).splitLeaves E i).Nonempty) :
    logDim n (E.support i) ≤ transportLogDimBound q S.r₀ := by
  classical
  -- a designated support that is not constant is a ball that meets the truncation set
  have hball (B : Finset ↥Λ) (hB : B = S.ball i) (hmeet : ¬ Disjoint B (S.truncationSet L)) :
      ∀ x ∈ B, n (Sum.inl x) ≤ q := by
    intro x hx
    obtain ⟨y, hyB, hy⟩ := Finset.not_disjoint_iff.1 hmeet
    subst hB
    refine hdim y hy x ?_
    have h1 := (Finset.mem_filter.1 hx).2
    have h2 := (Finset.mem_filter.1 hyB).2
    calc S.graph.edist y x ≤ S.graph.edist y (S.anchor i) + S.graph.edist (S.anchor i) x :=
          S.graph.edist_triangle
      _ ≤ (S.r₀ : ℕ∞) + S.r₀ := add_le_add (by rwa [SimpleGraph.edist_comm]) h1
      _ = _ := by push_cast; ring
  obtain ⟨⟨h, c⟩, hj⟩ := hi
  obtain ⟨g, hg⟩ := (Finset.mem_filter.mp hj).2
  rw [hE i] at hg ⊢
  cases c with
  | none =>
    have hnc : ¬ ∃ part : Option Bool, ∀ x ∈ designatedSupport S.graph (S.truncationSet L) S.r₀
        (S.anchor i), S.oldChargeState h g x = part := fun hc ↦
      hg (augmentedPartition_contains_of_constant _ _ hc)
    exact (logDim_map_le n _ (hball _ ((S.isBandStatus_oldChargeState h g).designatedSupport_eq_ball_of_not_constant hL hnc)
      fun hd ↦ hnc ⟨some true, fun _ hx ↦
        S.oldChargeState_eq_true hL h g (Finset.disjoint_left.1 hd hx)⟩)).trans
      ((S.isBandStatus_oldChargeState h g).log_designatedSupport_dimension_le hgraph hq hL hnc)
  | some c =>
    change ¬ ((S.chargeTransportData _ _).new h c g).Contains _ at hg
    rw [chargeTransportData_new] at hg
    have hnc : ¬ ∃ part : Option Bool, ∀ x ∈ designatedSupport S.graph (S.truncationSet L) S.r₀
        (S.anchor i), S.state (extendHistory h c) g x = part := fun hc ↦
      hg (augmentedPartition_contains_of_constant _ _ hc)
    exact (logDim_map_le n _ (hball _
      ((S.isBandStatus_state (extendHistory h c) g).designatedSupport_eq_ball_of_not_constant hL hnc)
      fun hd ↦ hnc ⟨some true, fun _ hx ↦
        S.state_eq_true hL _ g (Finset.disjoint_left.1 hd hx)⟩)).trans
      ((S.isBandStatus_state (extendHistory h c) g).log_designatedSupport_dimension_le
        hgraph hq hL hnc)

open Classical in
/-- **The error of the energy at a charge** is bounded by the entropy defect of the charge and the
weight of the histories with too many charges, for sites of different dimensions that are at most
`q` within distance `2 r₀` of the truncation set. -/
theorem actualCharge_energyError_le_sites (S : CollarScan ↥Λ I) (hT : T.Nonempty)
    (hgraph : S.graph = planeDomainGraph Λ) (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val)
    (n : ↥Λ ⊕ Bool → ℕ) [∀ v, NeZero (n v)] (E : EnergyTerms (↥Λ ⊕ Bool) n I)
    {s L μ q : ℕ} (hq : 1 ≤ q)
    (hE : ∀ i, E.support i = (designatedSupport S.graph (S.truncationSet L) S.r₀
        (S.anchor i)).map ⟨Sum.inl, Sum.inl_injective⟩)
    (hdim : ∀ y ∈ S.truncationSet L, ∀ x, S.graph.edist y x ≤ (2 * S.r₀ : ℕ) → n (Sum.inl x) ≤ q)
    (hn : 2 ≤ S.n) (hs : s + 1 ≤ S.n * S.m) (hr : S.r₀ ≤ S.D) (hDpos : 1 ≤ S.D)
    (hmargin : 4 * (S.D + 2 * S.r₀) ≤ S.m) (hL : 8 * S.K * S.m ≤ L) (hC : 0 < S.C₁)
    (hrows : ∀ d : ℕ, 1 ≤ d → d ≤ L →
      (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n)
    (hmult : ∀ x, (Finset.univ.filter fun i ↦ S.anchor i = x).card ≤ μ)
    (hclear : ∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
      ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ))
    (hm : 0 < S.m) (hM : 0 < S.M) {a : ℝ} (ha : 0 ≤ a) (k : ℕ)
    (pre : (r : ℕ) → Config r (fun v ↦ Fin (n v)) → ℂ)
    (hsym : pre k ∈ symmetricSubspace k (fun v ↦ Fin (n v))) (hpre : pre k ≠ 0) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    let A : ℝ := 10 * S.K * S.n * S.D * μ
    let ℓ := transportLogDimBound q S.r₀
    let b := ∑ hist : History S.K S.m S.M s,
      if S.IsGoodOldHistory hist then 0 else historyWeight hist
    (S.actualChargeData hm hM s).energyError E (a / 2) k (pre k) p ≤
      (10 * (S.D : ℝ) / S.m) *
        ((1 - p) * A ^ (7 / 8 : ℝ) *
          (S.actualChargeEntropyDefect hm hM s n E (a / 2) k (pre k) p) ^ (1 / 8 : ℝ) +
          A * (2 * ℓ) ^ (1 / 8 : ℝ) / 2 * ((1 - p) * b + p)) := by
  intro A ℓ b
  let D := S.actualChargeData hm hM s
  let Rd := S.actualChargeScanRound hm hM s n E a pre
  have hD : 4 * S.D ≤ S.m := by omega
  have hℓ : 0 ≤ ℓ := zero_le_one.trans (one_le_transportLogDimBound hq S.r₀)
  have hA : 0 ≤ A := by positivity
  have hp' : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have hgeo : S.PrefixGeometry hT L := ⟨hgraph, hdepth, by omega, hr, hDpos, hD, hL, hrows⟩
  have hcompat : D.SupportCompatible E :=
    S.chargeTransportData_supportCompatible_planeDomainGraph hgeo
      (historyMeanTree S.K S.m S.M hm hM s) (fun _ ↦ chargeChoiceTree S.K S.M hM)
      hs hclear n E hE
  have hsupp : ∀ i, (D.splitLeaves E i).Nonempty → logDim n (E.support i) ≤ ℓ :=
    S.logDim_support_le_of_splitLeaves hgraph n E hq hE hdim hL hm hM s
  have hadm : D.IsAdmissible := S.actualChargeData_isAdmissible hm hM s
  have hcardOld (hist : Rd.H) :
      ((Finset.univ.filter fun i ↦ Rd.splitOld i hist).card : ℝ) ≤ A :=
    S.actualChargeScanRound_card_splitOld_le hT hm hM n E a pre hgraph hdepth hE
      hn hs hr hDpos hmargin hL hrows hclear hmult hist
  have hcardNew (hist : Rd.H) (c : Rd.Ch hist) :
      ((Finset.univ.filter fun i ↦ Rd.splitNew i hist c).card : ℝ) ≤ A :=
    S.actualChargeScanRound_card_splitNew_le hT hm hM n E a pre hgraph hdepth hE
      hn hs hr hDpos hmargin hL hrows hclear hmult hist c
  have hw (hist : Rd.H) : Rd.w hist = historyWeight hist :=
    historyMeanTree_weight S.K S.m S.M hm hM s hist
  have hc (hist : Rd.H) (c : Rd.Ch hist) : Rd.q hist c = chargeWeight c :=
    chargeChoiceTree_weight S.K S.M hM c
  have hsplit (i : I) : Rd.splitWeight p i ≤ 10 * (S.D : ℝ) / S.m :=
    S.actualChargeScanRound_splitWeight_le hT hm hM n E a pre hgraph hdepth hE hC
      (by omega) hs hr hDpos hD hL hrows hclear hp' i
  have hη0 (i : I) (j : Σ _ : History S.K S.m S.M s, Option (ChargeChoices S.K S.M))
      (θ : CoherentSphere (∀ v, Fin (n v))) : 0 ≤ D.splitEta E i j θ.val :=
    D.splitEta_nonneg n E hadm i j θ.val
  have hηB (i : I) (j : Σ _ : History S.K S.m S.M s, Option (ChargeChoices S.K S.M))
      (θ : CoherentSphere (∀ v, Fin (n v))) : D.splitEta E i j θ.val ≤ 2 * ℓ :=
    D.splitEta_le_two_mul_of_logDim_le n E hadm hcompat hℓ hsupp i j θ
  let : ∀ hist : Rd.H, IsFiniteMeasure (Rd.μOld k p hist) := fun hist ↦
    D.isFiniteMeasure_transportLeafMeasure n (a / 2) k (pre k) p ⟨hist, none⟩
  let : ∀ (hist : Rd.H) (c : Rd.Ch hist), IsFiniteMeasure (Rd.μNew k p hist c) :=
    fun hist c ↦ D.isFiniteMeasure_transportLeafMeasure n (a / 2) k (pre k) p ⟨hist, some c⟩
  have hmass := S.actualChargeScanRound_mass hm hM s n E a pre ha k hsym hpre hp
  have hbound := Rd.energySum_le_of_leaf_bounds (B := 2 * ℓ) (N := A)
    (d := 10 * (S.D : ℝ) / S.m) k hp'
    (fun hist ↦ by rw [hw]; exact historyWeight_nonneg hist)
    (by simp_rw [hw]; exact sum_historyWeight S.K s hm hM)
    (fun hist c ↦ by rw [hc]; exact chargeWeight_nonneg c)
    (fun hist ↦ by simp_rw [hc]; exact sum_chargeWeight S.K hM)
    (fun hist ↦ (hmass hist).1) (fun hist c ↦ (hmass hist).2 c)
    (fun i hist ↦ D.measurable_splitEta_sphere n E i ⟨hist, none⟩)
    (fun i hist θ ↦ hη0 i ⟨hist, none⟩ θ)
    (fun i hist c θ ↦ hη0 i ⟨hist, some c⟩ θ)
    (mul_nonneg (by norm_num) hℓ) hA (by positivity)
    (fun i hist θ ↦ hηB i ⟨hist, none⟩ θ)
    (fun i hist c θ ↦ hηB i ⟨hist, some c⟩ θ) hcardOld hcardNew hsplit
  have hbad : Rd.badWeight = b := by
    change (∑ hist : History S.K S.m S.M s,
      if S.IsGoodOldHistory hist then 0 else
        (historyMeanTree S.K S.m S.M hm hM s).weight hist) = _
    simp only [historyMeanTree_weight, b]
  rw [S.actualChargeScanRound_energySum hm hM s n E a pre ha k hp',
    S.actualChargeScanRound_chargeDefect hm hM s n E a pre ha k p, hbad] at hbound
  exact hbound

end TNLean.PEPS.AreaLaw.Scan.CollarScan

end
