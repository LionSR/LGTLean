/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.SiteDimensions.RoundTransport
import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.ActualSelectedChargeEnergy

/-!
# The selection of a charge of the scan, for sites of different dimensions

The scan of a collar has `n m` stages. At each stage a fill is followed by a charge, and the root
of the filtered state changes along a path with a parameter `p ∈ [0, 1]`. The entropy defects of the
charges, integrated over an interval of `p` and summed over the stages, are bounded by the
difference of the logarithms of the first and the last filtered norm. So one stage and one `p` have
a small defect, and the energy at this point is bounded by the error of the energy
(`TNLean.PEPS.AreaLaw.Scan.CollarScan.exists_charge_selection_sites`).

The theorem is stated for sites of different dimensions. The scan runs with the labels of the terms
near the truncation set `S₀`; the terms of the second family have supports that avoid `S₀`, and
nothing else is assumed about them. The energy is that of all terms. The defect and the error of the
energy contain the near terms only, because the others never split
(`TNLean.PEPS.AreaLaw.Scan.CollarScan.splitLeaves_eq_empty_of_disjoint`).

The statements mention no gauge theory and belong in TNLean. The file takes the place of
`Scanner/Rounds/ActualRoundEntropy.lean`, `CollarEntropy/ChargePoints/ActualChargeEntropySum.lean`
and `CollarEntropy/ChargePoints/ActualSelectedChargeEnergy.lean`, whose proofs it follows; the parts
of these files that are independent of the dimensions are used as they are.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, Section 9, as
  formalized in TNLean. The manuscript was not consulted for this file; the number is that recorded
  in TNLean.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix Set Filter Topology MeasureTheory PermutationRepresentation Entropy
open ManyBody (ambientDilation planeDomainGraph ambientDepth supDist designatedSupport)

noncomputable section

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

open TensorPower TensorPower.ReplicaTransport

/-- The energy terms of two families of labels. -/
def sumTerms {V : Type*} [Fintype V] {n : V → ℕ} {I J : Type*} (E : EnergyTerms V n I)
    (F : EnergyTerms V n J) : EnergyTerms V n (I ⊕ J) :=
  ⟨Sum.elim E.term F.term, Sum.elim E.support F.support⟩

variable {Λ T : Finset (ℤ × ℤ)} {I ι : Type} [Fintype I] [LinearOrder I] [Fintype ι]

omit [Fintype ι] in
/-- **A term whose support avoids the truncation set never splits** in a charge. -/
theorem splitLeaves_eq_empty_of_disjoint (S : CollarScan ↥Λ I) (n : ↥Λ ⊕ Bool → ℕ)
    (F : EnergyTerms (↥Λ ⊕ Bool) n ι) {L : ℕ} (hL : 8 * S.K * S.m ≤ L) (hm : 0 < S.m)
    (hM : 0 < S.M) (s : ℕ) {i : ι} {B : Finset ↥Λ}
    (hB : F.support i = B.map ⟨Sum.inl, Sum.inl_injective⟩)
    (hdis : Disjoint B (S.truncationSet L)) : (S.actualChargeData hm hM s).splitLeaves F i = ∅ := by
  classical
  refine Finset.filter_eq_empty_iff.2 ?_
  rintro ⟨h, c⟩ - ⟨g, hg⟩
  refine hg ?_
  rw [hB]
  cases c with
  | none =>
    exact augmentedPartition_contains_of_constant _ _ ⟨some true, fun _ hx ↦
      S.oldChargeState_eq_true hL h g (Finset.disjoint_left.1 hdis hx)⟩
  | some c =>
    change ((S.chargeTransportData _ _).new h c g).Contains _
    rw [chargeTransportData_new]
    exact augmentedPartition_contains_of_constant _ _ ⟨some true, fun _ hx ↦
      S.state_eq_true hL _ g (Finset.disjoint_left.1 hdis hx)⟩

/-- **The selection of a charge.** Let `E` be the terms near the truncation set, with the designated
supports of the labels of the scan, and `F` terms with supports that avoid it, all between `0` and
`1`. Let the dimensions be at most `q` within distance `2 r₀` of the truncation set. For every
number `k ≥ 1` of replicas, every symmetric eigenvector `pre ≠ 0` of the replica energy of all terms
and all `0 < p₀ < p₁ < 1` there are a stage `s` and `p ∈ [p₀, p₁]` such that

* the entropy defect of the charge is at most the difference of the logarithms of the norms at the
  beginning and at the end, plus an error for each of the `2 n m` rounds, divided by
  `k a (n m) (p₁ - p₀) / (2 (C₁ + 1) n D)`;
* the energy of the filtered vector is at most `2 e₀` plus `C a² ℓ^c` times the error of the energy
  of the near terms, plus a remainder that tends to zero with `k`. -/
theorem exists_charge_selection_sites {c₀ Cent eent Cen een : ℝ}
    (htransport : FiniteFamilyTransportBound c₀ Cent eent Cen een)
    (S : CollarScan ↥Λ I) (hT : T.Nonempty) (hgraph : S.graph = planeDomainGraph Λ)
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val)
    (n : ↥Λ ⊕ Bool → ℕ) [∀ v, NeZero (n v)] (E : EnergyTerms (↥Λ ⊕ Bool) n I)
    (F : EnergyTerms (↥Λ ⊕ Bool) n ι)
    (hE0 : ∀ i, 0 ≤ E.term i) (hE1 : ∀ i, E.term i ≤ 1)
    (hEsupp : ∀ i, ManyBody.IsSupportedOn (E.term i) (E.support i))
    (hF0 : ∀ i, 0 ≤ F.term i) (hF1 : ∀ i, F.term i ≤ 1)
    (hFsupp : ∀ i, ManyBody.IsSupportedOn (F.term i) (F.support i))
    {L q μ : ℕ} (hq : 1 ≤ q)
    (hE : ∀ i, E.support i = (designatedSupport S.graph (S.truncationSet L) S.r₀
        (S.anchor i)).map ⟨Sum.inl, Sum.inl_injective⟩)
    (hF : ∀ i, ∃ B : Finset ↥Λ, F.support i = B.map ⟨Sum.inl, Sum.inl_injective⟩ ∧
        Disjoint B (S.truncationSet L))
    (hdim : ∀ y ∈ S.truncationSet L, ∀ x, S.graph.edist y x ≤ (2 * S.r₀ : ℕ) → n (Sum.inl x) ≤ q)
    (hn : 2 ≤ S.n) (hr : 2 * S.r₀ ≤ S.D) (hDpos : 1 ≤ S.D) (hD : 4 * S.D ≤ S.m)
    (hL : 8 * S.K * S.m ≤ L) (hCpos : 0 < S.C₁) (hC : 3 * (μ : ℝ) ≤ S.C₁)
    (hrows : ∀ d : ℕ, 1 ≤ d → d ≤ L →
      (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n)
    (hmult : ∀ x, (Finset.univ.filter fun i ↦ S.anchor i = x).card ≤ μ)
    (hclear : ∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
      ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ))
    (hm : 0 < S.m) (hM : 0 < S.M)
    {a : ℝ} (ha : 0 < a) (haℓ : a * transportLogDimBound q S.r₀ ≤ c₀) :
    let ℓ := transportLogDimBound q S.r₀
    ∃ (β rem : ℕ → ℝ) (Cβ : ℝ), 0 ≤ Cβ ∧ (∀ k, 0 ≤ β k) ∧
      (∀ k, β k ≤ Cβ * Real.log (k + 2)) ∧ (∀ k, 0 ≤ rem k) ∧ Tendsto rem atTop (𝓝 0) ∧
      ∀ (k : ℕ) (pre : Config k (fun v ↦ Fin (n v)) → ℂ), 0 < k →
        pre ∈ symmetricSubspace k (fun v ↦ Fin (n v)) → pre ≠ 0 →
        ∀ e₀ : ℝ, (sumTerms E F).replicaEnergy k *ᵥ pre = (e₀ : ℂ) • pre →
        ∀ p₀ p₁ : ℝ, 0 < p₀ → p₀ < p₁ → p₁ < 1 →
          let ρ := (k : ℝ) * a * ((1 / (2 * (S.C₁ + 1))) / ((S.n : ℝ) * S.D))
          let B := Real.log (Transport.filteredNormSq
              ((S.actualFillData hm hM 0).rootPath n (a / 2) k 0) pre) -
            Real.log (Transport.filteredNormSq
              ((S.actualFillData hm hM (S.n * S.m)).rootPath n (a / 2) k 0) pre) +
            (2 * S.n * S.m : ℕ) *
              (Cent * k * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ eent + β k)
          ∃ s : Fin (S.n * S.m), ∃ p ∈ Icc p₀ p₁,
            S.actualChargeEntropyDefect hm hM s.val n E (a / 2) k pre p ≤
              B / (ρ * ((S.n * S.m : ℕ) : ℝ) * (p₁ - p₀)) ∧
            let v := Transport.filteredVector
              ((S.actualChargeData hm hM s.val).rootPath n (a / 2) k p) pre
            (star v ⬝ᵥ ((sumTerms E F).replicaEnergy k *ᵥ v)).re ≤
              2 * e₀ + Cen * a ^ 2 * ℓ ^ een *
                (S.actualChargeData hm hM s.val).energyError E (a / 2) k pre p + rem k := by
  classical
  intro ℓ
  obtain ⟨β, rem, Cβ, hCβ, hβ0, hrem0, hβ, hrem, hround⟩ :=
    S.actualRounds_transport_sites htransport hT hgraph hdepth n (sumTerms E F)
      (by rintro (i | i); exacts [hE0 i, hF0 i]) (by rintro (i | i); exacts [hE1 i, hF1 i])
      (by rintro (i | i); exacts [hEsupp i, hFsupp i]) hq
      (by rintro (i | i); exacts [Or.inl ⟨i, hE i⟩, Or.inr (hF i)]) hdim (by omega) (by omega)
      hDpos hD hL hm hM hrows hclear ha haℓ
  refine ⟨β, rem, Cβ, hCβ, hβ0, hβ, hrem0, hrem, fun k pre hk hsym hne e₀ heig p₀ p₁ hp₀ hp₀₁ hp₁ ↦
    ?_⟩
  intro ρ B
  have ht : 0 ≤ a / 2 := (half_pos ha).le
  set err := Cent * k * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ eent + β k with herr
  -- the entropy of all rounds
  have hstep (j : Fin (2 * S.n * S.m)) :
      (k : ℝ) * a * (∫ p in (0 : ℝ)..1,
          (S.actualRoundData hm hM j).entropyGain n (a / 2) k pre p) ≤
        Real.log (Transport.filteredNormSq
            ((S.actualRoundData hm hM j).rootPath n (a / 2) k 0) pre) -
          Real.log (Transport.filteredNormSq
            ((S.actualRoundData hm hM j).rootPath n (a / 2) k 1) pre) + err := by
    have hint := (S.actualRoundData hm hM j).intervalIntegrable_entropyGain
      (S.actualRoundData_isAdmissible hm hM j) ht
      (S.actualRoundData_crossBandCommute hm hM j n ht k) pre
    have hbound := (hround j k pre hsym hne).2 0 1 le_rfl zero_le_one le_rfl
    rw [intervalIntegral.integral_sub ((hint.const_mul _).sub intervalIntegrable_const)
        intervalIntegrable_const,
      intervalIntegral.integral_sub (hint.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul] at hbound
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hbound
    rw [herr]
    linarith
  have hsum : (k : ℝ) * a * ∑ j : Fin (2 * S.n * S.m),
      ∫ p in (0 : ℝ)..1, (S.actualRoundData hm hM j).entropyGain n (a / 2) k pre p ≤ B := by
    calc _ = ∑ j : Fin (2 * S.n * S.m), (k : ℝ) * a * (∫ p in (0 : ℝ)..1,
          (S.actualRoundData hm hM j).entropyGain n (a / 2) k pre p) := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ hstep j
      _ = B := by
        rw [Finset.sum_add_distrib, S.sum_actualRoundData_logNormSq_sub hm hM n ht k pre]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B, herr]
  -- the defects of the charges
  have hgeo : S.SamplingGeometry hT L μ :=
    ⟨hgraph, hdepth, hn, hr, hD, hDpos, hL, hC, hrows, hmult, hclear⟩
  have hcharge := S.sum_actualCharge_integral_le_sum_actualRounds_entropyGain_planeDomainGraph
    hT hgeo hm hM n E hE ht k pre
    hp₀.le hp₀₁.le hp₁.le
  have hscaled := mul_le_mul_of_nonneg_left hcharge (mul_nonneg (Nat.cast_nonneg k) ha.le)
  rw [← _root_.mul_assoc] at hscaled
  obtain ⟨s, p, hp, hQ⟩ := S.exists_actualCharge_point_of_sum_integral_le hm hM (by omega) n E
    ha.le k pre hp₀.le hp₀₁ hp₁.le
    (mul_pos (mul_pos (Nat.cast_pos.mpr hk) ha)
      (div_pos (one_div_pos.mpr (mul_pos zero_lt_two (add_pos hCpos zero_lt_one)))
        (mul_pos (Nat.cast_pos.mpr (show 0 < S.n by omega)) (Nat.cast_pos.mpr hDpos))))
    (hscaled.trans hsum)
  refine ⟨s, p, hp, hQ, ?_⟩
  -- the energy at the selected point
  have hpInterior : p ∈ Ioo (0 : ℝ) 1 := ⟨hp₀.trans_le hp.1, hp.2.trans_lt hp₁⟩
  let j : Fin (2 * S.n * S.m) := ⟨2 * s.val + 1, by
    rw [Nat.mul_assoc]
    have := s.isLt
    omega⟩
  have hj : IsChargeRound j.val := by
    dsimp only [j, IsChargeRound]
    omega
  have hjhalf : j.val / 2 = s.val := by dsimp only [j]; omega
  have hbridge : (S.actualRoundData hm hM j).rootPath n (a / 2) k p =
        (S.actualChargeData hm hM s.val).rootPath n (a / 2) k p ∧
      (S.actualRoundData hm hM j).energyError (sumTerms E F) (a / 2) k pre p =
        (S.actualChargeData hm hM s.val).energyError (sumTerms E F) (a / 2) k pre p := by
    refine S.actualRoundData_induction hm hM j (fun _ _ _ D ↦
      D.rootPath n (a / 2) k p = (S.actualChargeData hm hM s.val).rootPath n (a / 2) k p ∧
      D.energyError (sumTerms E F) (a / 2) k pre p =
        (S.actualChargeData hm hM s.val).energyError (sumTerms E F) (a / 2) k pre p) ?_ ?_
    · intro _
      exact ⟨congrArg (fun t : ℕ ↦ (S.actualChargeData hm hM t).rootPath n (a / 2) k p) hjhalf,
        congrArg (fun t : ℕ ↦
          (S.actualChargeData hm hM t).energyError (sumTerms E F) (a / 2) k pre p) hjhalf⟩
    · intro hnot
      exact (hnot hj).elim
  have henergy := ((hround j k pre hsym hne).1 p hpInterior).2.2 e₀ heig
  have hfar : (S.actualChargeData hm hM s.val).energyError (sumTerms E F) (a / 2) k pre p =
      (S.actualChargeData hm hM s.val).energyError E (a / 2) k pre p :=
    energyError_sum_eq _ E F (fun i ↦ by
      obtain ⟨B', hB', hdis⟩ := hF i
      exact S.splitLeaves_eq_empty_of_disjoint n F hL hm hM s.val hB' hdis) _ _ _ _
  rw [hbridge.1, hbridge.2, hfar] at henergy
  exact henergy

end TNLean.PEPS.AreaLaw.Scan.CollarScan

end
