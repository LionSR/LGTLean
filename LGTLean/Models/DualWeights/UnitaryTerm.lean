/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.NegativeTerm

/-!
# The negative term for `U(2)`

arXiv:1811.02817 writes equation `final_form` for the group `U(N)` ("For simplicity we illustrate
the procedure in the `U(N)` case"). If every link has as many forward as backward strands, the color
sum does not change when the link variables are multiplied by phases, and its integrals over `U(N)`
and `SU(N)` agree (`integral_unitary_eq`). So the term of the three cubes is `-2^{-17}` for `U(2)`
as well (`unitaryResolvedWeight_cubes`).
-/

open Matrix MeasureTheory Finset

namespace LGT.DualWeights

variable {N : ℕ}

/-! ### The Haar measure of `U(N)` -/

/-- The gauge group `U(N)`. -/
abbrev UN (N : ℕ) : Type := unitaryGroup (Fin N) ℂ

instance : IsTopologicalGroup (UN N) where
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_star.comp continuous_subtype_val

instance : CompactSpace (UN N) := by
  have hclosed : IsClosed (unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) := by
    have : (unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) = {M | M * star M = 1} := by
      ext M
      exact mem_unitaryGroup_iff
    rw [this]
    exact isClosed_eq (continuous_id.mul continuous_star) continuous_const
  have hbdd : (unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) ⊆
      Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : ℂ) 1 :=
    fun M hM i _ j _ ↦ by simpa using entry_norm_bound_of_unitary hM i j
  have hcpt : IsCompact (Set.pi Set.univ fun _ : Fin N ↦
      Set.pi Set.univ fun _ : Fin N ↦ Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  exact isCompact_iff_compactSpace.mp (hcpt.of_isClosed_subset hclosed hbdd)

noncomputable instance : MeasurableSpace (UN N) := borel _

instance : BorelSpace (UN N) := ⟨rfl⟩

instance : SecondCountableTopology (UN N) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- The normalized Haar measure of `U(N)`. -/
noncomputable def unitaryHaar (N : ℕ) : Measure (UN N) := Measure.haarMeasure ⊤

instance : (unitaryHaar N).IsHaarMeasure := by unfold unitaryHaar; infer_instance

instance : IsProbabilityMeasure (unitaryHaar N) := ⟨by
  have h := Measure.haarMeasure_self (G := UN N) (K₀ := ⊤)
  rwa [TopologicalSpace.PositiveCompacts.coe_top] at h⟩

instance : (unitaryHaar N).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have h := Measure.isMulInvariant_eq_smul_of_compactSpace
      ((unitaryHaar N).map (· * g)) (unitaryHaar N)
    have h1 : (unitaryHaar N).map (· * g) Set.univ = 1 := by
      rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
    rw [h] at h1 ⊢
    rw [Measure.smul_apply, measure_univ] at h1
    have h2 : Measure.haarScalarFactor ((unitaryHaar N).map (· * g)) (unitaryHaar N) = 1 := by
      simpa [ENNReal.smul_def] using h1
    rw [h2, one_smul]

section Measure

variable {E : Type*} [Fintype E]

/-- The product over the links of the normalized Haar measures of `U(N)`. -/
noncomputable def unitaryLinkMeasure (N : ℕ) (E : Type*) [Fintype E] : Measure (E → UN N) :=
  Measure.pi fun _ ↦ unitaryHaar N

instance : IsProbabilityMeasure (unitaryLinkMeasure N E) := by
  unfold unitaryLinkMeasure; infer_instance

instance : (unitaryLinkMeasure N E).IsMulRightInvariant := by
  unfold unitaryLinkMeasure; infer_instance

/-- An element of `SU(N)` as an element of `U(N)`. -/
def toUnitary (S : SU N) : UN N := ⟨S, S.2.1⟩

theorem continuous_toUnitary : Continuous (toUnitary : SU N → UN N) :=
  continuous_subtype_val.subtype_mk _

/-- Every unitary matrix is a phase times a matrix of determinant one. -/
theorem exists_phase (hN : N ≠ 0) (U : UN N) :
    ∃ (z : Circle) (S : SU N), (U : Matrix (Fin N) (Fin N) ℂ) = (z : ℂ) • (S : Matrix _ _ ℂ) := by
  have hdet : ‖(U : Matrix (Fin N) (Fin N) ℂ).det‖ = 1 := by
    have h := det_of_mem_unitary U.2
    exact CStarRing.norm_of_mem_unitary h
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (U : Matrix (Fin N) (Fin N) ℂ).det
    (Nat.pos_of_ne_zero hN)
  have hw1 : ‖w‖ = 1 := by
    rw [← hw, norm_pow] at hdet
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) hN).mp hdet
  let z : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr hw1⟩
  have hz : (z : ℂ) * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe]; simp
  have hzz : (z⁻¹ : Circle) * (z : ℂ) = 1 := by rw [← Circle.coe_mul]; simp
  refine ⟨z, ⟨((z⁻¹ : Circle) : ℂ) • (U : Matrix (Fin N) (Fin N) ℂ), ?_⟩, ?_⟩
  · rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    constructor
    · rw [star_smul, smul_mul_smul_comm, mem_unitaryGroup_iff.mp U.2]
      have : ((z⁻¹ : Circle) : ℂ) * star ((z⁻¹ : Circle) : ℂ) = 1 := by
        change ((z⁻¹ : Circle) : ℂ) * (starRingEnd ℂ) ((z⁻¹ : Circle) : ℂ) = 1
        rw [Complex.mul_conj, Circle.normSq_coe]; simp
      rw [this, one_smul]
    · rw [det_smul, Fintype.card_fin, ← hw]
      change ((z⁻¹ : Circle) : ℂ) ^ N * (z : ℂ) ^ N = 1
      rw [← mul_pow, hzz, one_pow]
  · change _ = (z : ℂ) • (((z⁻¹ : Circle) : ℂ) • (U : Matrix (Fin N) (Fin N) ℂ))
    rw [smul_smul, mul_comm, hzz, one_smul]

/-- **Integrals over `U(N)` and `SU(N)` agree** for functions of the link variables that do not
change when the link variables are multiplied by phases. -/
theorem integral_unitary_eq (hN : N ≠ 0) {G : (E → Matrix (Fin N) (Fin N) ℂ) → ℂ}
    (hG : Continuous G) (hz : ∀ (z : E → Circle) (M : E → Matrix (Fin N) (Fin N) ℂ),
      G (fun e ↦ (z e : ℂ) • M e) = G M) :
    ∫ U : E → UN N, G (fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ)) ∂unitaryLinkMeasure N E =
      ∫ S : E → SU N, G (fun e ↦ (S e : Matrix (Fin N) (Fin N) ℂ)) ∂linkMeasure N E := by
  have hc : Continuous fun p : (E → UN N) × (E → SU N) ↦
      G (fun e ↦ ((p.1 e * toUnitary (p.2 e) : UN N) : Matrix (Fin N) (Fin N) ℂ)) := by
    refine hG.comp (continuous_pi fun e ↦ continuous_subtype_val.comp ?_)
    exact ((continuous_apply e).comp continuous_fst).mul
      (continuous_toUnitary.comp ((continuous_apply e).comp continuous_snd))
  calc ∫ U : E → UN N, G (fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ)) ∂unitaryLinkMeasure N E
      = ∫ _S : E → SU N, ∫ U : E → UN N, G (fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ))
          ∂unitaryLinkMeasure N E ∂linkMeasure N E := by simp
    _ = ∫ S : E → SU N, ∫ U : E → UN N,
          G (fun e ↦ ((U e * toUnitary (S e) : UN N) : Matrix (Fin N) (Fin N) ℂ))
            ∂unitaryLinkMeasure N E ∂linkMeasure N E := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun S ↦ ?_)
        exact (integral_mul_right_eq_self
          (fun U : E → UN N ↦ G (fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ)))
            (fun e ↦ toUnitary (S e))).symm
    _ = ∫ U : E → UN N, ∫ S : E → SU N,
          G (fun e ↦ ((U e * toUnitary (S e) : UN N) : Matrix (Fin N) (Fin N) ℂ))
            ∂linkMeasure N E ∂unitaryLinkMeasure N E :=
        (integral_integral_swap
          (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
    _ = ∫ _U : E → UN N, ∫ S : E → SU N, G (fun e ↦ (S e : Matrix (Fin N) (Fin N) ℂ))
            ∂linkMeasure N E ∂unitaryLinkMeasure N E := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
        choose z T hT using fun e ↦ exists_phase hN (U e)
        have h (S : E → SU N) :
            G (fun e ↦ ((U e * toUnitary (S e) : UN N) : Matrix (Fin N) (Fin N) ℂ)) =
            G (fun e ↦ (((T * S) e : SU N) : Matrix (Fin N) (Fin N) ℂ)) := by
          rw [← hz z fun e ↦ (((T * S) e : SU N) : Matrix (Fin N) (Fin N) ℂ)]
          congr 1
          funext e
          change (U e : Matrix (Fin N) (Fin N) ℂ) * (S e : Matrix (Fin N) (Fin N) ℂ) =
            (z e : ℂ) • ((T e : Matrix (Fin N) (Fin N) ℂ) * (S e : Matrix (Fin N) (Fin N) ℂ))
          rw [hT e, smul_mul_assoc]
        simp only [h]
        exact integral_mul_left_eq_self
          (fun S : E → SU N ↦ G (fun e ↦ (S e : Matrix (Fin N) (Fin N) ℂ))) T
    _ = _ := by simp

end Measure

/-! ### Phases in the color sum -/

section Phases

variable {d L : ℕ} [NeZero L] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The color sum multiplied by the phases of all strands. -/
theorem resolvedIntegrand_smul (f : ι → Plaquette d L × Bool)
    (a : ∀ e, MonoidAlgebra ℂ (Equiv.Perm (Forward f e))) (z : Link d L → Circle)
    (U : Link d L → Matrix (Fin N) (Fin N) ℂ) :
    resolvedIntegrand f a (fun e ↦ (z e : ℂ) • U e) =
      ((∏ e, (z e : ℂ) ^ Fintype.card (Forward f e)) *
        ∏ i, ∏ k, if isForward (f i).2 k then 1 else star (z (side (f i).1 k) : ℂ)) *
          resolvedIntegrand f a U := by
  unfold resolvedIntegrand
  rw [mul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  have h1 (e : Link d L) : insertion f e (a e) ((z e : ℂ) • U e) c =
      (z e : ℂ) ^ Fintype.card (Forward f e) * insertion f e (a e) (U e) c := by
    unfold insertion
    rw [mul_sum]
    refine sum_congr rfl fun π _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, card_univ]
    ring
  have h2 : backward f (fun e ↦ (z e : ℂ) • U e) c =
      (∏ i, ∏ k, if isForward (f i).2 k then 1 else star (z (side (f i).1 k) : ℂ)) *
        backward f U c := by
    unfold backward
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun k _ ↦ ?_
    split_ifs
    · simp
    · simp only [Matrix.smul_apply, smul_eq_mul, star_mul']
  simp only [h1, h2, prod_mul_distrib]
  ring

theorem continuous_resolvedIntegrand (f : ι → Plaquette d L × Bool)
    (a : ∀ e, MonoidAlgebra ℂ (Equiv.Perm (Forward f e))) :
    Continuous fun U : Link d L → Matrix (Fin N) (Fin N) ℂ ↦ resolvedIntegrand f a U := by
  have h (e : Link d L) (i j : Fin N) :
      Continuous fun U : Link d L → Matrix (Fin N) (Fin N) ℂ ↦ U e i j :=
    (continuous_apply e).matrix_elem i j
  unfold resolvedIntegrand insertion backward
  refine continuous_finsetSum _ fun c _ ↦ Continuous.mul ?_ ?_
  · exact continuous_finsetProd _ fun e _ ↦ continuous_finsetSum _ fun π _ ↦
      continuous_const.mul (continuous_finsetProd _ fun s _ ↦ h _ _ _)
  · refine continuous_finsetProd _ fun i _ ↦ continuous_finsetProd _ fun k _ ↦ ?_
    split_ifs
    · exact continuous_const
    · exact continuous_star.comp (h _ _ _)

/-- **The term `W(n, n̄, {λ_ℓ})`** of arXiv:1811.02817, equation `final_form`, for the group `U(N)`.
-/
noncomputable def unitaryResolvedWeight (N : ℕ) (n nbar : Plaquette d L → ℕ)
    (r : Labels n nbar) : ℂ :=
  ∫ U : Link d L → UN N, resolvedIntegrand (Copies.face (n := n) (nbar := nbar)) (fun e ↦ (r e).1)
    (fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ)) ∂unitaryLinkMeasure N (Link d L)

/-- The phases of the strands of the three cubes cancel. -/
theorem phases_cubes (hd : 3 ≤ d) (z : Link d L → Circle) :
    (∏ e, (z e : ℂ) ^ Fintype.card (Forward (cubesFace hd L) e)) *
      ∏ i, ∏ k, (if isForward (cubesFace hd L i).2 k then 1 else
        star (z (side (cubesFace hd L i).1 k) : ℂ)) = 1 := by
  have h1 : ∏ e, (z e : ℂ) ^ Fintype.card (Forward (cubesFace hd L) e) =
      ((forwardLinks.map (link3 hd L)).map fun e ↦ (z e : ℂ)).prod := by
    rw [Finset.prod_list_map_count,
      show (instBEqOfDecidableEq : BEq (Link d L)) = instBEqProd from lawful_beq_subsingleton _ _]
    simp only [card_forward]
    refine (Finset.prod_subset (subset_univ _) ?_).symm
    intro e _ he
    rw [List.count_eq_zero_of_not_mem (by simpa using he), pow_zero]
  have h2 : ∏ i, ∏ k, (if isForward (cubesFace hd L i).2 k then 1 else
      star (z (side (cubesFace hd L i).1 k) : ℂ)) =
      ((backwardLinks.map (link3 hd L)).map fun e ↦ star (z e : ℂ)).prod := by
    rw [prod_cubes hd fun q ↦ ∏ k, if isForward q.2 k then (1 : ℂ) else star (z (side q.1 k) : ℂ),
      backwardLinks, List.map_flatMap, List.map_flatMap, List.flatMap_def,
      List.prod_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun f hf ↦ ?_
    obtain ⟨hf1, hf2⟩ := cubes_mem_box f hf
    simp only [side_plaquette3 hd f.1 hf1 hf2, Function.comp_apply]
    obtain ⟨q, b⟩ := f
    have ht : (List.finRange 4).filter (fun k ↦ !isForward true k) = [2, 3] := by decide
    have hff : (List.finRange 4).filter (fun k ↦ !isForward false k) = [0, 1] := by decide
    cases b
    · simp only [hff, Fin.prod_univ_four]
      simp [isForward]
    · simp only [ht, Fin.prod_univ_four]
      simp [isForward]
  rw [h1, h2, ((forwardLinks_perm.symm.map (link3 hd L)).map fun e ↦ star (z e : ℂ)).prod_eq,
    ← List.prod_map_mul]
  refine List.prod_eq_one fun x hx ↦ ?_
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
  change (z e : ℂ) * (starRingEnd ℂ) (z e) = 1
  rw [Complex.mul_conj, Circle.normSq_coe]; simp

/-- **A negative term in three dimensions for `U(2)`.** -/
theorem unitaryResolvedWeight_cubes (hd : 3 ≤ d) (hL : 3 ≤ L) :
    unitaryResolvedWeight 2 (cubesOccupation hd L) (cubesOccupationBar hd L) (signLabels _ _) =
      -((2 : ℂ) ^ 17)⁻¹ := by
  rw [← resolvedWeight_cubes hd hL]
  refine integral_unitary_eq two_ne_zero (continuous_resolvedIntegrand _ _) fun z M ↦ ?_
  rw [resolvedIntegrand_smul]
  exact (congrArg (· * _) (phases_cubes hd z)).trans (one_mul _)

/-- **The inequality `final_form` fails in three dimensions for `U(2)`**, with occupation numbers
`0` and `1`. -/
theorem exists_unitaryResolvedWeight_neg (hd : 3 ≤ d) (hL : 3 ≤ L) :
    ∃ (n nbar : Plaquette d L → ℕ) (r : Labels n nbar), (∀ p, n p ≤ 1 ∧ nbar p ≤ 1) ∧
      unitaryResolvedWeight 2 n nbar r = -((2 : ℂ) ^ 17)⁻¹ :=
  ⟨_, _, _, cubesOccupation_le hd hL, unitaryResolvedWeight_cubes hd hL⟩

end Phases

end LGT.DualWeights
