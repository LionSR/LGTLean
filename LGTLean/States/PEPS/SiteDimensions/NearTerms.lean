/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.SiteDimensions.EnergyTerms
import LGTLean.States.PEPS.SiteDimensions.RoundTransport

/-!
# The scan with the near terms and the energy with all terms

A family of terms with anchors gives a scan `T` with one label for each term. A label is *near* if
its designated support meets the truncation set `S₀` (`LGT.SiteDimensions.IsNear`). The scan
`LGT.SiteDimensions.nearScan T L` is `T` with the near labels only, and the energy keeps all terms.

## Main results

* `LGT.SiteDimensions.exists_edist_anchor_le_of_isNear` — the anchor of a near label lies within the
  distance `r₀` of `S₀`; hence a bound of the number of terms at the sites within this distance
  bounds the number of the near labels at every site (`LGT.SiteDimensions.card_nearLabel_le`).
* `LGT.SiteDimensions.energyTerms_near_or_far` — the hypothesis on the supports in
  `TNLean.PEPS.AreaLaw.Scan.CollarScan.actualRounds_transport_sites`.
* `LGT.SiteDimensions.energyError_energyTerms_eq_near` — the error of the energy of all terms, in a
  round of the scan with the near labels, is that of the near terms.

These statements mention no gauge theory and belong in TNLean.
-/

open Matrix ManyBody Entropy TensorPower TensorPower.ReplicaTransport
open TNLean.PEPS.AreaLaw.Scan
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

namespace LGT

namespace SiteDimensions

section Labels

variable {V J : Type*} [Fintype V] [DecidableEq V] (T : CollarScan V J) (L : ℕ)

/-- The designated support of the label meets the truncation set. -/
def IsNear (j : J) : Prop :=
  ¬ Disjoint (designatedSupport T.graph (T.truncationSet L) T.r₀ (T.anchor j)) (T.truncationSet L)

instance : DecidablePred (IsNear T L) := fun _ ↦ inferInstanceAs (Decidable (¬ _))

/-- The labels whose designated support meets the truncation set. -/
abbrev NearLabel := {j // IsNear T L j}

/-- The scan with the near labels only. -/
def nearScan : CollarScan V (NearLabel T L) where
  graph := T.graph
  A := T.A
  depth := T.depth
  anchor j := T.anchor j.val
  n := T.n
  m := T.m
  K := T.K
  D := T.D
  r₀ := T.r₀
  C₁ := T.C₁

omit [DecidableEq V] in
/-- The truncation set does not depend on the labels. -/
theorem truncationSet_nearScan : (nearScan T L).truncationSet L = T.truncationSet L := rfl

variable {T L}

omit [DecidableEq V] in
/-- The anchor of a near label lies within the distance `r₀` of the truncation set. -/
theorem exists_edist_anchor_le_of_isNear {j : J} (hj : IsNear T L j) :
    ∃ y ∈ T.truncationSet L, T.graph.edist y (T.anchor j) ≤ T.r₀ := by
  obtain ⟨y, hyD, hy⟩ := Finset.not_disjoint_iff.1 hj
  refine ⟨y, hy, ?_⟩
  have hle : setEdist T.graph (T.truncationSet L) (T.anchor j) ≤ T.graph.edist (T.anchor j) y :=
    setEdist_le_edist hy
  rw [SimpleGraph.edist_comm]
  by_cases htop : setEdist T.graph (T.truncationSet L) (T.anchor j) = ⊤
  · simp only [designatedSupport, htop, ite_true, componentFinset, Finset.mem_filter,
      Finset.mem_univ, true_and] at hyD
    exact absurd (top_le_iff.1 (htop ▸ hle)) (SimpleGraph.edist_ne_top_iff_reachable.2 hyD)
  · simp only [designatedSupport, htop, ite_false, mem_graphBall] at hyD
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 htop
    rw [← hd] at hyD hle
    have h1 : (d : ℕ∞) ≤ (truncationRadius T.r₀ d : ℕ) := hle.trans hyD
    have h2 : d ≤ max T.r₀ (d / 2) := by exact_mod_cast h1
    have h3 : truncationRadius T.r₀ d = T.r₀ := by
      unfold truncationRadius
      omega
    simpa [h3] using hyD

/-- The number of the near labels at a site, from a bound at the sites within `r₀` of the truncation
set. -/
theorem card_nearLabel_le [Fintype J] {μ : ℕ}
    (h : ∀ y ∈ T.truncationSet L, ∀ x, T.graph.edist y x ≤ T.r₀ →
      (Finset.univ.filter fun j ↦ T.anchor j = x).card ≤ μ) (x : V) :
    (Finset.univ.filter fun j ↦ (nearScan T L).anchor j = x).card ≤ μ := by
  classical
  rcases (Finset.univ.filter fun j ↦ (nearScan T L).anchor j = x).eq_empty_or_nonempty with
    h0 | ⟨j, hj⟩
  · simp [h0]
  · have hjx : T.anchor j.val = x := (Finset.mem_filter.1 hj).2
    obtain ⟨y, hy, hyx⟩ := exists_edist_anchor_le_of_isNear j.property
    refine le_trans ?_ (h y hy x (hjx ▸ hyx))
    exact Finset.card_le_card_of_injOn Subtype.val
      (fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩)
      fun _ _ _ _ h ↦ Subtype.ext h

end Labels

/-! ### The energy of all terms -/

/-- Terms that never split do not enter the error of the energy, for the terms outside a set of
labels. -/
theorem energyError_eq_subtype {V : Type} [Fintype V] [DecidableEq V] {n : V → ℕ}
    [∀ v, NeZero (n v)] {K : ℕ} {H : Type} [Fintype H] [DecidableEq H] {C : H → Type}
    [∀ h, Fintype (C h)] [∀ h, DecidableEq (C h)] (D : TransportData V K H C)
    {J : Type} [Fintype J] (E : EnergyTerms V n J) (P : J → Prop) [DecidablePred P]
    (hP : ∀ j, ¬ P j → D.splitLeaves E j = ∅) (t : ℝ) (k : ℕ)
    (pre : Config k (fun v => Fin (n v)) → ℂ) (p : ℝ) :
    D.energyError E t k pre p =
      D.energyError (⟨fun j ↦ E.term j.val, fun j ↦ E.support j.val⟩ :
        EnergyTerms V n {j // P j}) t k pre p := by
  classical
  unfold TransportData.energyError
  rw [← Fintype.sum_subtype_add_sum_subtype P]
  have h0 (j : {j // ¬ P j}) : D.splitLeaves E j.val = ∅ := hP j.val j.property
  simp only [h0, Finset.sum_empty, mul_zero, Finset.sum_const_zero, add_zero]
  rfl

section Energy

variable {V J : Type*} [Fintype V] [DecidableEq V] {q : V → ℕ} (T : CollarScan V J)
  (k : J → Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ) (L : ℕ) (aux : Bool → ℕ)

/-- The energy terms of the scan with the near labels are those of all labels, restricted. -/
theorem energyTerms_nearScan :
    energyTerms (nearScan T L) (fun j ↦ k j.val) L aux =
      ⟨fun j ↦ (energyTerms T k L aux).term j.val, fun j ↦ (energyTerms T k L aux).support j.val⟩ :=
  rfl

/-- Every term has the designated support of a label of the near scan, or avoids the truncation
set. This is the hypothesis `hE` of `actualRounds_transport_sites`. -/
theorem energyTerms_near_or_far (i : J) :
    (∃ j, (energyTerms T k L aux).support i =
      (designatedSupport (nearScan T L).graph ((nearScan T L).truncationSet L) (nearScan T L).r₀
        ((nearScan T L).anchor j)).map ⟨Sum.inl, Sum.inl_injective⟩) ∨
      ∃ B : Finset V, (energyTerms T k L aux).support i = B.map ⟨Sum.inl, Sum.inl_injective⟩ ∧
        Disjoint B ((nearScan T L).truncationSet L) := by
  by_cases h : IsNear T L i
  · exact Or.inl ⟨⟨i, h⟩, rfl⟩
  · exact Or.inr ⟨_, rfl, not_not.1 h⟩

end Energy

section Rounds

variable {V J ι : Type} [Fintype V] [DecidableEq V] [Fintype J] [LinearOrder J]
  (S : CollarScan V J) {L : ℕ} {n : V ⊕ Bool → ℕ} (E : EnergyTerms (V ⊕ Bool) n ι)

/-- A term whose support avoids the truncation set splits in no charge round. -/
theorem splitLeaves_actualChargeData_eq_empty (hm : 0 < S.m) (hM : 0 < S.M)
    (hL : 8 * S.K * S.m ≤ L) (s : ℕ) {i : ι} {B : Finset V}
    (hB : E.support i = B.map ⟨Sum.inl, Sum.inl_injective⟩)
    (hdis : Disjoint B (S.truncationSet L)) :
    (S.actualChargeData hm hM s).splitLeaves E i = ∅ := by
  classical
  refine Finset.filter_eq_empty_iff.2 ?_
  rintro ⟨h, c⟩ - ⟨g, hg⟩
  rw [hB] at hg
  cases c with
  | none =>
    exact hg (augmentedPartition_contains_of_constant _ _
      ⟨some true, fun _ hx ↦ S.oldChargeState_eq_true hL h g (Finset.disjoint_left.1 hdis hx)⟩)
  | some c =>
    change ¬ ((S.chargeTransportData _ _).new h c g).Contains _ at hg
    rw [CollarScan.chargeTransportData_new] at hg
    exact hg (augmentedPartition_contains_of_constant _ _
      ⟨some true, fun _ hx ↦ S.state_eq_true hL _ g (Finset.disjoint_left.1 hdis hx)⟩)

/-- A term whose support avoids the truncation set splits in no fill round. -/
theorem splitLeaves_actualFillData_eq_empty (hm : 0 < S.m) (hM : 0 < S.M)
    (hL : 8 * S.K * S.m ≤ L) (s : ℕ) {i : ι} {B : Finset V}
    (hB : E.support i = B.map ⟨Sum.inl, Sum.inl_injective⟩)
    (hdis : Disjoint B (S.truncationSet L)) :
    (S.actualFillData hm hM s).splitLeaves E i = ∅ := by
  classical
  refine Finset.filter_eq_empty_iff.2 ?_
  rintro ⟨h, c⟩ - ⟨g, hg⟩
  rw [hB] at hg
  cases c with
  | none =>
    exact hg (augmentedPartition_contains_of_constant _ _
      ⟨some true, fun _ hx ↦ S.state_eq_true hL h g (Finset.disjoint_left.1 hdis hx)⟩)
  | some c =>
    change ¬ ((S.fillTransportData _).new h c g).Contains _ at hg
    rw [CollarScan.fillTransportData_new] at hg
    exact hg (augmentedPartition_contains_of_constant _ _
      ⟨some true, fun _ hx ↦ S.oldChargeState_eq_true hL h g (Finset.disjoint_left.1 hdis hx)⟩)

variable {q : V → ℕ} [∀ v, NeZero (q v)] (T : CollarScan V J)
  (k : J → Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ) (aux : Bool → ℕ) [∀ b, NeZero (aux b)]

/-- **The error of the energy of all terms is that of the near terms**, in a charge round of the
scan with the near labels. -/
theorem energyError_energyTerms_eq_near (hm : 0 < (nearScan T L).m) (hM : 0 < (nearScan T L).M)
    (hL : 8 * T.K * T.m ≤ L) (s : ℕ) (t : ℝ) (r : ℕ)
    (pre : Config r (fun v => Fin (augmentedDims q aux v)) → ℂ) (p : ℝ) :
    ((nearScan T L).actualChargeData hm hM s).energyError (energyTerms T k L aux) t r pre p =
      ((nearScan T L).actualChargeData hm hM s).energyError
        (energyTerms (nearScan T L) (fun j ↦ k j.val) L aux) t r pre p :=
  energyError_eq_subtype _ (energyTerms T k L aux) (IsNear T L) (fun j hj ↦
    splitLeaves_actualChargeData_eq_empty (nearScan T L) (energyTerms T k L aux) hm hM hL s
      (B := designatedSupport T.graph (T.truncationSet L) T.r₀ (T.anchor j)) rfl
      (not_not.1 hj)) t r pre p

end Rounds

end SiteDimensions

end LGT

end
