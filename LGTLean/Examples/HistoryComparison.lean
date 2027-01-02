/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryCycles
import LGTLean.Net.SpaceTimeFree

/-!
# The histories of an abelian gauge theory and the random clusters of the Potts model

Let `G` be a finite abelian group with `q` elements. The histories with their cuts and marks
(`LGTLean/Examples/HistoryClusters.lean`) define a random set of open bonds on the torus in space
and time (`LGT.HistoryCells.openBonds`). Its law is not that of the random clusters of the dual
Potts model, since the histories do not have to satisfy the Gauss law.

* `LGT.HistoryCells.mean_clusterWeight_eq`, `LGT.HistoryCells.historyMean_eq`: both laws are, for
  the *closed* bonds, the weights of `LGTLean/Net/RandomCluster.lean`, with the group of all cycles
  and with that of the cycles of histories.
* `LGT.HistoryCells.freeProb_le_of_history`: **if at `t₂ > t₁` every vertex is joined to the
  distance `n` with a probability of at most `ε` in the law of the histories, then in that of the
  random clusters at `t₁` with a probability of at most `ε + C / T`**, `T` the length of the time.
  `C` does not depend on the size of the torus and on the number of the time steps in a unit of
  time.

*Proof of the last statement.* The two groups differ by an index of at most `q ^ (3 L²)`, so the
free energies differ by an area, and so do the mean numbers of the open bonds somewhere between `t₁`
and `t₂`. The sum over all vertices of the difference of the probabilities is at most a multiple of
this.
-/

open Finset Function LGT.Clusters LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters

noncomputable section

namespace LGT.HistoryCells

open GroupElement AbelianPotts SpaceTime

variable {G : Type*} [CommGroup G] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

/-- The functions on the bonds that are trivial on one bond. -/
def vanish (G : Type*) [CommGroup G] (e : TBond ℓ r) : Subgroup (TBond ℓ r → G) where
  carrier := {m | m e = 1}
  one_mem' := rfl
  mul_mem' {m m'} h h' := by
    change m e * m' e = 1
    rw [show m e = 1 from h, show m' e = 1 from h', one_mul]
  inv_mem' {m} h := by
    change (m e)⁻¹ = 1
    rw [show m e = 1 from h, inv_one]

theorem mem_vanish {e : TBond ℓ r} {m : TBond ℓ r → G} : m ∈ vanish G e ↔ m e = 1 := Iff.rfl

/-- Means with respect to the complement. -/
theorem mean_eq_mean_compl {E : Type*} [Fintype E] [DecidableEq E] {μ ν : Finset E → ℝ} {c c' : ℝ}
    (hc : c ≠ 0) (hc' : c' ≠ 0) (h : ∀ O, μ O * c = ν Oᶜ * c') (f : Finset E → ℝ) :
    mean μ f = mean ν fun η ↦ f ηᶜ := by
  have h1 : ∀ f : Finset E → ℝ, (∑ O, f O * μ O) * c = (∑ η, f ηᶜ * ν η) * c' := fun f ↦ by
    rw [sum_mul, sum_mul]
    refine Fintype.sum_equiv (Equiv.ofBijective compl compl_bijective) _ _ fun O ↦ ?_
    simp only [Equiv.ofBijective_apply, compl_compl]
    rw [mul_assoc, h, mul_assoc]
  have h2 := h1 fun _ ↦ 1
  simp only [one_mul] at h2
  rw [mean, mean, ← mul_div_mul_right _ _ hc, h1 f, h2, mul_div_mul_right _ _ hc']

variable [Fintype G]

/-- Unnormalized weight identity, retaining the factors needed for partition functions. -/
theorem clusterWeight_mul_eq {a : TBond ℓ r → ℝ} (ha : ∀ e, 0 < a e)
    (O : Finset (TBond ℓ r)) :
    clusterWeight (Dual G) ends a ∅ O * (∏ e, (Fintype.card G : ℝ) / a e) =
      weight (vanish G) (fun e ↦ Fintype.card G / a e) (cycles G ℓ r) Oᶜ *
        (Fintype.card G : ℝ) ^ Fintype.card (SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)) := by
  have h1 := natCard_cycles (G := G) (Prod.fst : TBond ℓ r → _) bondEnd O
  have h2 : Nat.card (comp (vanish G) (cycles G ℓ r) Oᶜ) = Nat.card {m : TBond ℓ r → G //
      (∀ v, outflow Prod.fst bondEnd m v = 1) ∧ ∀ e ∉ O, m e = 1} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun m ↦ by
      rw [mem_comp]
      exact and_congr Iff.rfl (forall_congr' fun e ↦ by rw [mem_compl, mem_vanish]))
  have h3 : Nat.card (comp (fun e : TBond ℓ r ↦ constOn (Dual G) (ends e)) (constOn (Dual G) ∅) O) =
      Nat.card {s : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r) → Dual G //
        ∀ e ∈ O, s e.1 = s (bondEnd e)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun s ↦ by
      rw [mem_comp]
      constructor
      · exact fun h e he ↦ h.2 e he _ (mem_ends.2 (.inl rfl)) _ (mem_ends.2 (.inr rfl))
      · refine fun h ↦ ⟨fun u hu ↦ absurd hu (notMem_empty u), fun e he u hu v hv ↦ ?_⟩
        have h4 : s e.1 = s (e.1 + step e.2) := h e he
        rcases mem_ends.1 hu with rfl | rfl <;> rcases mem_ends.1 hv with rfl | rfl
        exacts [rfl, h4, h4.symm, rfl])
  rw [← h2, ← h3] at h1
  have h4 : (∏ e ∈ O, a e) * ∏ e, (Fintype.card G : ℝ) / a e =
      (∏ e ∈ Oᶜ, (Fintype.card G : ℝ) / a e) * (Fintype.card G : ℝ) ^ #O := by
    rw [← prod_mul_prod_compl O, ← mul_assoc, ← prod_mul_distrib, ← prod_const,
      mul_comm (∏ e ∈ Oᶜ, _)]
    congr 1
    exact prod_congr rfl fun e _ ↦ mul_div_cancel₀ _ (ha e).ne'
  have h5 := congrArg (Nat.cast : ℕ → ℝ) h1
  push_cast at h5
  rw [clusterWeight, weight, weight]
  linear_combination (Nat.card (comp (fun e : TBond ℓ r ↦ constOn (Dual G) (ends e))
    (constOn (Dual G) ∅) O) : ℝ) * h4 - (∏ e ∈ Oᶜ, (Fintype.card G : ℝ) / a e) * h5

/-- **The random clusters and all cycles.** -/
theorem mean_clusterWeight_eq {a : TBond ℓ r → ℝ} (ha : ∀ e, 0 < a e)
    (f : Finset (TBond ℓ r) → ℝ) :
    mean (clusterWeight (Dual G) ends a ∅) f =
      mean (weight (vanish G) (fun e ↦ Fintype.card G / a e) (cycles G ℓ r)) fun η ↦ f ηᶜ := by
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  set W := Fintype.card (SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)) with hW
  exact mean_eq_mean_compl (c := ∏ e, (Fintype.card G : ℝ) / a e) (c' := (Fintype.card G : ℝ) ^ W)
    (prod_pos fun e _ ↦ div_pos hq (ha e)).ne' (pow_pos hq _).ne' (clusterWeight_mul_eq ha) f

/-! ### The law of the histories -/

/-- The bonds in space and the links with a step. -/
theorem bijective_dualLink : Bijective fun z : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r) × Fin 2 ↦
    ((dualLink z.1.1 z.2, z.1.2) : Site ℓ r) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨⟨⟨a, b⟩, _ | _⟩, s⟩
    · exact ⟨((![a, b - 1], s), 1), by simp [dualLink]⟩
    · exact ⟨((![a - 1, b], s), 0), by simp [dualLink]⟩
  · simp only [Fintype.card_prod, Fintype.card_bool, ZMod.card, Fintype.card_fun, Fintype.card_fin]
    ring

/-- The bonds in time and the plaquettes with a time. -/
theorem bijective_plaqTime : Bijective fun v : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r) ↦
    (((v.1 0, v.1 1), v.2 + 1) : PlaqTime ℓ r) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨⟨a, b⟩, s⟩
    exact ⟨(![a, b], s - 1), by simp⟩
  · simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin]
    ring

/-- Every set of bonds comes from cuts and marks. -/
theorem bijective_openBonds : Bijective fun z : Finset (Site ℓ r) × Finset (PlaqTime ℓ r) ↦
    openBonds z.1 z.2 := by
  classical
  constructor
  · rintro ⟨K, M⟩ ⟨K', M'⟩ h
    have h1 : ∀ e : TBond ℓ r, IsOpenBond K M e ↔ IsOpenBond K' M' e := fun e ↦ by
      rw [← mem_openBonds, ← mem_openBonds]
      exact (Finset.ext_iff.1 h) e
    refine Prod.ext (Finset.ext fun i ↦ ?_) (Finset.ext fun p ↦ ?_)
    · obtain ⟨z, rfl⟩ := bijective_dualLink.2 i
      exact h1 (z.1, some z.2)
    · obtain ⟨v, rfl⟩ := bijective_plaqTime.2 p
      exact not_iff_not.1 (h1 (v, none))
  · intro O
    refine ⟨(univ.filter fun i ↦ ∃ z : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r) × Fin 2,
      (z.1, some z.2) ∈ O ∧ ((dualLink z.1.1 z.2, z.1.2) : Site ℓ r) = i,
        univ.filter fun p ↦ ∃ v : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r),
          (v, none) ∉ O ∧ (((v.1 0, v.1 1), v.2 + 1) : PlaqTime ℓ r) = p), ?_⟩
    ext ⟨v, _ | i⟩
    · rw [mem_openBonds]
      simp only [IsOpenBond, mem_filter, mem_univ, true_and]
      constructor
      · intro h
        by_contra h1
        exact h ⟨v, h1, rfl⟩
      · rintro h ⟨v', h1, h2⟩
        exact h1 ((bijective_plaqTime.1 h2) ▸ h)
    · rw [mem_openBonds]
      simp only [IsOpenBond, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨z, h1, h2⟩
        have h3 : z = (v, i) := bijective_dualLink.1 h2
        rwa [h3] at h1
      · exact fun h ↦ ⟨(v, i), h, rfl⟩

/-- The factor of a closed bond in the law of the histories. -/
def closedOdds (x w : ℝ) (e : TBond ℓ r) : ℝ := if e.2 = none then w ^ 4 - 1 else x⁻¹

variable [DecidableEq G]

open scoped Classical in
/-- **The joint weight, by the closed bonds.** -/
theorem jointWeight_eq {x : ℝ} (hx : 0 < x) (w : ℝ) (g : Site ℓ r → G) (K : Finset (Site ℓ r))
    (M : Finset (PlaqTime ℓ r)) : jointWeight x w g K M =
      x ^ (2 * Fintype.card (SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r))) *
        ((∏ e ∈ (openBonds K M)ᶜ, closedOdds x w e) *
          if ∀ e ∈ (openBonds K M)ᶜ, historyCycle G ℓ r g e = 1 then 1 else 0) := by
  set O := openBonds K M with hO
  have h1 : (∏ e ∈ Oᶜ, closedOdds x w e) *
      (if ∀ e ∈ Oᶜ, historyCycle G ℓ r g e = 1 then (1 : ℝ) else 0) =
        ∏ e, if e ∈ O then 1 else closedOdds x w e *
          if historyCycle G ℓ r g e = 1 then 1 else 0 := by
    have h0 : (if ∀ e ∈ Oᶜ, historyCycle G ℓ r g e = 1 then (1 : ℝ) else 0) =
        ∏ e ∈ Oᶜ, if historyCycle G ℓ r g e = 1 then 1 else 0 := by
      split_ifs with h
      · exact (prod_eq_one fun e he ↦ ite_eq_left (h e he)).symm
      · push Not at h
        obtain ⟨e, he, h'⟩ := h
        exact (prod_eq_zero he (ite_eq_right h')).symm
    rw [h0, ← prod_mul_distrib, ← prod_mul_prod_compl O]
    rw [prod_congr rfl fun e (he : e ∈ O) ↦ ite_eq_left he, prod_const_one, one_mul]
    exact prod_congr rfl fun e he ↦ (ite_eq_right (mem_compl.1 he)).symm
  rw [h1, Fintype.prod_prod_type]
  simp only [Fintype.prod_option]
  rw [prod_mul_distrib, ← Fintype.prod_prod_type fun z :
    SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r) × Fin 2 ↦ if ((z.1, some z.2) : TBond ℓ r) ∈ O then 1
      else closedOdds x w (z.1, some z.2) *
        if historyCycle G ℓ r g (z.1, some z.2) = 1 then 1 else 0]
  have h2 : cutWeight x g K = x ^ (2 * Fintype.card (SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r))) *
      ∏ z : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r) × Fin 2,
        if ((z.1, some z.2) : TBond ℓ r) ∈ O then (1 : ℝ) else closedOdds x w (z.1, some z.2) *
          if historyCycle G ℓ r g (z.1, some z.2) = 1 then 1 else 0 := by
    have h3 : 2 * Fintype.card (SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)) =
        #(univ : Finset (SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r) × Fin 2)) := by
      rw [card_univ, Fintype.card_prod (_ × _), Fintype.card_fin, mul_comm]
    rw [h3, ← prod_const, ← prod_mul_distrib, cutWeight, ProductBlocks.weight]
    refine (Fintype.prod_bijective _ bijective_dualLink _ _ fun z ↦ ?_).symm
    have h4 : ((z.1, some z.2) : TBond ℓ r) ∈ O ↔
        ((dualLink z.1.1 z.2, z.1.2) : Site ℓ r) ∈ K := mem_openBonds
    simp only [h4, historyCycle_space, closedOdds, reduceCtorEq, ite_false]
    split_ifs
    · rw [mul_one]
    · rw [mul_one, mul_inv_cancel₀ hx.ne']
    · rw [mul_zero, mul_zero]
  have h3 : markWeight w g M = ∏ v : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r),
      if ((v, none) : TBond ℓ r) ∈ O then (1 : ℝ) else closedOdds x w (v, none) *
        if historyCycle G ℓ r g (v, none) = 1 then 1 else 0 := by
    rw [markWeight, ProductBlocks.weight]
    refine (Fintype.prod_bijective _ bijective_plaqTime _ _ fun v ↦ ?_).symm
    have h4 : ((v, none) : TBond ℓ r) ∈ O ↔
        (((v.1 0, v.1 1), v.2 + 1) : PlaqTime ℓ r) ∉ M := mem_openBonds
    simp only [h4, historyCycle_time, closedOdds, ite_true, ite_not]
    split_ifs <;> simp
  rw [jointWeight, h2, h3]
  ring

theorem sum_ite_eq_natCard {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] :
    ∑ g, (if P g then (1 : ℝ) else 0) = Nat.card {g // P g} := by
  rw [sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The number of the histories with given closed bonds. -/
theorem card_history_eq (η : Finset (TBond ℓ r)) :
    Nat.card {g : Site ℓ r → G // ∀ e ∈ η, historyCycle G ℓ r g e = 1} =
      Nat.card (historyCycle G ℓ r).ker *
        Nat.card (comp (vanish G) (historyCycle G ℓ r).range η) := by
  set φ := historyCycle G ℓ r with hφ
  set H := comp (vanish G) φ.range η with hH
  have hHr : H ≤ φ.range := inf_le_left
  have h1 : Nat.card {g : Site ℓ r → G // ∀ e ∈ η, φ g e = 1} = Nat.card (H.comap φ) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun g ↦ by
      rw [Subgroup.mem_comap, hH, mem_comp]
      exact ⟨fun h ↦ ⟨⟨g, rfl⟩, h⟩, fun h ↦ h.2⟩)
  have hk : φ.ker ≤ H.comap φ := fun g hg ↦ by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hg]
    exact one_mem H
  have h2 := Subgroup.relIndex_mul_card φ.ker (H.comap φ)
  rw [inf_eq_left.2 hk] at h2
  have h3 : φ.ker.relIndex (H.comap φ) = Nat.card H := by
    have h4 : φ.ker = (⊥ : Subgroup (TBond ℓ r → G)).comap φ := (MonoidHom.comap_bot φ).symm
    rw [h4, Subgroup.relIndex_comap, Subgroup.map_comap_eq, inf_eq_right.2 hHr,
      Subgroup.relIndex_bot_left]
  rw [h1, ← h2, h3, mul_comm]

/-- The sum of the joint weight over the values. -/
theorem sum_jointWeight_values {x : ℝ} (hx : 0 < x) (w : ℝ) (K : Finset (Site ℓ r))
    (M : Finset (PlaqTime ℓ r)) : ∑ g : Site ℓ r → G, jointWeight x w g K M =
      x ^ (2 * Fintype.card (SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r))) *
        Nat.card (historyCycle G ℓ r).ker *
          weight (vanish G) (closedOdds x w) (historyCycle G ℓ r).range (openBonds K M)ᶜ := by
  classical
  have h3 := sum_ite_eq_natCard fun g : Site ℓ r → G ↦
    ∀ e ∈ (openBonds K M)ᶜ, historyCycle G ℓ r g e = 1
  rw [card_history_eq, Nat.cast_mul] at h3
  rw [sum_congr rfl fun g _ ↦ jointWeight_eq hx w g K M, ← mul_sum, ← mul_sum, weight]
  generalize x ^ (2 * Fintype.card (SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r))) = X
  refine Eq.trans (congrArg (fun y ↦ X * (_ * y)) (Eq.trans (sum_congr rfl fun g _ ↦ ?_) h3))
    (by ring)
  split_ifs <;> rfl

/-- **The mean in the law of the histories** of a function of the open bonds. -/
def historyMean (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (ℓ r : ℕ) [NeZero ℓ]
    [NeZero r] (x w : ℝ) (f : Finset (TBond ℓ r) → ℝ) : ℝ :=
  (∑ g : Site ℓ r → G, ∑ K, ∑ M, f (openBonds K M) * jointWeight x w g K M) /
    ∑ g : Site ℓ r → G, circleWeight x w g

/-- Unnormalized sum over the histories, including an observable of the open bonds. -/
theorem sum_jointWeight_mul_eq {x : ℝ} (hx : 0 < x) (w : ℝ) (f : Finset (TBond ℓ r) → ℝ) :
    ∑ g : Site ℓ r → G, ∑ K, ∑ M, f (openBonds K M) * jointWeight x w g K M =
      x ^ (2 * Fintype.card (SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r))) *
        Nat.card (historyCycle G ℓ r).ker *
          ∑ η, f ηᶜ * weight (vanish G) (closedOdds x w) (historyCycle G ℓ r).range η := by
  classical
  set c : ℝ := x ^ (2 * Fintype.card (SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r))) *
    Nat.card (historyCycle G ℓ r).ker with hc
  have h2 : ∀ K M, ∑ g : Site ℓ r → G, f (openBonds K M) * jointWeight x w g K M =
      c * (f (openBonds K M) * weight (vanish G) (closedOdds x w)
        (historyCycle G ℓ r).range (openBonds K M)ᶜ) := fun K M ↦ by
    rw [← mul_sum, sum_jointWeight_values hx, hc]
    ring
  calc _ = ∑ K, ∑ M, ∑ g : Site ℓ r → G, f (openBonds K M) * jointWeight x w g K M := by
        rw [sum_comm]
        exact sum_congr rfl fun K _ ↦ sum_comm
    _ = ∑ z : Finset (Site ℓ r) × Finset (PlaqTime ℓ r), c * (f (openBonds z.1 z.2) *
        weight (vanish G) (closedOdds x w) (historyCycle G ℓ r).range
          (openBonds z.1 z.2)ᶜ) := by
        rw [Fintype.sum_prod_type]
        exact sum_congr rfl fun K _ ↦ sum_congr rfl fun M _ ↦ h2 K M
    _ = ∑ O : Finset (TBond ℓ r), c * (f O *
        weight (vanish G) (closedOdds x w) (historyCycle G ℓ r).range Oᶜ) :=
        Fintype.sum_bijective _ bijective_openBonds _ _ fun _ ↦ rfl
    _ = ∑ η : Finset (TBond ℓ r), c * (f ηᶜ *
        weight (vanish G) (closedOdds x w) (historyCycle G ℓ r).range η) :=
        Fintype.sum_bijective _ compl_bijective _ _ fun O ↦ by rw [compl_compl]
    _ = _ := by rw [mul_sum]
/-- **The histories and their cycles.** -/
theorem historyMean_eq {x : ℝ} (hx : 0 < x) (w : ℝ) (f : Finset (TBond ℓ r) → ℝ) :
    historyMean G ℓ r x w f =
      mean (weight (vanish G) (closedOdds x w) (historyCycle G ℓ r).range) fun η ↦ f ηᶜ := by
  classical
  set c : ℝ := x ^ (2 * Fintype.card (SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r))) *
    Nat.card (historyCycle G ℓ r).ker with hc
  have hc0 : c ≠ 0 := (mul_pos (pow_pos hx _) (Nat.cast_pos.2 Nat.card_pos)).ne'
  have h2 := sum_jointWeight_mul_eq (G := G) (ℓ := ℓ) (r := r) hx w fun _ ↦ 1
  simp only [one_mul, sum_jointWeight] at h2
  rw [historyMean, sum_jointWeight_mul_eq hx w f, h2, mul_div_mul_left _ _ hc0]
  rfl

/-! ### The comparison -/

open scoped Classical in
/-- **The probability that `y` is joined to the distance `n` in the law of the histories**, with the
couplings of the random clusters `α e^t` in space and `β e^{-t}` in time and `τ` steps in a unit of
time: `q x = α e^t / τ` and `w ^ 4 = 1 + β e^{-t} / τ`. -/
def historyProb (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (ℓ r : ℕ) [NeZero ℓ]
    [NeZero r] (x w τ : ℝ) (n : ℕ) (y : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)) : ℝ :=
  historyMean G ℓ r x w fun O ↦ if Reach ends O (far (dist τ) y n) y then 1 else 0

/-- **From the histories to the random clusters.** At `t₂` let `x` and `w` be the couplings of the
histories. -/
theorem freeProb_le_of_history {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {τ : ℕ} (hτ : 0 < τ) {n : ℕ}
    {t₁ t₂ ε x w : ℝ} (ht : t₁ < t₂) (hx : x = α * Real.exp t₂ / (Fintype.card G * τ))
    (hw : w ^ 4 = 1 + β * Real.exp (-t₂) / τ)
    (h : ∀ y, historyProb G ℓ r x w τ n y ≤ ε) :
    freeProb (Dual G) 2 (2 * ℓ) (2 * ℓ * r) (Fintype.card G) α β τ n t₁ ≤ ε +
      3 * (2 * n + 3) ^ 3 * Real.log (Fintype.card G) / ((t₂ - t₁) * (2 * ℓ * r / τ)) := by
  classical
  set q : ℝ := (Fintype.card G : ℝ) with hq
  have hq0 : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  have hτr : (0 : ℝ) < τ := Nat.cast_pos.2 hτ
  have hℓ : (0 : ℝ) < ℓ := Nat.cast_pos.2 (NeZero.pos ℓ)
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  have hx0 : 0 < x := by rw [hx]; positivity
  -- the odds of the closed bonds
  set a := odds (d := 2) (M := 2 * ℓ) (T := 2 * ℓ * r) q α β τ with ha
  have ha0 : ∀ e, 0 < a e := odds_pos hq0 hα hβ hτr
  set u : TBond ℓ r → ℝ := fun e ↦ q / a e with hu
  have hu0 : ∀ e, 0 < u e := fun e ↦ div_pos hq0 (ha0 e)
  have hodds : ∀ t, (fun e ↦ q / odds (d := 2) (M := 2 * ℓ) (T := 2 * ℓ * r) q (α * Real.exp t)
      (β * Real.exp (-t)) τ e) = expOdds u (-t) := fun t ↦ by
    funext e
    rw [odds_eq_expOdds, expOdds, expOdds, Real.exp_neg]
    have := (Real.exp_pos t).ne'
    have := (ha0 e).ne'
    change q / (a e * Real.exp t) = q / a e * (Real.exp t)⁻¹
    field_simp
  have hclosed : closedOdds x w = expOdds u (-t₂) := by
    rw [← hodds]
    funext e
    have := Real.exp_pos t₂
    rw [closedOdds, odds]
    split_ifs
    · rw [hw]
      field_simp
      ring
    · rw [hx]
      field_simp
  set D := cycles G ℓ r with hD
  set D' := (historyCycle G ℓ r).range with hD'
  have hDD : D' ≤ D := range_historyCycle_le
  -- the event, by the closed bonds
  set f : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r) → Finset (TBond ℓ r) → ℝ := fun y η ↦
    if Reach ends ηᶜ (far (dist τ) y n) y then 1 else 0 with hf
  have h01 : ∀ y η, 0 ≤ f y η ∧ f y η ≤ 1 := fun y η ↦ by
    simp only [hf]
    split_ifs <;> norm_num
  have hanti : ∀ y, Monotone fun η ↦ -1 * f y η := fun y η η' hη ↦ by
    have := monotone_reach (S := ends (d := 2)) (far (dist τ) y n) y (compl_subset_compl.2 hη)
    simp only [hf]
    linarith
  -- the free energies
  set C := 3 * (2 * ℓ) ^ 2 with hC
  have hcost : ∀ η, Nat.card (comp (vanish G) D η) ≤
      Fintype.card G ^ (C + #((∅ : Finset (TBond ℓ r)) \ η)) *
        Nat.card (comp (vanish G) D' η) := fun η ↦ by
    rw [empty_sdiff, card_empty, add_zero]
    have h1 : D'.relIndex D ≤ Fintype.card G ^ C := by
      have h2 := Subgroup.relIndex_mul_card D' D
      rw [inf_eq_left.2 hDD] at h2
      have h3 : D'.relIndex D * Nat.card D' ≤ Fintype.card G ^ C * Nat.card D' :=
        h2.le.trans card_cycles_le
      exact Nat.le_of_mul_le_mul_right h3 Nat.card_pos
    have h2 := Subgroup.relIndex_mul_card D' (comp (vanish G) D η)
    have h3 : D' ⊓ comp (vanish G) D η = comp (vanish G) D' η := by
      ext m
      simp only [Subgroup.mem_inf, mem_comp]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hDD h.1, h.2⟩⟩
    rw [h3] at h2
    rw [← h2]
    exact Nat.mul_le_mul_right _ ((Subgroup.relIndex_le_of_le_right inf_le_left
      Subgroup.FiniteIndex.index_ne_zero).trans h1)
  obtain ⟨s, ⟨hs1, hs2⟩, hdiff⟩ := exists_mean_card_sub_le (K := vanish G) hu0 hDD (F := ∅)
    (C := C) (Q := Fintype.card G) Fintype.card_pos hcost (Y := 0) (neg_lt_neg ht) (by
      simp [mean])
  -- the sum over the vertices
  have hsum := sum_mean_sub_le (K := vanish G) (expOdds_pos hu0 s) hDD univ (f := f)
    (fun y _ η ↦ (h01 y η).1) (fun y _ η ↦ (h01 y η).2)
    (J := fun y ↦ univ.filter fun e ↦ ∃ v ∈ ends e, dist τ y v < n) (fun y _ η ↦ by
      set J : Finset (TBond ℓ r) := univ.filter fun e ↦ ∃ v ∈ ends e, dist τ y v < n with hJ
      have hJ1 : ∀ e, (∃ v ∈ ends e, v ∉ far (dist τ) y n) → e ∈ J := fun e ⟨v, hv, h⟩ ↦
        mem_filter.2 ⟨mem_univ _, v, hv, by rwa [mem_far, not_le] at h⟩
      have h1 := reach_iff_inter (S := ends) (O := ηᶜ) (x := y) hJ1
      have h2 := reach_iff_inter (S := ends) (O := (η ∩ J)ᶜ) (x := y) hJ1
      have h3 : ηᶜ ∩ J = (η ∩ J)ᶜ ∩ J := by
        ext e
        simp only [mem_inter, mem_compl]
        tauto
      rw [h3] at h1
      simp only [hf, h1, h2])
    (k := (2 * n + 3) ^ 3 * τ) fun e ↦ by
      simpa only [mem_filter, mem_univ, true_and] using card_near_le hτ n e
  -- the random clusters
  have hfree : ∀ y, freeProb (Dual G) 2 (2 * ℓ) (2 * ℓ * r) q α β τ n t₁ ≤
      mean (weight (vanish G) (expOdds u s) D) (f y) := fun y ↦ by
    have h1 := monotone_freeProb (G := Dual G) (d := 2) (M := 2 * ℓ) (T := 2 * ℓ * r) hq0 hα hβ hτr
      n (show t₁ ≤ -s by linarith)
    refine h1.trans (le_of_eq ?_)
    rw [← freeProb_eq q α β τ n (-s) y, mean_clusterWeight_eq (odds_pos hq0
      (mul_pos hα (Real.exp_pos _)) (mul_pos hβ (Real.exp_pos _)) hτr), hodds, neg_neg]
  -- the histories
  have hhist : ∀ y, mean (weight (vanish G) (expOdds u s) D') (f y) ≤ ε := fun y ↦ by
    have h1 := mean_expOdds_mono (K := vanish G) hu0 D' (hanti y) hs1.le
    beta_reduce at h1
    rw [mean_const_mul, mean_const_mul] at h1
    have h2 := h y
    rw [historyProb, historyMean_eq hx0, hclosed] at h2
    linarith
  -- the numbers
  set W := Fintype.card (SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)) with hW
  have hWr : (W : ℝ) = (2 * ℓ) ^ 2 * (2 * ℓ * r) := by
    rw [hW, Fintype.card_prod, Fintype.card_fun, ZMod.card, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  have hW0 : (0 : ℝ) < W := by rw [hWr]; positivity
  have h1 : (W : ℝ) * (freeProb (Dual G) 2 (2 * ℓ) (2 * ℓ * r) q α β τ n t₁ - ε) ≤
      ((2 * n + 3) ^ 3 * τ : ℕ) * ((C + 0) * Real.log q / (-t₁ - -t₂)) := by
    refine le_trans ?_ (hsum.trans (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _)))
    rw [← nsmul_eq_mul, hW, ← card_univ, ← sum_const]
    exact sum_le_sum fun y _ ↦ by linarith [hfree y, hhist y]
  have h2 : ((2 * n + 3) ^ 3 * τ : ℕ) * ((C + 0) * Real.log q / (-t₁ - -t₂)) =
      W * (3 * (2 * n + 3) ^ 3 * Real.log q / ((t₂ - t₁) * (2 * ℓ * r / τ))) := by
    have : t₂ - t₁ ≠ 0 := (sub_pos.2 ht).ne'
    rw [hWr, hC, show -t₁ - -t₂ = t₂ - t₁ by ring]
    push_cast
    field_simp
    ring
  rw [h2] at h1
  linarith [le_of_mul_le_mul_left h1 hW0]

end LGT.HistoryCells

end
