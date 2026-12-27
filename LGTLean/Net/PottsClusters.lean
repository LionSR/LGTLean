/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PottsTrace
import LGTLean.Net.SpaceTimeBox

/-!
# Traces of the quantum Potts model on a torus as sums over random clusters

The quantum Potts model of a finite abelian group `K` with `q` elements on the torus `(ℤ/M)^d`,
with a twist `γ i ∈ K` in every direction `i` of space: the bonds from `y` to `y + e_i` with
`y_i = M - 1` ask for `s_{y + e_i} = s_y γ_i` in place of equal spins. The sums over the spins in
space and time of `LGTLean/Net/PottsTrace.lean` are sums over the random clusters of
`LGTLean/Net/SpaceTimeTorus.lean`.

* `LGT.SpaceTime.pathSum_twist`: with a twist only those clusters contribute for which spins exist
  that satisfy the condition at every open bond (`LGT.SpaceTime.IsCompatible`), with the same
  weight.
* `LGT.SpaceTime.pathSum_link`: the same for any twists `c` of the bonds in space
  (`LGT.SpaceTime.FitsTwist`).
* `LGT.SpaceTime.pathSum_bond`: without a twist, the mean of `1{s_x = s_y}` for neighbours `x`, `y`
  is `1/q + (1 - 1/q) P(x is joined to y)`.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset LGT.Clusters LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters LGT.PottsTrace

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

variable {d M T : ℕ} [NeZero M] [NeZero T] {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]

/-! ### Twists -/

/-- The second end of a bond in space. -/
def spaceDst (e : (Fin d → ZMod M) × Fin d) : Fin d → ZMod M := e.1 + Pi.single e.2 1

/-- **The seam** of the twists `γ`. -/
def spaceTwist (γ : Fin d → K) (e : (Fin d → ZMod M) × Fin d) : K :=
  if e.1 e.2 + 1 = 0 then γ e.2 else 1

/-- The seam in space and time. -/
def twist (γ : Fin d → K) : Bond d M T → K
  | (_, none) => 1
  | (x, some i) => spaceTwist γ (x.1, i)

/-- The spins satisfy the condition of every open bond. -/
def IsTwisted (γ : Fin d → K) (O : Finset (Bond d M T)) (g : Vertex d M T → K) : Prop :=
  ∀ e ∈ O, g e.1 * twist γ e = g (e.1 + step e.2)

/-- There are spins that satisfy the condition of every open bond. -/
def IsCompatible (γ : Fin d → K) (O : Finset (Bond d M T)) : Prop := ∃ g, IsTwisted γ O g

theorem isTwisted_one {O : Finset (Bond d M T)} {g : Vertex d M T → K} :
    IsTwisted 1 O g ↔ g ∈ comp (fun e ↦ constOn K (ends e)) (constOn K ∅) O := by
  have h1 : ∀ e : Bond d M T, twist (1 : Fin d → K) e = 1 := fun e ↦ by
    obtain ⟨x, - | i⟩ := e
    · rfl
    · simp [twist, spaceTwist]
  rw [mem_comp]
  constructor
  · refine fun h ↦ ⟨fun u hu ↦ absurd hu (notMem_empty u), fun e he u hu v hv ↦ ?_⟩
    have h2 := h e he
    rw [h1, mul_one] at h2
    rcases mem_ends.1 hu with rfl | rfl <;> rcases mem_ends.1 hv with rfl | rfl
    exacts [rfl, h2, h2.symm, rfl]
  · intro h e he
    rw [h1, mul_one]
    exact h.2 e he _ (mem_ends.2 (.inl rfl)) _ (mem_ends.2 (.inr rfl))

/-! ### Twists of all bonds in space -/

omit [Fintype K] [DecidableEq K] in
/-- Any twists `c` of the bonds in space, in space and time. -/
def linkTwist (c : (Fin d → ZMod M) × Fin d → K) : Bond d M T → K
  | (_, none) => 1
  | (x, some i) => c (x.1, i)

omit [Fintype K] [DecidableEq K] in
theorem twist_eq (γ : Fin d → K) (e : Bond d M T) : twist γ e = linkTwist (spaceTwist γ) e := by
  obtain ⟨x, - | i⟩ := e <;> rfl

omit [Fintype K] [DecidableEq K] in
/-- The spins satisfy the condition of every open bond, with the twists `c`. -/
def IsLinkTwisted (c : (Fin d → ZMod M) × Fin d → K) (O : Finset (Bond d M T))
    (g : Vertex d M T → K) : Prop := ∀ e ∈ O, g e.1 * linkTwist c e = g (e.1 + step e.2)

omit [Fintype K] [DecidableEq K] in
/-- **There are spins that satisfy the condition of every open bond**, with the twists `c`. -/
def FitsTwist (c : (Fin d → ZMod M) × Fin d → K) (O : Finset (Bond d M T)) : Prop :=
  ∃ g, IsLinkTwisted c O g

omit [Fintype K] [DecidableEq K] in
theorem isTwisted_iff {γ : Fin d → K} {O : Finset (Bond d M T)} {g : Vertex d M T → K} :
    IsTwisted γ O g ↔ IsLinkTwisted (spaceTwist γ) O g :=
  forall₂_congr fun e _ ↦ by rw [twist_eq]

omit [Fintype K] [DecidableEq K] in
theorem isCompatible_iff {γ : Fin d → K} {O : Finset (Bond d M T)} :
    IsCompatible γ O ↔ FitsTwist (spaceTwist γ) O := exists_congr fun _ ↦ isTwisted_iff

/-- The number of the spins with twists. -/
theorem card_isLinkTwisted {c : (Fin d → ZMod M) × Fin d → K} {O : Finset (Bond d M T)}
    (h : FitsTwist c O) : Nat.card {g // IsLinkTwisted c O g} =
      Nat.card (comp (fun e ↦ constOn K (ends e)) (constOn K ∅) O) := by
  obtain ⟨g₀, h₀⟩ := h
  refine (Nat.card_congr ((Equiv.mulLeft g₀).subtypeEquiv fun g ↦ ?_)).symm
  rw [← isTwisted_one]
  refine forall₂_congr fun e he ↦ ?_
  have h1 : twist (1 : Fin d → K) e = 1 := by
    obtain ⟨x, - | i⟩ := e
    · rfl
    · simp [twist, spaceTwist]
  have h2 := h₀ e he
  simp only [Equiv.coe_mulLeft, Pi.mul_apply]
  rw [h1, mul_one, ← h2, mul_right_comm]
  exact (mul_right_inj _).symm

/-- The number of the spins with a twist. -/
theorem card_isTwisted {γ : Fin d → K} {O : Finset (Bond d M T)} (h : IsCompatible γ O) :
    Nat.card {g // IsTwisted γ O g} =
      Nat.card (comp (fun e ↦ constOn K (ends e)) (constOn K ∅) O) := by
  simp only [isTwisted_iff]
  exact card_isLinkTwisted (isCompatible_iff.1 h)

/-! ### The sums over the spins -/

open scoped Classical in
/-- **The sum over the spins in space and time as a sum over the open bonds**, for
any twists of the bonds in space. -/
theorem pathSum_link_eq (c : (Fin d → ZMod M) × Fin d → K) (φ : ((Fin d → ZMod M) → K) → ℝ)
    {α β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    pathSum (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst c T φ (α / τ) (β / τ) =
      ((β / τ / Fintype.card K) ^ Fintype.card (Fin d → ZMod M)) ^ T *
        ∑ O : Finset (Bond d M T), (∏ e ∈ O, odds (Fintype.card K) α β τ e) *
          ∑ g : Vertex d M T → K with IsLinkTwisted c O g, φ fun y ↦ g (y, 0) := by
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  -- the weight of the spins
  set ind : Bond d M T → (Vertex d M T → K) → ℝ := fun e g ↦
    if g e.1 * linkTwist c e = g (e.1 + step e.2) then 1 else 0 with hind
  have h1 : ∀ g : Vertex d M T → K, (∏ i : ZMod T,
      ((∏ e, (1 + α / τ * bondInd (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst
        c e fun y ↦ g (y, i))) * ∏ y, ((if g (y, i) = g (y, i + 1) then 1 else 0) +
          β / τ / Fintype.card K))) =
      ((β / τ / Fintype.card K) ^ Fintype.card (Fin d → ZMod M)) ^ T *
        ∏ e : Bond d M T, (1 + odds (Fintype.card K) α β τ e * ind e g) := fun g ↦ by
    have h2 : ∀ (i : ZMod T) (y : Fin d → ZMod M),
        (if g (y, i) = g (y, i + 1) then (1 : ℝ) else 0) + β / τ / Fintype.card K =
          β / τ / Fintype.card K *
          (1 + odds (Fintype.card K) α β τ ((y, i), (none : Option (Fin d))) *
            ind ((y, i), none) g) := fun i y ↦ by
      have h3 : ((y, i) : Vertex d M T) + step none = (y, i + 1) := by
        refine Prod.ext ?_ rfl
        simp [step]
      simp only [hind, odds, ite_true, linkTwist, mul_one, h3]
      split_ifs
      · field_simp
        ring
      · simp
    have h4 : ∀ (i : ZMod T) (y : Fin d → ZMod M) (j : Fin d),
        bondInd (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst c (y, j)
          (fun y ↦ g (y, i)) = ind ((y, i), some j) g := fun i y j ↦ by
      have h3 : ((y, i) : Vertex d M T) + step (some j) = (y + Pi.single j 1, i) := by
        refine Prod.ext rfl ?_
        simp [step]
      simp only [hind, bondInd, spaceDst, linkTwist, h3]
      congr 1
    simp only [h2, prod_mul_distrib, prod_const, card_univ, ZMod.card]
    rw [mul_left_comm]
    congr 1
    rw [← prod_mul_distrib, Fintype.prod_prod_type, Fintype.prod_prod_type, prod_comm]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.prod_prod_type, ← prod_mul_distrib]
    refine prod_congr rfl fun y _ ↦ ?_
    rw [Fintype.prod_option, mul_comm]
    congr 1
    refine prod_congr rfl fun j _ ↦ ?_
    rw [h4]
    rfl
  -- the open bonds
  have h5 : ∀ g : Vertex d M T → K, ∏ e : Bond d M T,
      (1 + odds (Fintype.card K) α β τ e * ind e g) =
        ∑ O : Finset (Bond d M T), (∏ e ∈ O, odds (Fintype.card K) α β τ e) *
          if IsLinkTwisted c O g then 1 else 0 := fun g ↦ by
    rw [prod_one_add, powerset_univ]
    refine sum_congr rfl fun O _ ↦ ?_
    rw [prod_mul_distrib]
    congr 1
    simp only [hind, prod_ite_zero, prod_const_one]
    exact ite_congr rfl (fun _ ↦ rfl) fun _ ↦ rfl
  rw [pathSum]
  calc _ = ∑ g : Vertex d M T → K, φ (fun y ↦ g (y, 0)) *
        (((β / τ / Fintype.card K) ^ Fintype.card (Fin d → ZMod M)) ^ T *
          ∏ e : Bond d M T, (1 + odds (Fintype.card K) α β τ e * ind e g)) := by
        refine Fintype.sum_equiv ((Equiv.piComm _).trans (Equiv.curry _ _ _).symm) _ _ fun s ↦ ?_
        rw [← h1]
        rfl
    _ = _ := by
        simp only [h5, mul_sum, sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun O _ ↦ sum_congr rfl fun g _ ↦ ?_
        split_ifs <;> ring

open scoped Classical in
/-- **The sum with twists** has the clusters that fit the twists. -/
theorem pathSum_link (c : (Fin d → ZMod M) × Fin d → K) {α β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    pathSum (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst c T (fun _ ↦ 1) (α / τ)
        (β / τ) = ((β / τ / Fintype.card K) ^ Fintype.card (Fin d → ZMod M)) ^ T *
      ∑ O : Finset (Bond d M T), (if FitsTwist c O then 1 else 0) *
        clusterWeight K ends (odds (Fintype.card K) α β τ) ∅ O := by
  rw [pathSum_link_eq c _ hβ hτ]
  congr 1
  refine sum_congr rfl fun O _ ↦ ?_
  have h1 : (∑ g : Vertex d M T → K with IsLinkTwisted c O g, (1 : ℝ)) =
      Nat.card {g // IsLinkTwisted c O g} := by
    rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h1]
  split_ifs with h
  · rw [one_mul, clusterWeight, weight, card_isLinkTwisted h]
  · have : IsEmpty {g // IsLinkTwisted c O g} := ⟨fun g ↦ h ⟨g.val, g.property⟩⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, mul_zero, zero_mul]

open scoped Classical in
/-- The sum over the spins in space and time with the twists of the directions. -/
theorem pathSum_eq (γ : Fin d → K) (φ : ((Fin d → ZMod M) → K) → ℝ) {α β τ : ℝ} (hβ : 0 < β)
    (hτ : 0 < τ) :
    pathSum (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst (spaceTwist γ) T φ (α / τ) (β / τ) =
      ((β / τ / Fintype.card K) ^ Fintype.card (Fin d → ZMod M)) ^ T *
        ∑ O : Finset (Bond d M T), (∏ e ∈ O, odds (Fintype.card K) α β τ e) *
          ∑ g : Vertex d M T → K with IsTwisted γ O g, φ fun y ↦ g (y, 0) := by
  simp only [isTwisted_iff]
  exact pathSum_link_eq _ φ hβ hτ

open scoped Classical in
/-- **The sum with a twist** has the clusters that are compatible with the twist. -/
theorem pathSum_twist (γ : Fin d → K) {α β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    pathSum (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst (spaceTwist γ) T (fun _ ↦ 1) (α / τ)
        (β / τ) = ((β / τ / Fintype.card K) ^ Fintype.card (Fin d → ZMod M)) ^ T *
      ∑ O : Finset (Bond d M T), (if IsCompatible γ O then 1 else 0) *
        clusterWeight K ends (odds (Fintype.card K) α β τ) ∅ O := by
  simp only [isCompatible_iff]
  exact pathSum_link _ hβ hτ

open scoped Classical in
/-- The spins at two vertices that are not joined are equal for one of `q` configurations. -/
theorem card_pair_eq (O : Finset (Bond d M T)) (x y : Vertex d M T) :
    ((univ.filter fun g : Vertex d M T → K ↦ IsTwisted 1 O g ∧ g x = g y).card : ℝ) =
      (if Reach ends O {x} y then 1 else (Fintype.card K : ℝ)⁻¹) *
        Nat.card (comp (fun e ↦ constOn K (ends e)) (constOn K ∅) O) := by
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  set H := comp (fun e : Bond d M T ↦ constOn K (ends e)) (constOn K ∅) O with hH
  have h0 : (univ.filter fun g : Vertex d M T → K ↦ IsTwisted 1 O g ∧ g x = g y).card =
      Nat.card {g : H // g.val x = g.val y} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ⟨fun g ↦ ⟨⟨g.val, isTwisted_one.1 g.property.1⟩, g.property.2⟩,
      fun g ↦ ⟨g.val.val, isTwisted_one.2 g.val.property, g.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [h0]
  split_ifs with h
  · rw [one_mul]
    congr 1
    refine Nat.card_congr (Equiv.subtypeUnivEquiv fun g ↦ ?_)
    have h1 : ∀ v, Reach ends O {x} v → g.val v = g.val x := fun v hv ↦ by
      induction hv with
      | start hv => rw [mem_singleton.1 hv]
      | step _ he hu hv ih => exact ((mem_comp.1 g.property).2 _ he _ hv _ hu).trans ih
    exact (h1 y h).symm
  · let ψ : H →* K := (Pi.evalMonoidHom (fun _ ↦ K) x / Pi.evalMonoidHom (fun _ ↦ K) y).comp
      H.subtype
    have h1 : Function.Surjective ψ := fun k ↦ by
      refine ⟨⟨fun v ↦ if Reach ends O {x} v then k else 1, mem_comp.2
        ⟨fun u hu ↦ absurd hu (notMem_empty u), fun e he u hu v hv ↦ ?_⟩⟩, ?_⟩
      · have h2 : Reach ends O {x} u ↔ Reach ends O {x} v :=
          ⟨fun h ↦ h.step he hu hv, fun h ↦ h.step he hv hu⟩
        exact ite_congr (propext h2) (fun _ ↦ rfl) fun _ ↦ rfl
      · change (if Reach ends O {x} x then k else 1) / (if Reach ends O {x} y then k else 1) = k
        rw [ite_eq_left (.start (mem_singleton_self x)), ite_eq_right h, div_one]
    have h2 : Nat.card {g : H // g.val x = g.val y} = Nat.card ψ.ker :=
      Nat.card_congr (Equiv.subtypeEquivRight fun g ↦ by
        rw [MonoidHom.mem_ker]
        exact div_eq_one.symm)
    have h3 := Subgroup.card_mul_index ψ.ker
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 h1, Subgroup.card_top,
      Nat.card_eq_fintype_card (α := K)] at h3
    rw [h2, ← h3]
    push_cast
    field_simp

open scoped Classical in
/-- **The mean of `1{s_x = s_y}`** for the ends of a bond. -/
theorem pathSum_bond {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) (y : Fin d → ZMod M)
    (i : Fin d) :
    pathSum (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst (spaceTwist (1 : Fin d → K)) T
        (bondInd (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst (spaceTwist 1) (y, i)) (α / τ)
          (β / τ) =
      ((Fintype.card K : ℝ)⁻¹ + (1 - (Fintype.card K : ℝ)⁻¹) *
        joinedProb K d M T (Fintype.card K) α β τ (some i) (y, 0)) *
      pathSum (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst (spaceTwist (1 : Fin d → K)) T
        (fun _ ↦ 1) (α / τ) (β / τ) := by
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have hZ : 0 < ∑ O : Finset (Bond d M T),
      clusterWeight K ends (odds (Fintype.card K) α β τ) ∅ O :=
    sum_pos (fun O _ ↦ clusterWeight_pos (odds_pos hq hα hβ hτ) ∅ O) univ_nonempty
  have h1 : ∀ O : Finset (Bond d M T), IsCompatible (1 : Fin d → K) O := fun O ↦
    ⟨1, isTwisted_one.2 (Subgroup.one_mem _)⟩
  rw [pathSum_twist (T := T) 1 hβ hτ, pathSum_eq (T := T) 1 _ hβ hτ]
  simp only [h1, ite_true, one_mul]
  rw [mul_left_comm]
  congr 1
  have h2 : joinedProb K d M T (Fintype.card K) α β τ (some i) (y, 0) *
      ∑ O : Finset (Bond d M T), clusterWeight K ends (odds (Fintype.card K) α β τ) ∅ O =
        ∑ O : Finset (Bond d M T),
          (if Reach ends O {(y, 0)} ((y, 0) + step (some i)) then 1 else 0) *
          clusterWeight K ends (odds (Fintype.card K) α β τ) ∅ O := by
    rw [joinedProb, mean, div_mul_cancel₀ _ hZ.ne']
  rw [add_mul, mul_assoc, h2, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun O _ ↦ ?_
  have h3 : ((y, 0) : Vertex d M T) + step (some i) = (y + Pi.single i 1, 0) := by
    refine Prod.ext rfl ?_
    simp [step]
  have h4 : (∑ g : Vertex d M T → K with IsTwisted 1 O g,
      bondInd (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst (spaceTwist 1) (y, i)
        fun y ↦ g (y, 0)) =
      (univ.filter fun g : Vertex d M T → K ↦ IsTwisted 1 O g ∧
        g (y, 0) = g ((y, 0) + step (some i))).card := by
    rw [← filter_filter, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun g _ ↦ ?_
    have h5 : spaceTwist (1 : Fin d → K) (y, i) = (1 : K) := by simp [spaceTwist]
    simp only [bondInd, h5, mul_one, spaceDst, h3]
    split_ifs <;> simp
  rw [h4, card_pair_eq, clusterWeight, weight]
  split_ifs <;> ring

end LGT.SpaceTime

end
