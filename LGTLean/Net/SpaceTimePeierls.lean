/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PlaneContours
import LGTLean.Net.SpaceTimeTorus

/-!
# Long connections at strong coupling, uniformly in the number of time steps

The random clusters on the torus in space and time of `LGTLean/Net/SpaceTimeTorus.lean`, `r` time
steps in a unit of time, in at least one dimension of space. If `β` is small and `α` is large, then
for every `n` and every `r` there are tori on which a vertex is joined to the distance `n` with a
probability of at least `1/2` (`LGT.SpaceTime.half_le_curveProb`). The bounds for `α` and `β`
do not depend on `n` and `r`.

*Proof.* Take the vertices in a plane of space and time and divide the time into blocks of `r`
steps. This gives a periodic square lattice. A *column* is bad if one of its `r` bonds in time is
closed; the probability is at most `r · |G| β/(q r)`. The `r` bonds in space between two
neighbouring columns are bad if all are closed; the probability is at most
`(1 + α/(r |G|))^{-r} ≤ |G|/α`. Both do not depend on `r`, and bounds of this kind hold for any
number of disjoint sets, given all others. If two neighbouring vertices of the square lattice are
not joined to each other, then one of at most three such sets is bad. So Peierls' bound
(`LGT.sum_separated_le`) applies.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset LGT.Clusters LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.RandomCluster

/-! ### Closed elements -/

theorem sum_biUnion_le_sum {ι Ω : Type*} [DecidableEq Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω)
    (s : Finset ι) (t : ι → Finset Ω) : ∑ ω ∈ s.biUnion t, ρ ω ≤ ∑ i ∈ s, ∑ ω ∈ t i, ρ ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have h := sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := ρ)
    linarith [sum_nonneg fun ω (_ : ω ∈ t i ∩ s.biUnion t) ↦ hρ ω]

variable {𝒢 : Type*} [CommGroup 𝒢] [Finite 𝒢] {E : Type*} [Fintype E] [DecidableEq E]
  {K : E → Subgroup 𝒢} {D : Subgroup 𝒢} {a : E → ℝ} {Q : ℕ}

theorem card_comp_le (hK : ∀ e, (K e).index ≤ Q) (e : E) (O : Finset E) :
    Nat.card (comp K D O) ≤ Q * Nat.card (comp K D (insert e O)) := by
  have h1 := card_mul_card_le (H := comp K D O) (H' := K e) (K := ⊤) le_top le_top
  have h2 : comp K D O ⊓ K e = comp K D (insert e O) := by
    ext g
    simp only [Subgroup.mem_inf, mem_comp, mem_insert, forall_eq_or_imp]
    tauto
  rw [h2, Subgroup.card_top, ← Subgroup.card_mul_index (K e)] at h1
  have h3 : 0 < Nat.card (K e) := Nat.card_pos
  refine Nat.le_of_mul_le_mul_right (h1.trans ?_) h3
  calc _ = (K e).index * Nat.card (comp K D (insert e O)) * Nat.card (K e) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hK e))

theorem weight_le_insert (ha : ∀ e, 0 < a e) (hK : ∀ e, (K e).index ≤ Q) {e : E} {O : Finset E}
    (he : e ∉ O) : a e * weight K a D O ≤ Q * weight K a D (insert e O) := by
  rw [weight, weight, prod_insert he]
  have h1 : (Nat.card (comp K D O) : ℝ) ≤ Q * Nat.card (comp K D (insert e O)) := by
    exact_mod_cast card_comp_le hK e O
  have h2 : 0 ≤ a e * ∏ e ∈ O, a e := mul_nonneg (ha e).le (prod_nonneg fun e _ ↦ (ha e).le)
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

theorem eventWeight_notMem_le (ha : ∀ e, 0 < a e) (hK : ∀ e, (K e).index ≤ Q)
    {P : Finset E → Prop} {e : E} (hP : IsFree P e) :
    a e * eventWeight K a D (fun O ↦ P O ∧ ¬e ∈ O) ≤ Q * eventWeight K a D fun O ↦ P O ∧ e ∈ O := by
  classical
  simp only [eventWeight]
  rw [mul_sum, mul_sum]
  refine (sum_le_sum fun O hO ↦ weight_le_insert ha hK (mem_filter.1 hO).2.2).trans
    (le_of_eq ?_)
  refine sum_nbij' (fun O ↦ insert e O) (fun O ↦ O.erase e) ?_ ?_ ?_ ?_ ?_
  · intro O hO
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hO
    exact mem_filter.2 ⟨mem_univ _, (hP O).2 h1, mem_insert_self e O⟩
  · intro O hO
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hO
    refine mem_filter.2 ⟨mem_univ _, ?_, notMem_erase e O⟩
    rwa [← hP, insert_erase h2]
  · intro O hO
    exact erase_insert (mem_filter.1 hO).2.2
  · intro O hO
    exact insert_erase (mem_filter.1 hO).2.2
  · intro O hO
    rfl

/-- **One element is closed** with at most the probability `Q/(Q + a_e)`, whatever the others. -/
theorem eventWeight_notMem_le_mul (ha : ∀ e, 0 < a e) (hK : ∀ e, (K e).index ≤ Q)
    {P : Finset E → Prop} {e : E} (hP : IsFree P e) :
    eventWeight K a D (fun O ↦ P O ∧ ¬e ∈ O) ≤ Q / (Q + a e) * eventWeight K a D P := by
  have h1 := eventWeight_notMem_le (D := D) ha hK hP
  have h2 := eventWeight_split (K := K) (a := a) (D := D) P fun O ↦ e ∈ O
  have h3 : 0 < (Q : ℝ) + a e := add_pos_of_nonneg_of_pos (Nat.cast_nonneg Q) (ha e)
  rw [div_mul_eq_mul_div, le_div_iff₀ h3, h2]
  linarith

/-- **Not all elements of `F` are open.** -/
theorem sum_not_subset_le (ha : ∀ e, 0 < a e) (hK : ∀ e, (K e).index ≤ Q)
    {P : Finset E → Prop} (F : Finset E) (hP : ∀ e ∈ F, IsFree P e) :
    eventWeight K a D (fun O ↦ P O ∧ ¬F ⊆ O) ≤
      (∑ e ∈ F, Q / (Q + a e)) * eventWeight K a D P := by
  classical
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum fun e he ↦ eventWeight_notMem_le_mul (D := D) ha hK (hP e he))
  simp only [eventWeight]
  refine (sum_le_sum_of_subset_of_nonneg (t := F.biUnion fun e ↦
    univ.filter fun O ↦ P O ∧ ¬e ∈ O) ?_ fun O _ _ ↦ (weight_pos ha O).le).trans
      (sum_biUnion_le_sum (fun O ↦ (weight_pos ha O).le) _ _)
  intro O hO
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hO
  obtain ⟨e, he, he'⟩ := not_subset.1 h2
  exact mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨mem_univ _, h1, he'⟩⟩

/-- **All elements of `F` are closed.** -/
theorem sum_closed_le (ha : ∀ e, 0 < a e) (hK : ∀ e, (K e).index ≤ Q)
    {P : Finset E → Prop} (F : Finset E) (hP : ∀ e ∈ F, IsFree P e) :
    eventWeight K a D (fun O ↦ P O ∧ Disjoint F O) ≤
      (∏ e ∈ F, Q / (Q + a e)) * eventWeight K a D P := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert e F he ih =>
    have ih := ih fun e' h ↦ hP e' (mem_insert_of_mem h)
    have hfree : IsFree (fun O ↦ P O ∧ Disjoint F O) e := fun O ↦
      and_congr (hP e (mem_insert_self e F) O) (by
        rw [disjoint_insert_right]
        exact and_iff_right he)
    have h3 : eventWeight K a D (fun O ↦ P O ∧ Disjoint (insert e F) O) =
        eventWeight K a D fun O ↦ (P O ∧ Disjoint F O) ∧ ¬e ∈ O := eventWeight_congr fun O ↦ by
      rw [disjoint_insert_left]
      tauto
    rw [h3, prod_insert he, mul_assoc]
    exact (eventWeight_notMem_le_mul ha hK hfree).trans (mul_le_mul_of_nonneg_left ih
      (div_nonneg (Nat.cast_nonneg Q) (add_nonneg (Nat.cast_nonneg Q) (ha e).le)))

/-- **Many events on disjoint sets.** If every event `A i` depends on the elements of `F i` only,
and has at most the probability `u` given all others, then all `A i`, `i ∈ I`, occur with at most
the probability `u^{|I|}`. -/
theorem sum_forall_le {ι : Type*} {F : ι → Finset E}
    {A : ι → Finset E → Prop} {u : ℝ} (hu : 0 ≤ u)
    (hF : ∀ i j, i ≠ j → Disjoint (F i) (F j)) (hA : ∀ i, ∀ e ∉ F i, IsFree (A i) e)
    (h : ∀ i, ∀ P : Finset E → Prop, (∀ e ∈ F i, IsFree P e) →
      eventWeight K a D (fun O ↦ P O ∧ A i O) ≤ u * eventWeight K a D P) (I : Finset ι) :
    eventWeight K a D (fun O ↦ ∀ i ∈ I, A i O) ≤ u ^ I.card * eventWeight K a D fun _ ↦ True := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    have h1 : eventWeight K a D (fun O ↦ ∀ j ∈ insert i I, A j O) =
        eventWeight K a D fun O ↦ (∀ j ∈ I, A j O) ∧ A i O := eventWeight_congr fun O ↦ by
      rw [forall_mem_insert]
      tauto
    rw [h1, card_insert_of_notMem hi, pow_succ', mul_assoc]
    refine (h i _ fun e he O ↦ forall₂_congr fun j hj ↦ hA j e ?_ O).trans
      (mul_le_mul_of_nonneg_left ih hu)
    exact fun h' ↦ disjoint_left.1 (hF i j fun hij ↦ hi (hij ▸ hj)) he h'

end LGT.RandomCluster

namespace LGT.HomogeneousClusters

variable {V : Type*} {G : Type*} [CommGroup G] [Finite G]

theorem index_constOn_le [Finite V] {B : Finset V} {u v : V}
    (hB : ∀ x ∈ B, x = u ∨ x = v) :
    (constOn G B).index ≤ Nat.card G := by
  let φ : (V → G) →* G := Pi.evalMonoidHom (fun _ ↦ G) u / Pi.evalMonoidHom (fun _ ↦ G) v
  have h1 : φ.ker ≤ constOn G B := fun g hg ↦ by
    have h2 : g u = g v := div_eq_one.1 (MonoidHom.mem_ker.1 hg)
    intro x hx y hy
    have h3 : ∀ x ∈ B, g x = g v := fun x hx ↦ by
      rcases hB x hx with rfl | rfl
      exacts [h2, rfl]
    rw [h3 x hx, h3 y hy]
  refine (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    (Subgroup.index_dvd_of_le h1)).trans ?_
  rw [Subgroup.index_ker]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

end LGT.HomogeneousClusters

namespace LGT.SpaceTime

/-! ### Walls between blocks -/

section Walls

variable {L : ℕ} [NeZero L]

/-- The set at a link that can be bad: the column above a vertex for a link in time, and the bonds
between two columns for a link in space. A link is a wall only if one of these is bad. -/
def wallCauses (l : PlaneLink L) : Finset (PlaneLink L) :=
  if l.2 then {l} else {l, (l.1, true), ((l.1.1 + 1, l.1.2), true)}

/-- The links that have `j` as a cause. -/
def causeWalls (j : PlaneLink L) : Finset (PlaneLink L) :=
  if j.2 then {j, (j.1, false), ((j.1.1 - 1, j.1.2), false)} else {j}

theorem mem_causeWalls {l j : PlaneLink L} (h : j ∈ wallCauses l) : l ∈ causeWalls j := by
  obtain ⟨⟨x, y⟩, b⟩ := l
  cases b
  · simp only [wallCauses, Bool.false_eq_true, ite_false, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> simp [causeWalls]
  · simp only [wallCauses, ite_true, mem_singleton] at h
    subst h
    simp [causeWalls]

theorem card_wallCauses_le (l : PlaneLink L) : (wallCauses l).card ≤ 3 := by
  rw [wallCauses]
  split_ifs
  exacts [by simp, card_le_three]

theorem card_causeWalls_le (l : PlaneLink L) : (causeWalls l).card ≤ 3 := by
  rw [causeWalls]
  split_ifs
  exacts [card_le_three, by simp]

/-- **Walls are improbable** if their causes are. -/
theorem sum_walls_le {Ω : Type*} [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω)
    {A : Ω → ZMod L × ZMod L → Prop} {B : PlaneLink L → Ω → Prop} {v : ℝ} (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1)
    (hAB : ∀ ω, ∀ l ∈ planeWalls (A ω), ∃ j ∈ wallCauses l, B j ω)
    (hB : ∀ I : Finset (PlaneLink L), (open scoped Classical in
      ∑ ω with ∀ j ∈ I, B j ω, ρ ω) ≤ (v ^ 3) ^ I.card) (Q : Finset (PlaneLink L)) :
    (open scoped Classical in ∑ ω with Q ⊆ planeWalls (A ω), ρ ω) ≤ (8 * v) ^ Q.card := by
  classical
  set N := Q.biUnion wallCauses with hN
  have hNc : N.card ≤ 3 * Q.card := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 3 fun l _ ↦ card_wallCauses_le l).trans ?_)
    rw [smul_eq_mul, mul_comm]
  set 𝒥 := N.powerset.filter fun I ↦ Q.card ≤ 3 * I.card with h𝒥
  have hsub : (univ.filter fun ω ↦ Q ⊆ planeWalls (A ω)) ⊆
      𝒥.biUnion fun I ↦ univ.filter fun ω ↦ ∀ j ∈ I, B j ω := fun ω hω ↦ by
    have hω := (mem_filter.1 hω).2
    refine mem_biUnion.2 ⟨N.filter fun j ↦ B j ω, mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _),
      ?_⟩, mem_filter.2 ⟨mem_univ _, fun j hj ↦ (mem_filter.1 hj).2⟩⟩
    have h1 : Q ⊆ (N.filter fun j ↦ B j ω).biUnion causeWalls := fun l hl ↦ by
      obtain ⟨j, hj, hjB⟩ := hAB ω l (hω hl)
      exact mem_biUnion.2 ⟨j, mem_filter.2 ⟨mem_biUnion.2 ⟨l, hl, hj⟩, hjB⟩, mem_causeWalls hj⟩
    refine (card_le_card h1).trans (card_biUnion_le.trans
      ((sum_le_card_nsmul _ _ 3 fun l _ ↦ card_causeWalls_le l).trans ?_))
    rw [smul_eq_mul, mul_comm]
  refine (sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦ hρ ω).trans
    ((sum_biUnion_le_sum hρ _ _).trans ?_)
  have h2 : ∀ I ∈ 𝒥, ∑ ω with ∀ j ∈ I, B j ω, ρ ω ≤ v ^ Q.card := fun I hI ↦ by
    refine (hB I).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hv0 hv1 (mem_filter.1 hI).2
  refine (sum_le_card_nsmul _ _ _ h2).trans ?_
  rw [nsmul_eq_mul, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hv0 _)
  have h3 : 𝒥.card ≤ 8 ^ Q.card := by
    refine (card_filter_le _ _).trans ?_
    rw [card_powerset, show 8 = 2 ^ 3 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) hNc
  exact_mod_cast h3

end Walls

/-! ### The blocks -/

section Blocks

variable {d L r : ℕ} [NeZero L] [NeZero r] (i₀ : Fin d)

theorem val_mul_cast (a : ℕ) : (((a : ZMod L).val * r : ℕ) : ZMod (L * r)) = (a * r : ℕ) := by
  rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff']
  conv_rhs => rw [← Nat.mod_add_div a L, add_mul, mul_right_comm, Nat.add_mul_mod_self_left]

/-- The vertex with the number `i` in the column above `p`. -/
def columnVertex (p : ZMod L × ZMod L) (i : ℕ) : Vertex d L (L * r) :=
  (Pi.single i₀ p.1, (p.2.val * r + i : ℕ))

theorem columnVertex_top (p : ZMod L × ZMod L) :
    columnVertex (r := r) i₀ p r = columnVertex i₀ (p.1, p.2 + 1) 0 := by
  have h1 : p.2 + 1 = ((p.2.val + 1 : ℕ) : ZMod L) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [columnVertex, columnVertex, add_zero, h1, val_mul_cast, add_one_mul]

theorem step_columnVertex (p : ZMod L × ZMod L) (i : ℕ) :
    columnVertex (r := r) i₀ p i + step none = columnVertex i₀ p (i + 1) := by
  refine Prod.ext ?_ ?_
  · simp [columnVertex, step]
  · simp [columnVertex, step, add_assoc]

theorem side_columnVertex (p : ZMod L × ZMod L) (i : ℕ) :
    columnVertex (r := r) i₀ p i + step (some i₀) = columnVertex i₀ (p.1 + 1, p.2) i := by
  refine Prod.ext ?_ ?_
  · simp [columnVertex, step, Pi.single_add]
  · simp [columnVertex, step]

theorem columnVertex_inj {p p' : ZMod L × ZMod L} {i i' : ℕ} (hi : i < r) (hi' : i' < r)
    (h : columnVertex (r := r) i₀ p i = columnVertex i₀ p' i') : p = p' ∧ i = i' := by
  have h1 : p.1 = p'.1 := Pi.single_injective (M := fun _ ↦ ZMod L) i₀ (congrArg Prod.fst h)
  have hlt : ∀ (a : ZMod L) (i : ℕ), i < r → a.val * r + i < L * r := fun a i hi ↦ by
    have := Nat.mul_le_mul_right r (ZMod.val_lt a)
    rw [Nat.succ_mul] at this
    omega
  have h2 := congrArg ZMod.val (congrArg Prod.snd h)
  change ((p.2.val * r + i : ℕ) : ZMod (L * r)).val = ((p'.2.val * r + i' : ℕ) : ZMod (L * r)).val
    at h2
  rw [ZMod.val_cast_of_lt (hlt _ _ hi), ZMod.val_cast_of_lt (hlt _ _ hi')] at h2
  have h3 := congrArg (· % r) h2
  have h4 := congrArg (· / r) h2
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at h3
  have h5 : 0 < r := NeZero.pos r
  rw [mul_comm, mul_comm p'.2.val] at h4
  simp only [Nat.mul_add_div h5, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hi', add_zero] at h4
  exact ⟨Prod.ext h1 (ZMod.val_injective _ h4), h3⟩

/-- The bonds of a column, and those between a column and the next one. -/
def blockBonds (j : PlaneLink L) : Finset (Bond d L (L * r)) :=
  (range r).image fun i ↦ (columnVertex i₀ j.1 i, if j.2 then none else some i₀)

theorem mem_blockBonds {j : PlaneLink L} {e : Bond d L (L * r)} : e ∈ blockBonds i₀ j ↔
    ∃ i < r, (columnVertex i₀ j.1 i, if j.2 then none else some i₀) = e := by
  simp [blockBonds]

theorem disjoint_blockBonds {j j' : PlaneLink L} (h : j ≠ j') :
    Disjoint (blockBonds (r := r) i₀ j) (blockBonds i₀ j') := by
  refine disjoint_left.2 fun e he he' ↦ h ?_
  obtain ⟨i, hi, rfl⟩ := (mem_blockBonds i₀).1 he
  obtain ⟨i', hi', h'⟩ := (mem_blockBonds i₀).1 he'
  have h1 := columnVertex_inj i₀ hi' hi (congrArg Prod.fst h')
  have h2 := congrArg Prod.snd h'
  refine Prod.ext h1.1.symm ?_
  cases hj : j.2 <;> cases hj' : j'.2 <;> simp_all

theorem sum_blockBonds (j : PlaneLink L) (f : Bond d L (L * r) → ℝ) : ∑ e ∈ blockBonds i₀ j, f e =
    ∑ i ∈ range r, f (columnVertex i₀ j.1 i, if j.2 then none else some i₀) :=
  sum_image fun _ hi _ hi' h ↦
    (columnVertex_inj i₀ (mem_range.1 hi) (mem_range.1 hi') (congrArg Prod.fst h)).2

theorem prod_blockBonds (j : PlaneLink L) (f : Bond d L (L * r) → ℝ) :
    ∏ e ∈ blockBonds i₀ j, f e =
      ∏ i ∈ range r, f (columnVertex i₀ j.1 i, if j.2 then none else some i₀) :=
  prod_image fun _ hi _ hi' h ↦
    (columnVertex_inj i₀ (mem_range.1 hi) (mem_range.1 hi') (congrArg Prod.fst h)).2

/-- A column is bad if a bond is closed, a pair of neighbouring columns if all bonds are. -/
def IsBadBlock (j : PlaneLink L) (O : Finset (Bond d L (L * r))) : Prop :=
  if j.2 then ¬blockBonds i₀ j ⊆ O else Disjoint (blockBonds i₀ j) O

theorem isFree_isBadBlock (j : PlaneLink L) {e : Bond d L (L * r)} (he : e ∉ blockBonds i₀ j) :
    IsFree (IsBadBlock i₀ j) e := fun O ↦ by
  unfold IsBadBlock
  split_ifs
  · rw [subset_insert_iff_of_notMem he]
  · rw [disjoint_insert_right]
    exact and_iff_right he

theorem reach_iff {O : Finset (Bond d L (L * r))} {b : Finset (Vertex d L (L * r))}
    {e : Bond d L (L * r)} (he : e ∈ O) : Reach ends O b e.1 ↔ Reach ends O b (e.1 + step e.2) :=
  ⟨fun h ↦ h.step he (mem_ends.2 (.inl rfl)) (mem_ends.2 (.inr rfl)),
    fun h ↦ h.step he (mem_ends.2 (.inr rfl)) (mem_ends.2 (.inl rfl))⟩

theorem reach_column {O : Finset (Bond d L (L * r))} {b : Finset (Vertex d L (L * r))}
    {p : ZMod L × ZMod L} (h : blockBonds i₀ (p, true) ⊆ O) {i : ℕ} (hi : i ≤ r) :
    Reach ends O b (columnVertex i₀ p 0) ↔ Reach ends O b (columnVertex i₀ p i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ih (by omega), ← step_columnVertex]
    exact reach_iff (e := (columnVertex i₀ p i, none))
      (h ((mem_blockBonds i₀).2 ⟨i, by omega, rfl⟩))

/-- **A wall has a bad block.** -/
theorem exists_isBadBlock {O : Finset (Bond d L (L * r))} {b : Finset (Vertex d L (L * r))}
    {l : PlaneLink L} (hl : l ∈ planeWalls fun p ↦ Reach ends O b (columnVertex i₀ p 0)) :
    ∃ j ∈ wallCauses l, IsBadBlock i₀ j O := by
  rw [mem_planeWalls] at hl
  by_contra! h
  refine hl ?_
  obtain ⟨p, b'⟩ := l
  cases b'
  · have h1 : blockBonds i₀ (p, true) ⊆ O := by
      simpa [IsBadBlock] using h (p, true) (by simp [wallCauses])
    have h2 : blockBonds i₀ ((p.1 + 1, p.2), true) ⊆ O := by
      simpa [IsBadBlock] using h ((p.1 + 1, p.2), true) (by simp [wallCauses])
    have h3 : ¬Disjoint (blockBonds i₀ (p, false)) O := by
      simpa [IsBadBlock] using h (p, false) (by simp [wallCauses])
    obtain ⟨e, he, heO⟩ := not_disjoint_iff.1 h3
    obtain ⟨i, hi, rfl⟩ := (mem_blockBonds i₀).1 he
    have h4 := reach_iff (b := b) heO
    simp only [Bool.false_eq_true, ite_false] at h4
    rw [side_columnVertex] at h4
    simp only [planeDst, Bool.false_eq_true, ite_false]
    rw [reach_column i₀ h1 hi.le, reach_column i₀ h2 hi.le]
    exact h4
  · have h1 : blockBonds i₀ (p, true) ⊆ O := by
      simpa [IsBadBlock] using h (p, true) (by simp [wallCauses])
    simp only [planeDst, ite_true]
    rw [reach_column i₀ h1 le_rfl, columnVertex_top]

/-- **The probability of a bad block**, given all others, does not depend on `r`. -/
theorem sum_isBadBlock_le {G : Type*} [CommGroup G] [Finite G] {q α β u : ℝ} (hq : 0 < q)
    (hα : 0 < α) (hβ : 0 < β) (h1 : Nat.card G * β ≤ u * q) (h2 : Nat.card G ≤ u * α)
    {D : Subgroup (Vertex d L (L * r) → G)} (j : PlaneLink L)
    (P : Finset (Bond d L (L * r)) → Prop) (hP : ∀ e ∈ blockBonds i₀ j, IsFree P e) :
    eventWeight (fun e ↦ constOn G (ends e)) (odds q α β r) D (fun O ↦ P O ∧ IsBadBlock i₀ j O) ≤
      u * eventWeight (fun e ↦ constOn G (ends e)) (odds q α β r) D P := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  have hQ : (0 : ℝ) < Nat.card G := Nat.cast_pos.2 Nat.card_pos
  have ha : ∀ e : Bond d L (L * r), 0 < odds q α β r e := odds_pos hq hα hβ hr
  have hK : ∀ e : Bond d L (L * r), (constOn G (ends e)).index ≤ Nat.card G := fun e ↦
    index_constOn_le fun x hx ↦ mem_ends.1 hx
  have h0 := eventWeight_nonneg (K := fun e ↦ constOn G (ends e)) (D := D) ha P
  obtain ⟨p, b⟩ := j
  cases b
  · refine le_trans (le_of_eq (eventWeight_congr fun O ↦ by simp [IsBadBlock]))
      ((sum_closed_le ha hK _ hP).trans (mul_le_mul_of_nonneg_right ?_ h0))
    rw [prod_blockBonds]
    simp only [odds, Bool.false_eq_true, ite_false, reduceCtorEq, prod_const, card_range]
    have h3 := one_add_mul_le_pow (a := α / (r * Nat.card G)) (by
      have : 0 < α / (r * Nat.card G) := by positivity
      linarith) r
    have h4 : (r : ℝ) * (α / (r * Nat.card G)) = α / Nat.card G := by field_simp
    have h5 : (Nat.card G : ℝ) / (Nat.card G + α / r) = (1 + α / (r * Nat.card G))⁻¹ := by
      field_simp
    rw [h5, inv_pow]
    rw [h4] at h3
    refine (inv_anti₀ (by positivity) (show α / Nat.card G ≤ _ by linarith)).trans ?_
    rw [inv_div, div_le_iff₀ hα]
    exact h2
  · refine le_trans (le_of_eq (eventWeight_congr fun O ↦ by simp [IsBadBlock]))
      ((sum_not_subset_le ha hK _ hP).trans (mul_le_mul_of_nonneg_right ?_ h0))
    rw [sum_blockBonds]
    simp only [odds, ite_true, sum_const, card_range, nsmul_eq_mul]
    have h3 : (Nat.card G : ℝ) / (Nat.card G + q * r / β) ≤ Nat.card G / (q * r / β) :=
      div_le_div_of_nonneg_left hQ.le (by positivity) (by linarith)
    refine (mul_le_mul_of_nonneg_left h3 hr.le).trans ?_
    rw [show (r : ℝ) * (Nat.card G / (q * r / β)) = Nat.card G * β / q by field_simp,
      div_le_iff₀ hq]
    exact h1

/-- **Long connections at strong coupling**, uniformly in the number of the time steps, the distance
and the torus, in every dimension `d ≥ 1` of space. -/
theorem half_le_curveProb {G : Type*} [CommGroup G] [Finite G] {q α β t v : ℝ} (hd : 1 ≤ d)
    (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) (hv0 : 0 ≤ v) (hv : 2048 * Real.exp 1 * v ≤ 1)
    (h1 : Nat.card G * (β * Real.exp (-t)) ≤ v ^ 3 * q)
    (h2 : Nat.card G ≤ v ^ 3 * (α * Real.exp t)) {n : ℕ} (hn : 2 * n ≤ L) :
    1 / 2 ≤ curveProb G d L (L * r) q α β r n t := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  have hα' := mul_pos hα (Real.exp_pos t)
  have hβ' := mul_pos hβ (Real.exp_pos (-t))
  set a : Bond d L (L * r) → ℝ := odds q (α * Real.exp t) (β * Real.exp (-t)) r with ha'
  have ha : ∀ e, 0 < a e := odds_pos hq hα' hβ' hr
  set K : Bond d L (L * r) → Subgroup (Vertex d L (L * r) → G) := fun e ↦ constOn G (ends e)
  set D : Subgroup (Vertex d L (L * r) → G) := constOn G ∅
  set Z := eventWeight K a D fun _ ↦ True with hZ
  have hZ0 : 0 < Z := eventWeight_true_pos ha
  set x : Vertex d L (L * r) := columnVertex i₀ (n, 0) 0 with hx
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hv1 : v ≤ 1 := by nlinarith
  -- all blocks of a set are bad
  have hB : ∀ I : Finset (PlaneLink L), ∑ O with ∀ j ∈ I, IsBadBlock i₀ j O,
      weight K a D O / Z ≤ (v ^ 3) ^ I.card := fun I ↦ by
    rw [← sum_div, div_le_iff₀ hZ0]
    have h3 := sum_forall_le (K := K) (D := D) (a := a) (pow_nonneg hv0 3)
      (fun j j' ↦ disjoint_blockBonds i₀) (fun j e he ↦ isFree_isBadBlock i₀ j he)
      (fun j P hP ↦ sum_isBadBlock_le i₀ hq hα' hβ' h1 h2 j P hP) I
    simpa only [eventWeight, hZ] using h3
  have hρ : ∀ O, 0 ≤ weight K a D O / Z := fun O ↦ div_nonneg (weight_pos ha O).le hZ0.le
  -- Peierls
  have h3 := sum_separated_le hρ (A := fun O p ↦ Reach ends O {x} (columnVertex i₀ p 0))
    (s := 8 * v) (by positivity) (by linarith)
    (fun Q ↦ by
      have := sum_walls_le hρ (A := fun O p ↦ Reach ends O {x} (columnVertex i₀ p 0)) hv0 hv1
        (fun O l hl ↦ exists_isBadBlock i₀ hl) hB Q
      convert this) 0 0 (m := n) (by omega)
  have h4 : columnVertex (r := r) i₀ ((0 : ZMod L), (0 : ZMod L)) 0 = 0 := by
    simp [columnVertex]
  have h5 : eventWeight K a D (fun O ↦ ¬Reach ends O {x} 0) ≤ 1 / 2 * Z := by
    rw [← div_le_iff₀ hZ0, eventWeight, sum_div]
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun O hO ↦ ?_) fun O _ _ ↦ hρ O)
      (h3.trans (by linarith))
    have h6 : ¬Reach ends O {x} 0 := by simpa only [mem_filter, mem_univ, true_and] using hO
    refine mem_filter.2 ⟨mem_univ _, fun h7 ↦ h6 ?_⟩
    rw [h4, zero_add] at h7
    exact h7.2 (.start (mem_singleton_self x))
  have h6 := eventWeight_split (K := K) (a := a) (D := D) (fun _ ↦ True) fun O ↦ Reach ends O {x} 0
  simp only [true_and] at h6
  rw [← hZ] at h6
  -- the vertex `x` is far away
  have hfar : x ∈ far (dist (r : ℝ)) (0 : Vertex d L (L * r)) n := by
    rw [mem_far, dist_comm, dist, sub_zero, len]
    refine le_max_of_le_left (Nat.cast_le.2 ?_)
    refine le_trans (le_of_eq ?_) (le_sup (f := fun i ↦ (x.1 i).valMinAbs.natAbs) (mem_univ i₀))
    simp only [hx, columnVertex, Pi.single_eq_same]
    rw [ZMod.valMinAbs_natCast_of_le_half (by omega), Int.natAbs_natCast]
  have h7 := mean_le_mean (G := G) (S := ends) ha
    (empty_subset (far (dist (r : ℝ)) (0 : Vertex d L (L * r)) (2 * n)))
    (reach_nonneg (S := ends) (far (dist (r : ℝ)) (0 : Vertex d L (L * r)) n) 0)
    (monotone_reach _ _)
  refine le_trans ?_ h7
  rw [clusterWeight, mean_event, le_div_iff₀ hZ0]
  refine le_trans ?_ (eventWeight_mono ha fun O (h : Reach ends O {x} 0) ↦
    Reach.mono_start (singleton_subset_iff.2 hfar) h)
  linarith

end Blocks

end LGT.SpaceTime

end
