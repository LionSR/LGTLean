/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryTwoTimes
import LGTLean.Net.ProductBlocks

/-!
# Cuts and marks in the histories of a lattice gauge theory

The closed histories of `LGTLean/Examples/HistoryChessboard.lean`. Expand the factor
`x + 1{the value of e does not change}` of each link and step, and the factor `1 + (w ^ 4 - 1)` of
each flat plaquette and time. This gives a joint law (`LGT.HistoryCells.jointWeight`) of the values
`g` of the links, a set `K` of *cuts* (a link and a step), and a set `M` of *marks* (a flat
plaquette and a time). Given `g`, all cuts and marks are independent.

A cell is

* *calm* (`LGT.HistoryCells.IsCalm`) if it is ordered, no link of it has a cut in the slab, and it
  has a mark at a time strictly inside the slab;
* *wild* if it is disordered;
* *spoiled* (`LGT.HistoryCells.IsSpoiled`) otherwise.

* `LGT.HistoryCells.sum_jointWeight`: the sum over the cuts and marks is the weight of the history.
* `LGT.HistoryCells.sum_spoiled_le`: **if bad cells in any set `A` have at most the part `v ^ #A` of
  the total weight, then spoiled cells in any set `T` have at most the part**

  `(v + 4 √(r x) + w ^ (-4 (r - 1))) ^ #T`.

*Proof of the last statement.* A spoiled cell is bad, or it is ordered with a hidden cut, or ordered
without a mark. Given the values, a link has a hidden cut in a slab with at most the probability
`r x`, and each link belongs to two cells; and a cell that is flat has no mark inside the slab with
the probability `w ^ (-4 (r - 1))`. So the chessboard estimate for the values alone is sufficient.
-/

open LGT.SquareTorus (plaquetteLinks)
open Finset Function

set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.HistoryCells

open GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

/-- A plaquette and a time. -/
abbrev PlaqTime (ℓ r : ℕ) : Type := (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × ZMod (2 * ℓ * r)

/-! ### The joint law -/

/-- The weight of the cuts, given the values: `x` for a cut, and `1` or `0` without a cut if the
value does not change, or does. -/
def cutWeight (x : ℝ) (g : Site ℓ r → G) : Finset (Site ℓ r) → ℝ :=
  ProductBlocks.weight (fun _ ↦ x) fun i ↦
    if conf g (i.2 + 1) i.1 = conf g i.2 i.1 then 1 else 0

open scoped Classical in
/-- The weight of the marks, given the values: `w ^ 4 - 1` for a mark on a flat plaquette. -/
def markWeight (w : ℝ) (g : Site ℓ r → G) : Finset (PlaqTime ℓ r) → ℝ :=
  ProductBlocks.weight (fun i ↦ if Flat i.1 (conf g i.2) then w ^ 4 - 1 else 0) fun _ ↦ 1

/-- **The joint weight** of the values, the cuts and the marks. -/
def jointWeight (x w : ℝ) (g : Site ℓ r → G) (K : Finset (Site ℓ r)) (M : Finset (PlaqTime ℓ r)) :
    ℝ := cutWeight x g K * markWeight w g M

theorem cutWeight_nonneg {x : ℝ} (hx : 0 ≤ x) (g : Site ℓ r → G) (K : Finset (Site ℓ r)) :
    0 ≤ cutWeight x g K :=
  ProductBlocks.weight_nonneg (fun _ ↦ hx) (fun _ ↦ by split_ifs <;> norm_num) K

theorem markWeight_nonneg {w : ℝ} (hw : 1 ≤ w) (g : Site ℓ r → G) (M : Finset (PlaqTime ℓ r)) :
    0 ≤ markWeight w g M := by
  classical
  have h1 : 0 ≤ w ^ 4 - 1 := sub_nonneg.2 (one_le_pow₀ hw)
  exact ProductBlocks.weight_nonneg (fun _ ↦ by split_ifs <;> first | exact h1 | exact le_rfl)
    (fun _ ↦ zero_le_one) M

theorem sum_cutWeight (x : ℝ) (g : Site ℓ r → G) : ∑ K, cutWeight x g K =
    ∏ t, ∏ e, (x + if conf g (t + 1) e = conf g t e then 1 else 0) := by
  simp only [cutWeight]
  rw [ProductBlocks.sum_weight, Fintype.prod_prod_type, prod_comm]

theorem sum_markWeight (w : ℝ) (g : Site ℓ r → G) :
    ∑ M, markWeight w g M = ∏ t, w ^ (4 * flatCount (conf g t)) := by
  classical
  simp only [markWeight]
  rw [ProductBlocks.sum_weight, Fintype.prod_prod_type, prod_comm]
  refine prod_congr rfl fun t _ ↦ ?_
  have h1 : ∀ p, (if Flat p (conf g t) then w ^ 4 - 1 else 0) + 1 =
      if Flat p (conf g t) then w ^ 4 else 1 := fun p ↦ by split_ifs <;> ring
  simp only [h1]
  rw [prod_ite, prod_const_one, mul_one, prod_const, ← pow_mul, flatCount]

/-- **The values have the law of the histories.** -/
theorem sum_jointWeight (x w : ℝ) (g : Site ℓ r → G) :
    ∑ K, ∑ M, jointWeight x w g K M = circleWeight x w g := by
  simp only [jointWeight, ← mul_sum, ← sum_mul]
  rw [sum_cutWeight, sum_markWeight, ← prod_mul_distrib, circleWeight]
  refine prod_congr rfl fun t _ ↦ ?_
  rw [flatCount]

/-! ### Calm and spoiled cells -/

/-- A link of the cell has a cut in the slab. -/
def HasCut (K : Finset (Site ℓ r)) (b : Fin 3 → ZMod (2 * ℓ)) : Prop :=
  ∃ e ∈ plaquetteLinks (b 0, b 1), ∃ j < r, (e, slabStart ℓ r (b 2) + (j : ℕ)) ∈ K

/-- The plaquette of the cell has a mark strictly inside the slab. -/
def HasMark (M : Finset (PlaqTime ℓ r)) (b : Fin 3 → ZMod (2 * ℓ)) : Prop :=
  ∃ j, 0 < j ∧ j < r ∧ ((b 0, b 1), slabStart ℓ r (b 2) + (j : ℕ)) ∈ M

/-- **The cell is calm**: it is ordered, its links have no cut, and it has a mark strictly inside
the slab. -/
def IsCalm (g : Site ℓ r → G) (K : Finset (Site ℓ r)) (M : Finset (PlaqTime ℓ r))
    (b : Fin 3 → ZMod (2 * ℓ)) : Prop :=
  IsOrderedBox g b ∧ ¬ HasCut K b ∧ HasMark M b

/-- **The cell is spoiled**: it is neither calm nor disordered. -/
def IsSpoiled (g : Site ℓ r → G) (K : Finset (Site ℓ r)) (M : Finset (PlaqTime ℓ r))
    (b : Fin 3 → ZMod (2 * ℓ)) : Prop :=
  ¬ IsCalm g K M b ∧ ¬ IsDisordered r (b 0, b 1) (slice g (b 2))

/-- The times of the slabs are different. -/
theorem slab_injective : Injective fun q : ZMod (2 * ℓ) × Fin r ↦
    slabStart ℓ r q.1 + ((q.2 : ℕ) : ZMod (2 * ℓ * r)) :=
  ((Fintype.bijective_iff_surjective_and_card _).2 ⟨fun t ↦ by
    obtain ⟨n, j, hj, h⟩ := exists_slab t
    exact ⟨(n, ⟨j, hj⟩), h.symm⟩, by simp [ZMod.card]⟩).1

theorem slab_inj {n n' : ZMod (2 * ℓ)} {j j' : ℕ} (hj : j < r) (hj' : j' < r)
    (h : slabStart ℓ r n + (j : ZMod (2 * ℓ * r)) = slabStart ℓ r n' + (j' : ℕ)) :
    n = n' ∧ j = j' := by
  have h1 := slab_injective (a₁ := (n, ⟨j, hj⟩)) (a₂ := (n', ⟨j', hj'⟩)) h
  simpa using h1

/-- The steps of a link in a slab. -/
def linkSlab (ℓ r : ℕ) [NeZero ℓ] [NeZero r]
    (y : ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool) × ZMod (2 * ℓ)) : Finset (Site ℓ r) :=
  (range r).image fun j ↦ (y.1, slabStart ℓ r y.2 + (j : ℕ))

theorem disjoint_linkSlab {y y' : ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool) × ZMod (2 * ℓ)}
    (h : y ≠ y') : Disjoint (linkSlab ℓ r y) (linkSlab ℓ r y') := by
  refine disjoint_left.2 fun i hi hi' ↦ h ?_
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
  obtain ⟨j', hj', h1⟩ := mem_image.1 hi'
  obtain ⟨h2, h3⟩ := Prod.mk.inj h1
  exact Prod.ext h2.symm (slab_inj (mem_range.1 hj) (mem_range.1 hj') h3.symm).1

/-- In an ordered cell a link keeps its value at every step. -/
theorem IsOrderedBox.conf_eq {g : Site ℓ r → G} {b : Fin 3 → ZMod (2 * ℓ)} (h : IsOrderedBox g b)
    {e : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool} (he : e ∈ plaquetteLinks (b 0, b 1)) {j : ℕ} (hj : j
        < r) :
    conf g (slabStart ℓ r (b 2) + (j : ℕ) + 1) e = conf g (slabStart ℓ r (b 2) + (j : ℕ)) e := by
  have h1 := (h (j + 1) hj).1 e he
  have h2 := (h j hj.le).1 e he
  have h3 : slice g (b 2) (j + 1) e = conf g (slabStart ℓ r (b 2) + (j : ℕ) + 1) e := by
    simp only [slice, conf]
    push_cast
    rw [add_assoc]
  rw [← h3, h1, ← h2]
  rfl

/-- The links in slabs that are chosen for some cells. -/
def chosen {U : Finset (Fin 3 → ZMod (2 * ℓ))} (φ : U → (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool) :
    Finset (((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool) × ZMod (2 * ℓ)) :=
  univ.image fun b : U ↦ (φ b, b.val 2)

/-- A link belongs to two cells. -/
theorem card_le_chosen {U : Finset (Fin 3 → ZMod (2 * ℓ))}
    {φ : U → (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool}
    (hφ : ∀ b : U, φ b ∈ plaquetteLinks (b.val 0, b.val 1)) : #U ≤ 2 * #(chosen φ) := by
  classical
  have h6 := card_le_mul_card_image (f := fun b : U ↦ (φ b, b.val 2)) (univ : Finset U) 2
    fun y _ ↦ by
      refine le_trans ?_ (card_plaqs_at_le (ℓ := ℓ) y.1)
      refine card_le_card_of_injOn (fun b : U ↦ (b.val 0, b.val 1)) (fun b hb ↦ ?_)
        fun b hb b' hb' h ↦ ?_
      · have h7 := (mem_filter.1 hb).2
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rw [← h7]
        exact hφ b
      · have h7 := congrArg Prod.snd ((mem_filter.1 hb).2.trans (mem_filter.1 hb').2.symm)
        obtain ⟨h8, h9⟩ := Prod.mk.inj h
        refine Subtype.ext (funext fun i ↦ ?_)
        fin_cases i
        exacts [h8, h9, h7]
  rwa [card_univ, Fintype.card_coe] at h6

/-- Every chosen link has a cut in its slab. -/
def Meets {U : Finset (Fin 3 → ZMod (2 * ℓ))} (φ : U → (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool)
    (K : Finset (Site ℓ r)) : Prop := ∀ y ∈ chosen φ, ∃ i ∈ linkSlab ℓ r y, i ∈ K

open scoped Classical in
/-- Hidden cuts at chosen links. -/
theorem sum_meets_le {x : ℝ} (hx : 0 ≤ x) (hrx : r * x ≤ 1) (g : Site ℓ r → G)
    {U : Finset (Fin 3 → ZMod (2 * ℓ))} (hU : ∀ b ∈ U, IsOrderedBox g b)
    {φ : U → (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool}
    (hφ : ∀ b : U, φ b ∈ plaquetteLinks (b.val 0, b.val 1)) :
    ∑ K, (if Meets φ K then cutWeight x g K else 0) ≤
      √(r * x) ^ #U * ∑ K, cutWeight x g K := by
  have hrx0 : 0 ≤ r * x := by positivity
  have h3 := ProductBlocks.sum_hit_le_of (η := fun _ : Site ℓ r ↦ x) (fun _ ↦ hx) (linkSlab ℓ r)
    (chosen φ) (A := fun _ ↦ x)
    (B := fun i ↦ if conf g (i.2 + 1) i.1 = conf g i.2 i.1 then 1 else 0)
    (fun _ ↦ hx) (fun _ ↦ by split_ifs <;> norm_num) (fun y _ y' _ h ↦ disjoint_linkSlab h)
    (fun y hy i hi ↦ by
      obtain ⟨b, -, rfl⟩ := mem_image.1 hy
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
      rw [ite_eq_left ((hU b.val b.property).conf_eq (hφ b) (mem_range.1 hj))]
      nlinarith) (P := Meets φ) fun K h ↦ h
  refine h3.trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun K _ ↦ cutWeight_nonneg hx g K))
  have h4 : ∀ y ∈ chosen φ, ∑ _i ∈ linkSlab ℓ r y, x ≤ r * x := fun y _ ↦ by
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) hx
    exact card_image_le.trans_eq (card_range r)
  refine (prod_le_prod₀ (fun y _ ↦ sum_nonneg fun _ _ ↦ hx) h4).trans ?_
  rw [prod_const]
  calc (r * x) ^ #(chosen φ) = √(r * x) ^ (2 * #(chosen φ)) := by rw [pow_mul, Real.sq_sqrt hrx0]
    _ ≤ _ := pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 hrx) (card_le_chosen hφ)

open scoped Classical in
/-- **Hidden cuts.** Given the values, let the cells in `U` be ordered. -/
theorem sum_hidden_le {x : ℝ} (hx : 0 ≤ x) (hrx : r * x ≤ 1) (g : Site ℓ r → G)
    (U : Finset (Fin 3 → ZMod (2 * ℓ))) (hU : ∀ b ∈ U, IsOrderedBox g b) :
    ∑ K, (if ∀ b ∈ U, HasCut K b then cutWeight x g K else 0) ≤
      (4 * √(r * x)) ^ #U * ∑ K, cutWeight x g K := by
  set P := Fintype.piFinset fun b : U ↦ plaquetteLinks (b.val 0, b.val 1) with hP
  have hw := cutWeight_nonneg (G := G) (ℓ := ℓ) (r := r) hx g
  -- choose a link for each cell
  have h1 : ∀ K, (if ∀ b ∈ U, HasCut K b then cutWeight x g K else 0) ≤
      ∑ φ ∈ P, if Meets φ K then cutWeight x g K else 0 := fun K ↦ by
    have h0 : ∀ φ : U → (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool,
        0 ≤ if Meets φ K then cutWeight x g K else 0 :=
      fun φ ↦ by split_ifs <;> first | exact hw K | exact le_rfl
    split_ifs with h
    · choose! φ hφ1 hφ2 using h
      have h2 : (fun b : U ↦ φ b.val) ∈ P :=
        Fintype.mem_piFinset.2 fun b ↦ hφ1 b.val b.property
      have h3 : Meets (fun b : U ↦ φ b.val) K := fun y hy ↦ by
        obtain ⟨b, -, rfl⟩ := mem_image.1 hy
        obtain ⟨j, hj, h3⟩ := hφ2 b.val b.property
        exact ⟨_, mem_image.2 ⟨j, mem_range.2 hj, rfl⟩, h3⟩
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun φ : U → _ ↦
        if Meets φ K then cutWeight x g K else 0) (fun φ _ ↦ h0 φ) h2)
      rw [ite_eq_left h3]
    · exact sum_nonneg fun φ _ ↦ h0 φ
  calc _ ≤ ∑ K, ∑ φ ∈ P, (if Meets φ K then cutWeight x g K else 0) :=
        sum_le_sum fun K _ ↦ h1 K
    _ = ∑ φ ∈ P, ∑ K, (if Meets φ K then cutWeight x g K else 0) := sum_comm
    _ ≤ ∑ _φ ∈ P, √(r * x) ^ #U * ∑ K, cutWeight x g K := sum_le_sum fun φ hφ ↦
        sum_meets_le hx hrx g hU (Fintype.mem_piFinset.1 hφ)
    _ = _ := by
        have h6 : #P = 4 ^ #U := by
          rw [hP, Fintype.card_piFinset, prod_congr rfl fun b _ ↦ card_sideSet_eq _, prod_const,
            card_univ, Fintype.card_coe]
        rw [sum_const, h6, nsmul_eq_mul, mul_pow]
        push_cast
        ring

open scoped Classical in
/-- **Missing marks.** Given the values, let the cells in `U` be ordered. -/
theorem sum_unmarked_le {w : ℝ} (hw : 1 ≤ w) (g : Site ℓ r → G)
    (U : Finset (Fin 3 → ZMod (2 * ℓ))) (hU : ∀ b ∈ U, IsOrderedBox g b) :
    ∑ M, (if ∀ b ∈ U, ¬ HasMark M b then markWeight w g M else 0) ≤
      (((w ^ 4) ^ (r - 1))⁻¹) ^ #U * ∑ M, markWeight w g M := by
  have hw4 : (1 : ℝ) ≤ w ^ 4 := one_le_pow₀ hw
  have hw0 : 0 < w ^ 4 := one_pos.trans_le hw4
  set S : Finset (PlaqTime ℓ r) := (U ×ˢ Ioo 0 r).image fun y ↦
    ((y.1 0, y.1 1), slabStart ℓ r (y.1 2) + (y.2 : ℕ)) with hS
  have hcard : #S = #U * (r - 1) := by
    rw [hS, card_image_of_injOn, card_product, Nat.card_Ioo, Nat.sub_zero]
    intro y hy y' hy' h
    have h1 := (mem_Ioo.1 (mem_product.1 hy).2).2
    have h2 := (mem_Ioo.1 (mem_product.1 hy').2).2
    obtain ⟨h3, h4⟩ := Prod.mk.inj h
    obtain ⟨h5, h6⟩ := Prod.mk.inj h3
    obtain ⟨h7, h8⟩ := slab_inj h1 h2 h4
    refine Prod.ext (funext fun i ↦ ?_) h8
    fin_cases i
    exacts [h5, h6, h7]
  have h2 := ProductBlocks.sum_avoid_le_of (θ := fun _ : PlaqTime ℓ r ↦ (w ^ 4)⁻¹)
    (A := fun i ↦ if Flat i.1 (conf g i.2) then w ^ 4 - 1 else 0) (B := fun _ ↦ 1)
    (fun _ ↦ by split_ifs <;> first | exact sub_nonneg.2 hw4 | exact le_rfl)
    (fun _ ↦ zero_le_one) S (fun i hi ↦ by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hi
      obtain ⟨h2, h3⟩ := mem_product.1 hy
      have h4 : Flat (y.1 0, y.1 1) (conf g (slabStart ℓ r (y.1 2) + (y.2 : ℕ))) :=
        (hU y.1 h2 y.2 (mem_Ioo.1 h3).2.le).2
      rw [ite_eq_left h4, sub_add_cancel, inv_mul_cancel₀ hw0.ne'])
    (P := fun M ↦ ∀ b ∈ U, ¬ HasMark M b) fun M h i hi hiM ↦ by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hi
      obtain ⟨h2, h3⟩ := mem_product.1 hy
      exact h y.1 h2 ⟨y.2, (mem_Ioo.1 h3).1, (mem_Ioo.1 h3).2, hiM⟩
  rw [prod_const, hcard] at h2
  refine h2.trans (le_of_eq ?_)
  have h3 : (w ^ 4)⁻¹ ^ (#U * (r - 1)) = ((w ^ 4) ^ (r - 1))⁻¹ ^ #U := by
    rw [mul_comm, pow_mul, inv_pow]
  rw [h3]
  rfl

open scoped Classical in
/-- **Spoiled cells, given the values.** -/
theorem sum_spoiled_given_le {x w : ℝ} (hx : 0 ≤ x) (hrx : r * x ≤ 1) (hw : 1 ≤ w)
    (g : Site ℓ r → G) (T : Finset (Fin 3 → ZMod (2 * ℓ))) :
    ∑ K, ∑ M, (if ∀ b ∈ T, IsSpoiled g K M b then jointWeight x w g K M else 0) ≤
      (4 * √(r * x) + ((w ^ 4) ^ (r - 1))⁻¹) ^ #(T.filter fun b ↦ ¬ IsBadBox g b) *
        circleWeight x w g := by
  set U := T.filter fun b ↦ ¬ IsBadBox g b with hUd
  set c₁ := 4 * √(r * x) with hc₁
  set c₂ := ((w ^ 4) ^ (r - 1))⁻¹ with hc₂
  have hc10 : 0 ≤ c₁ := by positivity
  have hc20 : 0 ≤ c₂ := by positivity
  have hcut := cutWeight_nonneg (G := G) (ℓ := ℓ) (r := r) hx g
  have hmark := markWeight_nonneg (G := G) (ℓ := ℓ) (r := r) hw g
  have hj : ∀ K M, 0 ≤ jointWeight x w g K M := fun K M ↦ mul_nonneg (hcut K) (hmark M)
  by_cases hord : ∀ b ∈ U, IsOrderedBox g b
  swap
  · -- a disordered cell is not spoiled
    push Not at hord
    obtain ⟨b, hb, h1⟩ := hord
    obtain ⟨hbT, h2⟩ := mem_filter.1 hb
    have h3 := disordered_of_not h2 h1
    refine le_trans (le_of_eq ?_) (mul_nonneg (pow_nonneg (add_nonneg hc10 hc20) _)
      (circleWeight_nonneg hx (zero_le_one.trans hw) g))
    exact sum_eq_zero fun K _ ↦ sum_eq_zero fun M _ ↦ ite_eq_right fun h ↦ (h b hbT).2 h3
  set H : Finset (Fin 3 → ZMod (2 * ℓ)) → Finset (Site ℓ r) → Prop := fun A K ↦
    ∀ b ∈ A, HasCut K b with hH
  set N : Finset (Fin 3 → ZMod (2 * ℓ)) → Finset (PlaqTime ℓ r) → Prop := fun A M ↦
    ∀ b ∈ A, ¬ HasMark M b with hN
  have h1 : ∀ K M, (if ∀ b ∈ T, IsSpoiled g K M b then jointWeight x w g K M else 0) ≤
      ∑ A ∈ U.powerset, (if H A K then cutWeight x g K else 0) *
        (if N (U \ A) M then markWeight w g M else 0) := fun K M ↦ by
    have h0 : ∀ A, 0 ≤ (if H A K then cutWeight x g K else 0) *
        (if N (U \ A) M then markWeight w g M else 0) := fun A ↦ mul_nonneg
      (by split_ifs <;> first | exact hcut K | exact le_rfl)
      (by split_ifs <;> first | exact hmark M | exact le_rfl)
    split_ifs with h
    · set A := U.filter fun b ↦ HasCut K b with hA
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun A ↦
        (if H A K then cutWeight x g K else 0) * (if N (U \ A) M then markWeight w g M else 0))
          (fun A _ ↦ h0 A) (mem_powerset.2 (filter_subset _ U : A ⊆ U)))
      have h2 : H A K := fun b hb ↦ (mem_filter.1 hb).2
      have h3 : N (U \ A) M := fun b hb hM ↦ by
        obtain ⟨hbU, hbA⟩ := mem_sdiff.1 hb
        exact (h b (mem_filter.1 hbU).1).1 ⟨hord b hbU, fun hK ↦ hbA (mem_filter.2 ⟨hbU, hK⟩), hM⟩
      beta_reduce
      rw [ite_eq_left h2, ite_eq_left h3, jointWeight]
    · exact sum_nonneg fun A _ ↦ h0 A
  calc _ ≤ ∑ K, ∑ M, ∑ A ∈ U.powerset, (if H A K then cutWeight x g K else 0) *
        (if N (U \ A) M then markWeight w g M else 0) :=
        sum_le_sum fun K _ ↦ sum_le_sum fun M _ ↦ h1 K M
    _ = ∑ A ∈ U.powerset, (∑ K, if H A K then cutWeight x g K else 0) *
        ∑ M, if N (U \ A) M then markWeight w g M else 0 := by
        simp only [sum_mul_sum]
        rw [sum_congr rfl fun K _ ↦ sum_comm, sum_comm]
    _ ≤ ∑ A ∈ U.powerset, (c₁ ^ #A * ∑ K, cutWeight x g K) *
        (c₂ ^ #(U \ A) * ∑ M, markWeight w g M) := sum_le_sum fun A hA ↦ by
        have hAU := mem_powerset.1 hA
        refine mul_le_mul (sum_hidden_le hx hrx g A fun b hb ↦ hord b (hAU hb))
          (sum_unmarked_le hw g (U \ A) fun b hb ↦ hord b (mem_sdiff.1 hb).1)
          (sum_nonneg fun M _ ↦ ?_) (mul_nonneg (pow_nonneg hc10 _) (sum_nonneg fun K _ ↦ hcut K))
        split_ifs <;> first | exact hmark M | exact le_rfl
    _ = (∑ A ∈ U.powerset, c₁ ^ #A * c₂ ^ (#U - #A)) * circleWeight x w g := by
        rw [sum_mul, ← sum_jointWeight]
        refine sum_congr rfl fun A hA ↦ ?_
        rw [card_sdiff_of_subset (mem_powerset.1 hA)]
        simp only [jointWeight, ← mul_sum, ← sum_mul]
        ring
    _ = _ := by rw [sum_pow_mul_eq_add_pow]

open scoped Classical in
/-- **Spoiled cells are improbable.** -/
theorem sum_spoiled_le {x w v : ℝ} (hx : 0 ≤ x) (hrx : r * x ≤ 1) (hw : 1 ≤ w)
    (h : ∀ A : Finset (Fin 3 → ZMod (2 * ℓ)), closedSum G r x w (fun b ↦ decide (b ∈ A)) ≤
      (∑ g : Site ℓ r → G, circleWeight x w g) * v ^ #A) (T : Finset (Fin 3 → ZMod (2 * ℓ))) :
    ∑ g : Site ℓ r → G, ∑ K, ∑ M,
      (if ∀ b ∈ T, IsSpoiled g K M b then jointWeight x w g K M else 0) ≤
        (v + 4 * √(r * x) + ((w ^ 4) ^ (r - 1))⁻¹) ^ #T *
          ∑ g : Site ℓ r → G, circleWeight x w g := by
  set c := 4 * √(r * x) + ((w ^ 4) ^ (r - 1))⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hcw := circleWeight_nonneg (G := G) (ℓ := ℓ) (r := r) hx (zero_le_one.trans hw)
  calc _ ≤ ∑ g : Site ℓ r → G, ∑ A ∈ T.powerset, c ^ (#T - #A) *
        (if ∀ b ∈ A, IsBadBox g b then circleWeight x w g else 0) := sum_le_sum fun g _ ↦ by
        refine (sum_spoiled_given_le hx hrx hw g T).trans ?_
        have h0 : ∀ A, 0 ≤ c ^ (#T - #A) *
            (if ∀ b ∈ A, IsBadBox g b then circleWeight x w g else 0) := fun A ↦
          mul_nonneg (pow_nonneg hc0 _) (by split_ifs <;> first | exact hcw g | exact le_rfl)
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun A ↦ c ^ (#T - #A) *
          (if ∀ b ∈ A, IsBadBox g b then circleWeight x w g else 0)) (fun A _ ↦ h0 A)
            (mem_powerset.2 (filter_subset (fun b ↦ IsBadBox g b) T)))
        beta_reduce
        rw [ite_eq_left fun b hb ↦ (mem_filter.1 hb).2]
        congr 2
        have := card_filter_add_card_filter_not (s := T) fun b ↦ IsBadBox g b
        omega
    _ = ∑ A ∈ T.powerset, c ^ (#T - #A) * closedSum G r x w fun b ↦ decide (b ∈ A) := by
        rw [sum_comm]
        refine sum_congr rfl fun A _ ↦ ?_
        rw [← mul_sum, closedSum_eq hx]
        simp only [decide_eq_true_eq]
        rfl
    _ ≤ ∑ A ∈ T.powerset, c ^ (#T - #A) *
        ((∑ g : Site ℓ r → G, circleWeight x w g) * v ^ #A) :=
        sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left (h A) (pow_nonneg hc0 _)
    _ = _ := by
        rw [add_assoc, ← sum_pow_mul_eq_add_pow, sum_mul]
        exact sum_congr rfl fun A _ ↦ by ring

end LGT.HistoryCells

end
