/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Sign.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic.LinearCombination

/-!
# The largest fragment of the three-site dipole-conserving chain

An open chain of `L` sites with the charges `0, ±1`, and all moves on three neighbouring sites that
conserve the charge and the dipole moment. Two configurations are in the same **fragment** if they
are connected by such moves. arXiv:1910.01137v2 (`AmalgamatedShattering.tex`, line 153) says: "The
largest subsector for three-site gates is numerically observed to contain exactly
`binom(L-1, ⌊(L-1)/2⌋)` states". This is proved here for every `L` (`isGreatest_ncard_fragment`).

* `ncard_fragment_le`: no fragment has more configurations.
* `exists_ncard_fragment`: one fragment has exactly this number.

**Proof.** Let `field s i` be the total charge of the first `i` sites, the electric field of a gauge
theory with these charges. Every move that changes the configuration exchanges two neighbouring
values of the field, which differ by one (`Move.field_eq`). One of them is even and the other odd.
So the sequence of the even values is the same in the whole fragment, and so is that of the odd
values, and a configuration is determined by the set of the positions `1 ≤ i < L` with an odd
value. The number of these positions is fixed. For a field with the values `0` and `1` all sets with
this number of elements are reached.

Variables on the bonds were used for this chain in arXiv:1910.06341v2 (`sliom_0220.tex`, section
"Largest sectors and SPT order"), which observes that the largest fragments have no defects
(line 791).
-/

open Finset Relation

namespace LGT.DipoleChain

variable {L : ℕ}

/-- The charge of the site `j`, `0` outside the chain. -/
def charge (s : Fin L → SignType) (j : ℕ) : ℤ := if h : j < L then (s ⟨j, h⟩ : ℤ) else 0

/-- **A move on the sites `i, i + 1, i + 2`** that conserves the charge and the dipole moment. -/
def Move (s t : Fin L → SignType) : Prop :=
  ∃ i, i + 2 < L ∧ (∀ j, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → charge t j = charge s j) ∧
    charge t i + charge t (i + 1) + charge t (i + 2) =
      charge s i + charge s (i + 1) + charge s (i + 2) ∧
    i * charge t i + (i + 1) * charge t (i + 1) + (i + 2) * charge t (i + 2) =
      i * charge s i + (i + 1) * charge s (i + 1) + (i + 2) * charge s (i + 2)

/-- The configurations connected to `s` by moves. -/
def fragment (s : Fin L → SignType) : Set (Fin L → SignType) := {t | ReflTransGen Move s t}

/-- The electric field: the total charge of the first `i` sites. -/
def field (s : Fin L → SignType) (i : ℕ) : ℤ := ∑ j ∈ range i, charge s j

theorem field_succ (s : Fin L → SignType) (i : ℕ) : field s (i + 1) = field s i + charge s i :=
  sum_range_succ _ _

theorem charge_mem (s : Fin L → SignType) (j : ℕ) : -1 ≤ charge s j ∧ charge s j ≤ 1 := by
  unfold charge
  split_ifs with h
  · cases s ⟨j, h⟩ <;> decide
  · norm_num

theorem charge_injective : Function.Injective (charge : (Fin L → SignType) → ℕ → ℤ) := by
  intro s t h
  funext j
  have h1 := congrFun h j
  simp only [charge, j.isLt, dite_true] at h1
  revert h1
  generalize s j = a
  generalize t j = b
  revert a b
  decide

theorem eq_of_field_eq {s t : Fin L → SignType} (h : ∀ i ≤ L, field s i = field t i) : s = t := by
  refine charge_injective (funext fun j ↦ ?_)
  by_cases hj : j < L
  · have h1 := h (j + 1) hj
    rw [field_succ, field_succ, h j hj.le] at h1
    linarith
  · simp [charge, hj]

/-- **A move exchanges two neighbouring values of the field, which differ by one.** -/
theorem Move.field_eq {s t : Fin L → SignType} (h : Move s t) : s = t ∨ ∃ i, i + 2 < L ∧
    (field s (i + 2) = field s (i + 1) + 1 ∨ field s (i + 2) = field s (i + 1) - 1) ∧
    field t (i + 1) = field s (i + 2) ∧ field t (i + 2) = field s (i + 1) ∧
    ∀ j, j ≠ i + 1 → j ≠ i + 2 → field t j = field s j := by
  obtain ⟨i, hi, hout, hc, hd⟩ := h
  have hd' : charge t (i + 1) + 2 * charge t (i + 2) =
      charge s (i + 1) + 2 * charge s (i + 2) := by linear_combination hd - i * hc
  have hlow : ∀ j ≤ i, field t j = field s j := fun j hj ↦
    sum_congr rfl fun k hk ↦ by
      have := mem_range.1 hk
      exact hout k (by omega) (by omega) (by omega)
  have h3 : field t (i + 3) = field s (i + 3) := by
    simp only [field_succ, hlow i le_rfl]; linarith
  have hhigh : ∀ j, i + 3 ≤ j → field t j = field s j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact h3
    | succ j hj ih => rw [field_succ, field_succ, ih, hout j (by omega) (by omega) (by omega)]
  have b0 := charge_mem s i
  have b1 := charge_mem s (i + 1)
  have b2 := charge_mem s (i + 2)
  have c0 := charge_mem t i
  have c1 := charge_mem t (i + 1)
  have c2 := charge_mem t (i + 2)
  by_cases h0 : charge t i = charge s i
  · left
    refine charge_injective (funext fun j ↦ ?_)
    by_cases h1 : j = i
    · rw [h1, h0]
    by_cases h2 : j = i + 1
    · rw [h2]; omega
    by_cases h4 : j = i + 2
    · rw [h4]; omega
    exact (hout j h1 h2 h4).symm
  · right
    refine ⟨i, hi, ?_, ?_, ?_, fun j h1 h2 ↦ ?_⟩
    · rw [field_succ s (i + 1)]; omega
    · rw [field_succ s (i + 1), field_succ, field_succ, hlow i le_rfl]; omega
    · rw [field_succ t (i + 1), field_succ, field_succ, hlow i le_rfl]; omega
    · rcases Nat.lt_or_ge i j with h | h
      · exact hhigh j (by omega)
      · exact hlow j h

/-! ### The conserved sequences -/

/-- The values of the field at the positions `0, …, L - 1`. -/
def fieldList (s : Fin L → SignType) : List ℤ := (List.range L).map (field s)

theorem fieldList_eq (s : Fin L → SignType) {i : ℕ} (hi : i + 2 < L) :
    fieldList s = (List.range (i + 1)).map (field s) ++ ([field s (i + 1), field s (i + 2)] ++
      (List.range' (i + 3) (L - (i + 3))).map (field s)) := by
  have h : List.range L = List.range (i + 1) ++ ([i + 1, i + 2] ++
      List.range' (i + 3) (L - (i + 3))) := by
    have h2 : [i + 1, i + 2] = List.range' (i + 1) 2 := rfl
    have h3 := List.range'_append_1 (s := i + 1) (m := 2) (n := L - (i + 3))
    have h4 := List.range'_append_1 (s := 0) (m := i + 1) (n := 2 + (L - (i + 3)))
    rw [zero_add] at h4
    rw [h2, show i + 3 = i + 1 + 2 by ring, h3, List.range_eq_range', List.range_eq_range', h4]
    congr 1
    omega
  rw [fieldList, h]
  simp

/-- A move exchanges two neighbouring entries of the list of the values. -/
theorem Move.exists_fieldList {s t : Fin L → SignType} (h : Move s t) : s = t ∨ ∃ A x y B,
    (y = x + 1 ∨ y = x - 1) ∧ fieldList s = A ++ x :: y :: B ∧
      fieldList t = A ++ y :: x :: B := by
  refine h.field_eq.imp_right fun ⟨i, hi, hd, h1, h2, h3⟩ ↦ ⟨_, _, _, _, hd, fieldList_eq s hi, ?_⟩
  rw [fieldList_eq t hi, h1, h2, List.map_congr_left (l := List.range (i + 1)) fun j hj ↦ ?_,
    List.map_congr_left (l := List.range' _ _) fun j hj ↦ ?_]
  · rfl
  · have := List.mem_range'_1.1 hj
    exact h3 j (by omega) (by omega)
  · have := List.mem_range.1 hj
    exact h3 j (by omega) (by omega)

/-- The sequences of the even and of the odd values, and the total charge, are conserved. -/
theorem Move.conserved {s t : Fin L → SignType} (h : Move s t) :
    (fieldList t).filter (Even ·) = (fieldList s).filter (Even ·) ∧
      (fieldList t).filter (¬Even ·) = (fieldList s).filter (¬Even ·) ∧
      field t L = field s L := by
  have hL : field t L = field s L := by
    rcases h.field_eq with rfl | ⟨i, hi, -, -, -, h3⟩
    exacts [rfl, h3 L (by omega) (by omega)]
  rcases h.exists_fieldList with rfl | ⟨A, x, y, B, hd, h1, h2⟩
  · exact ⟨rfl, rfl, rfl⟩
  have hp : Even y ↔ ¬Even x := by rcases hd with rfl | rfl <;> simp [parity_simps]
  rw [h1, h2]
  refine ⟨?_, ?_, hL⟩ <;> by_cases he : Even x <;> simp [List.filter_cons, hp, he]

theorem conserved {s t : Fin L → SignType} (h : t ∈ fragment s) :
    (fieldList t).filter (Even ·) = (fieldList s).filter (Even ·) ∧
      (fieldList t).filter (¬Even ·) = (fieldList s).filter (¬Even ·) ∧
      field t L = field s L := by
  induction (show ReflTransGen Move s t from h) with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | tail _ hm ih =>
    obtain ⟨h1, h2, h3⟩ := hm.conserved
    obtain ⟨k1, k2, k3⟩ := ih ‹ReflTransGen Move s _›
    exact ⟨h1.trans k1, h2.trans k2, h3.trans k3⟩

/-- A list is determined by its two parts and the places of the elements of the first part. -/
theorem list_eq_of_filter {α : Type*} (p : α → Bool) : ∀ l m : List α,
    l.map p = m.map p → l.filter p = m.filter p →
      (l.filter fun a ↦ !p a) = m.filter (fun a ↦ !p a) → l = m
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | a :: l, b :: m, h, h1, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hab, h⟩ := h
    by_cases ha : p a
    · have hb : p b := hab ▸ ha
      simp only [List.filter_cons, ha, hb, ite_true, List.cons.injEq, Bool.not_true] at h1 h2
      rw [h1.1, list_eq_of_filter p l m h h1.2 (by simpa using h2)]
    · have hb : ¬p b := hab ▸ ha
      simp only [Bool.not_eq_true] at ha hb
      simp only [List.filter_cons, ha, hb, Bool.not_false, ite_true, List.cons.injEq] at h1 h2
      rw [h2.1, list_eq_of_filter p l m h (by simpa using h1) h2.2]

/-- The positions with an odd value of the field. -/
def oddSet (s : Fin L → SignType) : Finset ℕ := (range L).filter fun i ↦ ¬Even (field s i)

theorem oddSet_subset (s : Fin L → SignType) : oddSet s ⊆ Ico 1 L := by
  intro i hi
  obtain ⟨h1, h2⟩ := mem_filter.1 hi
  have : i ≠ 0 := by
    rintro rfl
    simp [field] at h2
  have := mem_range.1 h1
  exact mem_Ico.2 (by omega)

theorem card_oddSet (s : Fin L → SignType) :
    #(oddSet s) = ((fieldList s).filter (¬Even ·)).length := by
  rw [fieldList, List.filter_map, List.length_map]
  rfl

/-- **In a fragment a configuration is determined by the positions with an odd field.** -/
theorem oddSet_injOn (s : Fin L → SignType) : Set.InjOn oddSet (fragment s) := by
  intro t ht u hu h
  obtain ⟨h1, h2, h3⟩ := conserved ht
  obtain ⟨k1, k2, k3⟩ := conserved hu
  have hl : fieldList t = fieldList u := by
    refine list_eq_of_filter (fun a ↦ decide (Even a)) _ _ ?_ (h1.trans k1.symm) ?_
    · rw [fieldList, fieldList, List.map_map, List.map_map]
      refine List.map_congr_left fun i hi ↦ ?_
      have h4 := Finset.ext_iff.1 h i
      simp only [oddSet, mem_filter, mem_range, List.mem_range.1 hi, true_and, not_iff_not] at h4
      simp [h4]
    · rw [show (fun a : ℤ ↦ !decide (Even a)) = fun a ↦ decide (¬Even a) from
        funext fun a ↦ by by_cases h : Even a <;> simp [h]]
      exact h2.trans k2.symm
  refine eq_of_field_eq fun i hi ↦ ?_
  rcases hi.lt_or_eq with hi | rfl
  · exact List.map_inj_left.1 hl i (List.mem_range.2 hi)
  · exact h3.trans k3.symm

/-- **No fragment has more than `binom(L - 1, ⌊(L - 1) / 2⌋)` configurations.** -/
theorem ncard_fragment_le (s : Fin L → SignType) :
    (fragment s).ncard ≤ (L - 1).choose ((L - 1) / 2) := by
  calc (fragment s).ncard ≤ (powersetCard #(oddSet s) (Ico 1 L) : Set (Finset ℕ)).ncard := by
        refine Set.ncard_le_ncard_of_injOn oddSet (fun t ht ↦ ?_) (oddSet_injOn s)
          (finite_toSet _)
        refine mem_coe.2 (mem_powersetCard.2 ⟨oddSet_subset t, ?_⟩)
        rw [card_oddSet, card_oddSet, (conserved ht).2.1]
    _ = (L - 1).choose #(oddSet s) := by
        rw [Set.ncard_coe_finset, card_powersetCard, Nat.card_Ico]
    _ ≤ _ := Nat.choose_le_middle _ _

/-! ### A fragment of this size -/

/-- The configuration with the field `1` at the positions in `A` and `0` at the others. -/
def ofSet (L : ℕ) (A : Finset ℕ) (j : Fin L) : SignType :=
  if (j : ℕ) + 1 ∈ A then (if (j : ℕ) ∈ A then 0 else 1) else if (j : ℕ) ∈ A then -1 else 0

theorem charge_ofSet {A : Finset ℕ} {j : ℕ} (hj : j < L) : charge (ofSet L A) j =
    (if j + 1 ∈ A then 1 else 0) - if j ∈ A then 1 else 0 := by
  simp only [charge, hj, dite_true, ofSet]
  split_ifs <;> simp

theorem field_ofSet {A : Finset ℕ} (h0 : 0 ∉ A) {i : ℕ} (hi : i ≤ L) :
    field (ofSet L A) i = if i ∈ A then 1 else 0 := by
  induction i with
  | zero => simp [field, h0]
  | succ i ih => rw [field_succ, ih (by omega), charge_ofSet (by omega)]; ring

theorem ofSet_injOn : Set.InjOn (ofSet L) {A | A ⊆ Ico 1 L} := by
  intro A hA B hB h
  ext i
  by_cases hi : i ∈ Ico 1 L
  · have h0 (C : Finset ℕ) (hC : C ⊆ Ico 1 L) : 0 ∉ C := fun h ↦ by simpa using hC h
    have h1 := field_ofSet (L := L) (h0 A hA) (mem_Ico.1 hi).2.le
    rw [h, field_ofSet (h0 B hB) (mem_Ico.1 hi).2.le] at h1
    by_cases h2 : i ∈ A <;> by_cases h3 : i ∈ B <;> simp_all
  · exact iff_of_false (fun h ↦ hi (hA h)) fun h ↦ hi (hB h)

theorem Move.symm {s t : Fin L → SignType} (h : Move s t) : Move t s := by
  obtain ⟨i, hi, h1, h2, h3⟩ := h
  exact ⟨i, hi, fun j a b c ↦ (h1 j a b c).symm, h2.symm, h3.symm⟩

/-- Moving an element of `A` down by one is a move. -/
theorem move_ofSet {A : Finset ℕ} {i : ℕ} (hi : i + 2 < L) (h1 : i + 2 ∈ A) (h2 : i + 1 ∉ A) :
    Move (ofSet L A) (ofSet L (insert (i + 1) (A.erase (i + 2)))) := by
  refine ⟨i, hi, fun j a b c ↦ ?_, ?_, ?_⟩
  · by_cases hj : j < L
    · rw [charge_ofSet hj, charge_ofSet hj]
      simp [show j ≠ i + 1 by omega, show j ≠ i + 2 by omega, a]
    · simp [charge, hj]
  all_goals
    rw [charge_ofSet (by omega), charge_ofSet (by omega), charge_ofSet (by omega),
      charge_ofSet (by omega), charge_ofSet (by omega), charge_ofSet (by omega)]
    simp [h1, h2]
    split_ifs <;> ring

/-- All sets of positions are connected to the first positions. -/
theorem reflTransGen_ofSet {A : Finset ℕ} (hA : A ⊆ Ico 1 L) :
    ReflTransGen Move (ofSet L A) (ofSet L (Ico 1 (#A + 1))) := by
  induction h : ∑ i ∈ A, i using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases hex : ∃ i, i + 2 ∈ A ∧ i + 1 ∉ A
    · obtain ⟨i, h1, h2⟩ := hex
      have hi := (mem_Ico.1 (hA h1)).2
      have hn : i + 1 ∉ A.erase (i + 2) := fun h ↦ h2 (mem_of_mem_erase h)
      have hsum := sum_erase_add A (fun i ↦ i) h1
      have hcard : #(insert (i + 1) (A.erase (i + 2))) = #A := by
        rw [card_insert_of_notMem hn, card_erase_add_one h1]
      rw [← hcard]
      refine ReflTransGen.head (move_ofSet hi h1 h2) (ih _ ?_ ?_ rfl)
      · rw [sum_insert hn]; omega
      · refine insert_subset (mem_Ico.2 (by omega)) ((erase_subset _ _).trans hA)
    · push Not at hex
      have hdown : ∀ k ∈ A, ∀ j, 1 ≤ j → j ≤ k → j ∈ A := by
        intro k hk j hj hjk
        induction hjk using Nat.decreasingInduction with
        | self => exact hk
        | of_succ j' hlt ih' =>
          obtain ⟨i, rfl⟩ : ∃ i, j' = i + 1 := ⟨j' - 1, by omega⟩
          exact hex i (ih' (by omega))
      have : A = Ico 1 (#A + 1) := by
        rcases A.eq_empty_or_nonempty with rfl | hne
        · simp
        have hm : A = Ico 1 (A.max' hne + 1) := by
          ext j
          refine ⟨fun hj ↦ mem_Ico.2 ⟨(mem_Ico.1 (hA hj)).1, Nat.lt_succ_of_le (le_max' _ _ hj)⟩,
            fun hj ↦ hdown _ (max'_mem A hne) j (mem_Ico.1 hj).1
              (Nat.le_of_lt_succ (mem_Ico.1 hj).2)⟩
        have hc := congrArg card hm
        rw [Nat.card_Ico, Nat.add_sub_cancel] at hc
        rw [hc]
        exact hm
      rw [← this]

/-- **Some fragment has exactly `binom(L - 1, ⌊(L - 1) / 2⌋)` configurations.** -/
theorem exists_ncard_fragment (L : ℕ) :
    ∃ s : Fin L → SignType, (fragment s).ncard = (L - 1).choose ((L - 1) / 2) := by
  set k := (L - 1) / 2
  refine ⟨ofSet L (Ico 1 (k + 1)), le_antisymm (ncard_fragment_le _) ?_⟩
  calc (L - 1).choose k = (powersetCard k (Ico 1 L) : Set (Finset ℕ)).ncard := by
        rw [Set.ncard_coe_finset, card_powersetCard, Nat.card_Ico]
    _ ≤ _ := by
        refine Set.ncard_le_ncard_of_injOn (ofSet L) (fun A hA ↦ ?_)
          (ofSet_injOn.mono fun A hA ↦ (mem_powersetCard.1 (mem_coe.1 hA)).1) (Set.toFinite _)
        obtain ⟨h1, h2⟩ := mem_powersetCard.1 (mem_coe.1 hA)
        have h3 := reflTransGen_ofSet h1
        rw [h2] at h3
        have : Std.Symm (Move (L := L)) := ⟨fun _ _ h ↦ h.symm⟩
        exact Std.Symm.symm _ _ h3

/-- **The largest fragment has `binom(L - 1, ⌊(L - 1) / 2⌋)` configurations.** -/
theorem isGreatest_ncard_fragment (L : ℕ) :
    IsGreatest (Set.range fun s : Fin L → SignType ↦ (fragment s).ncard)
      ((L - 1).choose ((L - 1) / 2)) :=
  ⟨exists_ncard_fragment L, by rintro _ ⟨s, rfl⟩; exact ncard_fragment_le s⟩

end LGT.DipoleChain
