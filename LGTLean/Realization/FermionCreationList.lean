/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ReorderingSign
import LGTLean.Realization.FermionFockModes

/-!
# Products of creation operators and their contraction

For a list `l` of modes, `createList l` is the product of its creation operators and `destroyList l`
the product of the annihilation operators in the opposite order.

* `LGT.FermionFock.createList_mul_createList`: two products of creation operators commute up to the
  sign of their lengths.
* `LGT.FermionFock.destroyList_createList_self`,
  `LGT.FermionFock.emptyProj_destroyList_createList_eq_zero`: on a vector `w` in which the modes of
  a set `S` are empty, the operator `Ω_S destroyList l createList l'` is the identity if `l = l'`
  and zero if the lists have different elements. This is the contraction of a pair of virtual
  fermions.
-/

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [DecidableEq n]

/-- The product of the creation operators of a list of modes. -/
def createList (l : List n) : Module.End ℂ (Fock n) :=
  (l.map cdag).prod

/-- The product of the annihilation operators of a list of modes, in the opposite order. -/
def destroyList (l : List n) : Module.End ℂ (Fock n) :=
  (l.reverse.map c).prod

@[simp]
theorem createList_nil : createList ([] : List n) = 1 := rfl

omit [DecidableEq n] in
@[simp]
theorem destroyList_nil : destroyList ([] : List n) = 1 := rfl

theorem createList_cons (a : n) (l : List n) : createList (a :: l) = cdag a * createList l := by
  rw [createList, List.map_cons, List.prod_cons, createList]

theorem createList_append (l l' : List n) :
    createList (l ++ l') = createList l * createList l' := by
  rw [createList, List.map_append, List.prod_append, createList, createList]

omit [DecidableEq n] in
theorem destroyList_cons (a : n) (l : List n) : destroyList (a :: l) = destroyList l * c a := by
  rw [destroyList, List.reverse_cons, List.map_append, List.prod_append, destroyList]
  simp

theorem createList_flatMap {ι : Type*} (u : ι → List n) (L : List ι) :
    createList (L.flatMap u) = (L.map fun i ↦ createList (u i)).prod := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [List.flatMap_cons, createList_append, ih, List.map_cons, List.prod_cons]

theorem createList_mem {S : Set n} {l : List n} (h : ∀ a ∈ l, a ∈ S) :
    createList l ∈ modeAlgebra S := by
  refine list_prod_mem fun x hx ↦ ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  exact cdag_mem_modeAlgebra (h a ha)

theorem destroyList_mem {S : Set n} {l : List n} (h : ∀ a ∈ l, a ∈ S) :
    destroyList l ∈ modeAlgebra S := by
  refine list_prod_mem fun x hx ↦ ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  exact c_mem_modeAlgebra (h a (List.mem_reverse.1 ha))

theorem paritySign_succ (k : ℕ) : paritySign ((k + 1 : ℕ) : ZMod 2) = -paritySign (k : ZMod 2) := by
  rw [Nat.cast_add, paritySign_add, Nat.cast_one, paritySign_one, mul_neg, mul_one]

theorem paritySign_natCast (k : ℕ) : paritySign (k : ZMod 2) = (-1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [paritySign_succ, ih, pow_succ, mul_neg_one]

/-- An operator that anticommutes with the elements of a list passes their product with a sign. -/
theorem mul_list_prod_of_anticomm {A : Type*} [Ring A] [Algebra ℂ A] {x : A} :
    ∀ l : List A, (∀ y ∈ l, x * y = -(y * x)) →
      x * l.prod = paritySign (l.length : ZMod 2) • (l.prod * x)
  | [], _ => by simp
  | y :: l, h => by
    rw [List.prod_cons, ← mul_assoc, h y List.mem_cons_self, neg_mul, mul_assoc,
      mul_list_prod_of_anticomm l fun z hz ↦ h z (List.mem_cons_of_mem _ hz), List.length_cons,
      paritySign_succ, neg_smul, mul_smul_comm, mul_assoc]

theorem parity_mul_createList (l : List n) :
    parity * createList l = paritySign (l.length : ZMod 2) • (createList l * parity) := by
  have h := mul_list_prod_of_anticomm (x := (parity : Module.End ℂ (Fock n))) (l.map cdag)
    fun y hy ↦ by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
      exact parity_anticomm_cdag a
  rwa [List.length_map] at h

omit [DecidableEq n] in
theorem parity_mul_destroyList (l : List n) :
    parity * destroyList l = paritySign (l.length : ZMod 2) • (destroyList l * parity) := by
  have h := mul_list_prod_of_anticomm (x := (parity : Module.End ℂ (Fock n))) (l.reverse.map c)
    fun y hy ↦ by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
      exact parity_anticomm_c a
  rwa [List.length_map, List.length_reverse] at h

/-- The product of an even number of creation operators is even. -/
theorem createList_mem_even {S : Set n} {l : List n} (h : ∀ a ∈ l, a ∈ S)
    (hl : (l.length : ZMod 2) = 0) : createList l ∈ evenModeAlgebra S := by
  refine mem_evenModeAlgebra_iff.2 ⟨createList_mem h, ?_⟩
  have h1 := parity_mul_createList l
  rwa [hl, paritySign_zero, one_smul] at h1

theorem destroyList_mem_even {S : Set n} {l : List n} (h : ∀ a ∈ l, a ∈ S)
    (hl : (l.length : ZMod 2) = 0) : destroyList l ∈ evenModeAlgebra S := by
  refine mem_evenModeAlgebra_iff.2 ⟨destroyList_mem h, ?_⟩
  have h1 := parity_mul_destroyList l
  rwa [hl, paritySign_zero, one_smul] at h1

/-- **Products of creation operators commute up to the sign of their lengths.** -/
theorem createList_mul_createList (l l' : List n) :
    createList l * createList l' =
      paritySign ((l.length : ZMod 2) * (l'.length : ZMod 2)) • (createList l' * createList l) := by
  induction l with
  | nil => rw [createList_nil, one_mul, mul_one, List.length_nil, Nat.cast_zero, zero_mul,
      paritySign_zero, one_smul]
  | cons a l ih =>
    have h := mul_list_prod_of_anticomm (x := cdag a) (l'.map cdag) fun y hy ↦ by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
      exact eq_neg_of_add_eq_zero_left (cdag_cdag a b)
    rw [List.length_map] at h
    change cdag a * createList l' = _ • (createList l' * cdag a) at h
    rw [createList_cons, mul_assoc, ih, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, smul_smul,
      ← paritySign_add, mul_assoc, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

theorem c_mul_createList {a : n} {l : List n} (h : a ∉ l) :
    c a * createList l = paritySign (l.length : ZMod 2) • (createList l * c a) := by
  have h1 := mul_list_prod_of_anticomm (x := c a) (l.map cdag) fun y hy ↦ by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact eq_neg_of_add_eq_zero_left (c_cdag_of_ne fun h' ↦ h (h' ▸ hb))
  rwa [List.length_map] at h1

/-- Creation operators of other modes keep a mode empty. -/
theorem c_createList_eq_zero {a : n} {l : List n} (h : a ∉ l) {w : Fock n} (hw : c a w = 0) :
    c a (createList l w) = 0 := by
  have h1 := DFunLike.congr_fun (c_mul_createList h) w
  rw [LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, hw, map_zero,
    smul_zero] at h1
  exact h1

/-- **The contraction of equal lists.** -/
theorem destroyList_createList_self {l : List n} (hl : l.Nodup) {w : Fock n}
    (hw : ∀ a ∈ l, c a w = 0) : destroyList l (createList l w) = w := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have h1 := DFunLike.congr_fun (c_cdag_self a) (createList l w)
    rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      c_createList_eq_zero hl.1 (hw a List.mem_cons_self), map_zero, add_zero] at h1
    rw [destroyList_cons, createList_cons, mul_apply_eq_comp, mul_apply_eq_comp, h1]
    exact ih hl.2 fun b hb ↦ hw b (List.mem_cons_of_mem _ hb)

omit [DecidableEq n] in
theorem exists_destroyList_eq {a : n} : ∀ {l : List n}, a ∈ l → ∃ y, destroyList l = y * c a
  | b :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, destroyList_cons _ _⟩
    · obtain ⟨y, hy⟩ := exists_destroyList_eq h
      refine ⟨-(y * c b), ?_⟩
      rw [destroyList_cons, hy, mul_assoc, eq_neg_of_add_eq_zero_left (c_c a b), mul_neg, neg_mul,
        mul_assoc]

theorem exists_createList_eq {a : n} : ∀ {l : List n}, a ∈ l → ∃ y, createList l = cdag a * y
  | b :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, createList_cons _ _⟩
    · obtain ⟨y, hy⟩ := exists_createList_eq h
      refine ⟨-(cdag b * y), ?_⟩
      rw [createList_cons, hy, ← mul_assoc, eq_neg_of_add_eq_zero_left (cdag_cdag b a), mul_neg,
        neg_mul, mul_assoc]

/-- **The contraction of different lists is zero.** -/
theorem emptyProj_destroyList_createList_eq_zero [Fintype n] {S : Set n} {l l' : List n}
    {w : Fock n} (hw : ∀ a ∈ l, c a w = 0) (hS : ∀ a ∈ l', a ∈ S)
    (h : ¬∀ a, a ∈ l ↔ a ∈ l') : emptyProj S (destroyList l (createList l' w)) = 0 := by
  push Not at h
  obtain ⟨a, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · obtain ⟨y, hy⟩ := exists_destroyList_eq h1
    rw [hy, mul_apply_eq_comp, c_createList_eq_zero h2 (hw a h1), map_zero, map_zero]
  · obtain ⟨y, hy⟩ := exists_createList_eq h2
    have h3 := mul_list_prod_of_anticomm (x := cdag a) (l.reverse.map c) fun y hy ↦ by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      exact eq_neg_of_add_eq_zero_right (c_cdag_of_ne fun h' ↦ h1 (h' ▸ List.mem_reverse.1 hb))
    change cdag a * destroyList l = _ • (destroyList l * cdag a) at h3
    have h4 := congrArg (fun x ↦ emptyProj S * x) h3
    simp only [mul_smul_comm] at h4
    rw [← mul_assoc, emptyProj_mul_cdag (hS a h2), zero_mul, eq_comm] at h4
    have h5 : emptyProj S * (destroyList l * cdag a) = 0 := by
      have h6 := congrArg (fun x ↦ paritySign ((l.reverse.map (c (n := n))).length : ZMod 2) • x) h4
      simpa only [smul_smul, paritySign_mul_self, one_smul, smul_zero] using h6
    have h7 := DFunLike.congr_fun h5 (y w)
    rw [hy]
    simpa only [mul_apply_eq_comp, LinearMap.zero_apply] using h7

end FermionFock

end LGT

end
