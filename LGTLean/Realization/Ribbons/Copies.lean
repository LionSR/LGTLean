/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.Ribbons.Storage

/-!
# How many copies of one torus can store another?

An elementary divisor absent from the storage cannot be supplied by
taking more copies. Each obstruction is visible to just two experiments.
If, at each primary factor separately, a nonzero matrix implements the
two required compressions, one isometry works for all directions.
-/

open Finset Matrix

noncomputable section

namespace LGT.Ribbons

variable {G : Type*} [AddCommGroup G]
variable {H : Type*} [AddCommGroup H]

/-- Primary coordinates of a stack of `n` copies. -/
def Factors.copies (A : Factors G) (n : ℕ) : Factors (Fin n → G) where
  ι := Fin n × A.ι
  fin := inferInstance
  p i := A.p i.2
  k i := A.k i.2
  prime i := A.prime i.2
  form :=
    { toFun := fun x i ↦ A.form (x i.1) i.2
      invFun := fun y j ↦ A.form.symm (fun i ↦ y (j, i))
      left_inv := fun x ↦ funext fun j ↦ A.form.symm_apply_apply (x j)
      right_inv := fun y ↦ by
        funext i
        simp
      map_add' := fun x y ↦ by
        funext i
        simp }

theorem Factors.copies_mult (A : Factors G) (n p k : ℕ) :
    (A.copies n).mult p k = n * A.mult p k := by
  rw [Factors.mult, Factors.mult, card_filter, card_filter]
  change (∑ i : Fin n × A.ι, if A.p i.2 = p ∧ A.k i.2 = k then 1 else 0) = _
  rw [Fintype.sum_prod_type]
  let b : ℕ := ∑ i : A.ι, if A.p i = p ∧ A.k i = k then 1 else 0
  calc
    _ = ∑ _ : Fin n, b := sum_congr rfl fun _ _ ↦ rfl
    _ = n * b := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

variable [Fintype G] [Fintype H]

section

variable [DecidableEq (Double G)] [DecidableEq (Double H)]

/-- The two pairs of directions testing a cyclic factor of order `p ^ (k + 1)`.
This test by itself does not require the matrix to preserve norms. -/
def Passes (G H : Type*) [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    [DecidableEq (Double G)] [DecidableEq (Double H)] (p k : ℕ) : Prop :=
  ∃ V : Matrix (Double G) (Double H) ℂ, V ≠ 0 ∧
    Respects (torus G) (torus H) 0 (p ^ (k + 1)) V ∧
    Respects (torus G) (torus H) (p ^ k) (p ^ (k + 1)) V

theorem Stores.passes (h : Stores G H) (p k : ℕ) : Passes G H p k := by
  obtain ⟨V, hV, hs⟩ := h
  refine ⟨V, ?_, ?_, ?_⟩
  · rintro rfl
    simp at hV
  · simpa only [one_smul] using hs 1 0 (p ^ (k + 1))
  simpa only [one_smul] using hs 1 (p ^ k) (p ^ (k + 1))

/-- The two tests at each input divisor suffice. The witnesses on the right
need not agree, even up to a change of basis or normalization. -/
theorem stores_iff_passes (B : Factors H) :
    Stores G H ↔ ∀ i : B.ι, Passes G H (B.p i) (B.k i) := by
  refine ⟨fun h i ↦ h.passes _ _, fun h ↦ ?_⟩
  let A : Factors G := Classical.arbitrary _
  rw [stores_iff_mult_le A B]
  intro p hp k
  by_cases hb : B.mult p k = 0
  · exact hb.trans_le (Nat.zero_le _)
  obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hb)
  obtain ⟨-, he, hk⟩ := mem_filter.mp hi
  obtain ⟨V, hV, h₀, h₁⟩ := h i
  rw [he, hk] at h₀ h₁
  exact mult_le A B hp k hV h₀ h₁

end

/-- At every finite pair of copy numbers, exact storage amounts to one
linear inequality per elementary divisor. -/
theorem stores_copies_iff (A : Factors G) (B : Factors H) (n m : ℕ)
    [DecidableEq (Double (Fin n → G))] [DecidableEq (Double (Fin m → H))] :
    Stores (Fin n → G) (Fin m → H) ↔
      ∀ p, Nat.Prime p → ∀ k, m * B.mult p k ≤ n * A.mult p k := by
  simp only [stores_iff_mult_le (A.copies n) (B.copies m), Factors.copies_mult]

open scoped Classical in
/-- A missing factor obstructs storage even of a single input in
arbitrarily many copies of the storage group. -/
theorem not_stores_copies (A : Factors G) (B : Factors H) {p : ℕ} (hp : Nat.Prime p)
    {k : ℕ} (ha : A.mult p k = 0) (hb : 0 < B.mult p k) (n : ℕ) :
    ¬ Stores (Fin n → G) H := by
  intro h
  have he := h.mult_le (A.copies n) B p hp k
  rw [Factors.copies_mult, ha, mul_zero] at he
  exact hb.not_ge he

/-- A single cyclic primary factor. -/
def Factors.cyclic {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    Factors (ZMod (p ^ (k + 1))) where
  ι := Unit
  fin := inferInstance
  p _ := p
  k _ := k
  prime _ := hp
  form :=
    { toFun := fun x _ ↦ x
      invFun := fun y ↦ y ()
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

theorem Factors.cyclic_mult {p : ℕ} (hp : Nat.Prime p) (k q l : ℕ) :
    (Factors.cyclic hp k).mult q l = if p = q ∧ k = l then 1 else 0 := by
  rw [Factors.mult, card_filter]
  change (∑ _i : Unit, if p = q ∧ k = l then 1 else 0) = _
  simp

open scoped Classical in
/-- If the input contains at least one layer and all its layers have
cyclic group of a given prime power order, storage in layers of a different
prime power order is impossible, irrespective of the copy numbers. -/
theorem stores_homogeneous_iff {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (k l n : ℕ) {m : ℕ} (hm : 0 < m) [NeZero (p ^ (k + 1))] [NeZero (q ^ (l + 1))] :
    Stores (Fin n → ZMod (p ^ (k + 1))) (Fin m → ZMod (q ^ (l + 1))) ↔
      p = q ∧ k = l ∧ m ≤ n := by
  rw [stores_copies_iff (Factors.cyclic hp k) (Factors.cyclic hq l) n m]
  simp only [Factors.cyclic_mult]
  constructor
  · intro h
    have hc := h q hq l
    simp only [and_self, ite_true, mul_one] at hc
    split at hc
    · rename_i he
      exact ⟨he.1, he.2, by simpa using hc⟩
    simp [hm.ne'] at hc
  rintro ⟨rfl, rfl, hmn⟩ a _ b
  exact Nat.mul_le_mul_right _ hmn

end LGT.Ribbons
