/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HoppingBlocks
import Mathlib.Basic.Complex.BigOperators

/-!
# The independent middle sector

Representatives at half filling carry either two real skew matrices, or
one traceless skew-Hermitian matrix. This file gives the coordinate tests,
their inverses, and the number of representatives. Move to QICLean with HoppingGraph.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

open Matrix

namespace ManyBody.Hopping

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (t : V)

/-- Representatives at half filling. Empty for odd orders. -/
abbrev Middle := {S : Rep t // S.val.card = S.valᶜ.card}

theorem middle_empty (hn : Odd (Fintype.card V)) : IsEmpty (Middle t) := by
  constructor
  intro S
  have h := Finset.card_add_card_compl S.val.val
  rw [← S.property] at h
  exact Nat.not_even_iff_odd.mpr hn ⟨_, h.symm⟩

theorem card_middle {k : ℕ} (hn : Fintype.card V = k + k) :
    2 * Fintype.card (Middle t) = (Fintype.card V).choose k := by
  rw [← card_sector, Fintype.card_subtype, Fintype.card_subtype]
  have e := sum_sheets t (fun S ↦ if S.card = k then (1 : ℕ) else 0)
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one] at e
  have count (s : Finset (Rep t)) : s.card = ∑ _ ∈ s, (1 : ℕ) := by simp
  rw [e, count, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have := Finset.card_add_card_compl S.val
  split_ifs <;> lia

variable {t} {X Y : Matrix (Rep t) (Rep t) ℝ}

/-- The middle submatrix. -/
def mid (X : Matrix (Rep t) (Rep t) ℝ) : Matrix (Middle t) (Middle t) ℝ :=
  X.submatrix Subtype.val Subtype.val

/-- Zero extension from the middle weight. -/
def extendMid (P : Matrix (Middle t) (Middle t) ℝ) : Matrix (Rep t) (Rep t) ℝ :=
  fun S T ↦ if h : S.val.card = S.valᶜ.card ∧ T.val.card = T.valᶜ.card
    then P ⟨S, h.1⟩ ⟨T, h.2⟩ else 0

@[simp] theorem mid_extend (P : Matrix (Middle t) (Middle t) ℝ) :
    mid (extendMid P) = P := by
  ext S T
  simp [mid, extendMid, S.property, T.property]

@[simp] theorem trace_extend (P : Matrix (Middle t) (Middle t) ℝ) :
    (extendMid P).trace = P.trace := by
  rw [Matrix.trace, Matrix.trace]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun S : Rep t ↦
    S.val.card = S.valᶜ.card))]
  · rw [Finset.sum_subtype _ (p := fun S : Rep t ↦ S.val.card = S.valᶜ.card) (by simp)]
    exact Finset.sum_congr rfl fun S _ ↦ by simp [extendMid, S.property]
  · intro S _ hs
    simp [extendMid, show S.val.card ≠ S.valᶜ.card by simpa using hs]

private theorem extend_symm {P : Matrix (Middle t) (Middle t) ℝ} {a : ℝ}
    (h : Pᵀ = -(a • P)) : (extendMid P)ᵀ = -(a • extendMid P) := by
  ext S T
  rw [Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply]
  unfold extendMid
  by_cases e : S.val.card = S.valᶜ.card ∧ T.val.card = T.valᶜ.card
  · rw [dite_eq_left e.symm, dite_eq_left e]
    exact congrFun (congrFun h ⟨S, e.1⟩) ⟨T, e.2⟩
  rw [dite_eq_right (mt And.symm e), dite_eq_right e, smul_zero, neg_zero]

/-- Matrix shape in signed complement coordinates. -/
def Shape {I : Type*} [Fintype I] (d : ℝ) (P Q : Matrix I I ℝ) : Prop :=
  Pᵀ = -P ∧ Qᵀ = -(d • Q) ∧ Q.trace = 0

variable {f : V → Bool}

theorem Blocks.shape (b : Blocks t f X Y) : Shape (phase f Finset.univ) (mid X) (mid Y) := by
  have e : extendMid (mid Y) = Y := by
    ext S T
    unfold extendMid
    split
    · rfl
    · rename_i h
      rw [b.middle S T (mt (middle_iff _ _).mp h)]
  refine ⟨?_, ?_, ?_⟩
  · rw [mid, Matrix.transpose_submatrix, b.skew]
    rfl
  · rw [mid, Matrix.transpose_submatrix, b.transpose]
    rfl
  rw [← trace_extend, e, b.traceless]

/-- Every admissible middle block is supported independently of the other weights. -/
theorem Shape.blocks {P Q : Matrix (Middle t) (Middle t) ℝ}
    (h : Shape (phase f Finset.univ) P Q) : Blocks t f (extendMid P) (extendMid Q) := by
  refine ⟨?_, extend_symm h.2.1, by rw [trace_extend, h.2.2], ?_, ?_⟩
  · simpa using extend_symm (a := 1) (P := P) (by simpa using h.1)
  · intro S T he
    have := Finset.card_add_card_compl S.val
    have := Finset.card_add_card_compl T.val
    exact dite_eq_right (by lia)
  · intro S T he
    exact dite_eq_right (mt (middle_iff S T).mpr he)

section Matrices
variable {I : Type*} [Fintype I] {P Q : Matrix I I ℝ}

private theorem skew_trace (h : Pᵀ = -P) : P.trace = 0 := by
  have := congrArg Matrix.trace h
  rw [Matrix.trace_transpose, Matrix.trace_neg] at this
  linarith

/-- In the two eigenspaces of signed complement the actions are P+Q and P-Q. -/
theorem shape_split : Shape 1 P Q ↔ (P + Q)ᵀ = -(P + Q) ∧ (P - Q)ᵀ = -(P - Q) := by
  simp only [Shape, one_smul, Matrix.transpose_add, Matrix.transpose_sub]
  constructor
  · rintro ⟨h, g, _⟩
    rw [h, g]
    constructor <;> abel
  rintro ⟨h, g⟩
  have hs (i j : I) : P j i = -P i j ∧ Q j i = -Q i j := by
    have a := congrFun (congrFun h i) j
    have b := congrFun (congrFun g i) j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.transpose_apply, Matrix.sub_apply] at a b
    constructor <;> linarith
  have hq : Qᵀ = -Q := by ext i j; exact (hs i j).2
  exact ⟨by ext i j; exact (hs i j).1, hq, skew_trace hq⟩

omit [Fintype I] in
theorem split_surjective (U W : Matrix I I ℝ) : ∃ P Q, P + Q = U ∧ P - Q = W := by
  refine ⟨(2⁻¹ : ℝ) • (U + W), (2⁻¹ : ℝ) • (U - W), ?_, ?_⟩ <;>
    ext i j <;> simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;>
      ring

/-- The complex matrix whose realification is the pair of blocks. -/
def complexBlock (P Q : Matrix I I ℝ) : Matrix I I ℂ := fun i j ↦ ⟨P i j, Q i j⟩

omit [Fintype I] in
theorem complex_surjective (C : Matrix I I ℂ) : ∃ P Q, complexBlock P Q = C :=
  ⟨fun i j ↦ (C i j).re, fun i j ↦ (C i j).im, rfl⟩

/-- The negative-square case is exactly the special unitary Lie algebra:
the imaginary symmetric part must be traceless. -/
theorem shape_complex :
    Shape (-1) P Q ↔ (complexBlock P Q)ᴴ = -complexBlock P Q ∧
      (complexBlock P Q).trace = 0 := by
  have re : (complexBlock P Q).trace.re = P.trace := by
    simp [Matrix.trace, Complex.re_sum, complexBlock]
  have im : (complexBlock P Q).trace.im = Q.trace := by
    simp [Matrix.trace, Complex.im_sum, complexBlock]
  simp only [Shape, neg_smul, one_smul, neg_neg]
  constructor
  · rintro ⟨h, g, z⟩
    constructor
    · ext i j
      apply Complex.ext
      · exact congrFun (congrFun h i) j
      · exact congrArg Neg.neg (congrFun (congrFun g i) j)
    exact Complex.ext (re.trans (skew_trace h)) (im.trans z)
  rintro ⟨h, z⟩
  refine ⟨?_, ?_, by rw [← im, z]; rfl⟩
  · ext i j
    exact congrArg Complex.re (congrFun (congrFun h i) j)
  · ext i j
    exact neg_injective (congrArg Complex.im (congrFun (congrFun h i) j))

end Matrices

variable {G : SimpleGraph V} {P Q : Matrix (Middle t) (Middle t) ℝ}

/-- The exact test for an independently supported middle block. -/
theorem middle_iff_shape (hG : G.Connected) (hB : Branching G)
    (hn : 3 ≤ Fintype.card V) (hf : ∀ ⦃i j⦄, G.Adj i j → f i ≠ f j) :
    assemble t f (extendMid P) (extendMid Q) ∈ algebra G ↔ Shape (phase f Finset.univ) P Q := by
  rw [assemble_mem_iff hG hB hn hf]
  exact ⟨fun b ↦ by simpa using b.shape, Shape.blocks⟩

/-- Even colour class. Independent real skew matrices on the two eigenspaces. -/
theorem middle_split (hG : G.Connected) (hB : Branching G)
    (hn : 3 ≤ Fintype.card V) (hf : ∀ ⦃i j⦄, G.Adj i j → f i ≠ f j)
    (he : Even (Finset.univ.filter fun i ↦ f i).card) :
    assemble t f (extendMid P) (extendMid Q) ∈ algebra G ↔
      (P + Q) ∈ LieAlgebra.Orthogonal.so (Middle t) ℝ ∧
      (P - Q) ∈ LieAlgebra.Orthogonal.so (Middle t) ℝ := by
  rw [middle_iff_shape hG hB hn hf, phase_univ, he.neg_one_pow, shape_split,
    LieAlgebra.Orthogonal.mem_so, LieAlgebra.Orthogonal.mem_so]

/-- Odd colour class. Realification of exactly the traceless skew-Hermitian matrices. -/
theorem middle_complex (hG : G.Connected) (hB : Branching G)
    (hn : 3 ≤ Fintype.card V) (hf : ∀ ⦃i j⦄, G.Adj i j → f i ≠ f j)
    (ho : Odd (Finset.univ.filter fun i ↦ f i).card) :
    assemble t f (extendMid P) (extendMid Q) ∈ algebra G ↔
      (complexBlock P Q)ᴴ = -complexBlock P Q ∧ (complexBlock P Q).trace = 0 := by
  rw [middle_iff_shape hG hB hn hf, phase_univ, ho.neg_one_pow, shape_complex]

end ManyBody.Hopping
