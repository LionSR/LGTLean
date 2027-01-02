/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HoppingBlocks
import Mathlib.Basic.Complex.BigOperators

/-!
# The hopping Lie algebra at half filling

The setting is that of `LGTLean/Net/HoppingBlocks.lean`: a connected bipartite graph `G` on a finite
set `V` with a vertex with three neighbours, and the real Lie algebra `ManyBody.Hopping.algebra G`
on the functions of the subsets of `V`. Its elements are the matrices `assemble t f X Y` with two
real blocks `X` and `Y`, indexed by one set of every pair `{S, Sᶜ}`. This file describes the blocks
`P` and `Q` of `X` and `Y` on the sets with `|V| / 2` elements (`ManyBody.Hopping.Middle t`); all
other entries of `Y` vanish. Let `φ(V) = ±1` be the parity of the number of sites `x` with
`f x = true`. The conditions are `Pᵀ = -P`, `Qᵀ = -φ(V) Q` and `tr Q = 0`
(`ManyBody.Hopping.Shape`), and they are independent of the blocks with fewer particles.

* If `φ(V) = 1`, then `P + Q` and `P - Q` are two arbitrary real skew matrices.
* If `φ(V) = -1`, then `P + i Q` is an arbitrary skew-Hermitian matrix with trace zero.

## Main results

* `ManyBody.Hopping.card_middle`: for `|V| = 2 k` the blocks have the size `(2 k choose k) / 2`.
* `ManyBody.Hopping.middle_iff_shape`: the conditions for a block at half filling.
* `ManyBody.Hopping.middle_split`, `ManyBody.Hopping.middle_complex`: the two cases.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

open Matrix

namespace ManyBody.Hopping

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (t : V)

/-- The chosen sets with as many elements as their complements. There are none if `|V|` is odd. -/
abbrev Middle := {S : Rep t // S.val.card = S.valᶜ.card}

/-- There are no sets with `|V| / 2` elements if `|V|` is odd. -/
theorem middle_empty (hn : Odd (Fintype.card V)) : IsEmpty (Middle t) := by
  constructor
  intro S
  have h := Finset.card_add_card_compl S.val.val
  rw [← S.property] at h
  exact Nat.not_even_iff_odd.mpr hn ⟨_, h.symm⟩

/-- For `|V| = 2 k`, half of the sets with `k` elements are chosen. -/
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

/-- The block of a matrix on the sets with `|V| / 2` elements. -/
def mid (X : Matrix (Rep t) (Rep t) ℝ) : Matrix (Middle t) (Middle t) ℝ :=
  X.submatrix Subtype.val Subtype.val

/-- The matrix on all chosen sets that has the block `P` on the sets with `|V| / 2` elements and is
zero elsewhere. -/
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

/-- `Pᵀ = -P`, `Qᵀ = -d Q` and `tr Q = 0`. -/
def Shape {I : Type*} [Fintype I] (d : ℝ) (P Q : Matrix I I ℝ) : Prop :=
  Pᵀ = -P ∧ Qᵀ = -(d • Q) ∧ Q.trace = 0

variable {f : V → Bool}

/-- If `X` and `Y` are the blocks of an element of the Lie algebra, their restrictions to the sets
with `|V| / 2` elements satisfy `Shape` with `d = φ(V)`. -/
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

/-- If `P` and `Q` satisfy `Shape` with `d = φ(V)`, then their extensions by zero are the blocks of
an element of the Lie algebra. -/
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

/-- For `d = 1`, `Shape 1 P Q` holds if and only if `P + Q` and `P - Q` are skew. -/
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
/-- Every pair of real matrices is of the form `(P + Q, P - Q)`. -/
theorem split_surjective (U W : Matrix I I ℝ) : ∃ P Q, P + Q = U ∧ P - Q = W := by
  refine ⟨(2⁻¹ : ℝ) • (U + W), (2⁻¹ : ℝ) • (U - W), ?_, ?_⟩ <;>
    ext i j <;> simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;>
      ring

/-- The complex matrix `P + i Q`. -/
def complexBlock (P Q : Matrix I I ℝ) : Matrix I I ℂ := fun i j ↦ ⟨P i j, Q i j⟩

omit [Fintype I] in
/-- Every complex matrix is of the form `P + i Q` with real `P` and `Q`. -/
theorem complex_surjective (C : Matrix I I ℂ) : ∃ P Q, complexBlock P Q = C :=
  ⟨fun i j ↦ (C i j).re, fun i j ↦ (C i j).im, rfl⟩

/-- For `d = -1`, `Shape (-1) P Q` holds if and only if `P + i Q` is skew-Hermitian with trace
zero. -/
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

/-- The matrix with the blocks `P` and `Q` on the sets with `|V| / 2` elements and zero elsewhere
belongs to the Lie algebra if and only if `Shape` holds with `d = φ(V)`. -/
theorem middle_iff_shape (hG : G.Connected) (hB : Branching G)
    (hn : 3 ≤ Fintype.card V) (hf : ∀ ⦃i j⦄, G.Adj i j → f i ≠ f j) :
    assemble t f (extendMid P) (extendMid Q) ∈ algebra G ↔ Shape (phase f Finset.univ) P Q := by
  rw [assemble_mem_iff hG hB hn hf]
  exact ⟨fun b ↦ by simpa using b.shape, Shape.blocks⟩

/-- If the number of sites `x` with `f x = true` is even, the matrix with the blocks `P` and `Q`
at half filling belongs to the Lie algebra if and only if `P + Q` and `P - Q` are real skew
matrices. -/
theorem middle_split (hG : G.Connected) (hB : Branching G)
    (hn : 3 ≤ Fintype.card V) (hf : ∀ ⦃i j⦄, G.Adj i j → f i ≠ f j)
    (he : Even (Finset.univ.filter fun i ↦ f i).card) :
    assemble t f (extendMid P) (extendMid Q) ∈ algebra G ↔
      (P + Q) ∈ LieAlgebra.Orthogonal.so (Middle t) ℝ ∧
      (P - Q) ∈ LieAlgebra.Orthogonal.so (Middle t) ℝ := by
  rw [middle_iff_shape hG hB hn hf, phase_univ, he.neg_one_pow, shape_split,
    LieAlgebra.Orthogonal.mem_so, LieAlgebra.Orthogonal.mem_so]

/-- If the number of sites `x` with `f x = true` is odd, the matrix with the blocks `P` and `Q` at
half filling belongs to the Lie algebra if and only if `P + i Q` is skew-Hermitian with trace
zero. -/
theorem middle_complex (hG : G.Connected) (hB : Branching G)
    (hn : 3 ≤ Fintype.card V) (hf : ∀ ⦃i j⦄, G.Adj i j → f i ≠ f j)
    (ho : Odd (Finset.univ.filter fun i ↦ f i).card) :
    assemble t f (extendMid P) (extendMid Q) ∈ algebra G ↔
      (complexBlock P Q)ᴴ = -complexBlock P Q ∧ (complexBlock P Q).trace = 0 := by
  rw [middle_iff_shape hG hB hn hf, phase_univ, ho.neg_one_pow, shape_complex]

end ManyBody.Hopping
