/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CommutingPencil.CubicPair

/-!
# Invariant coordinate subspaces

Suppose a left null vector has full support, as does every nonzero right
null vector. Then no proper nonempty set of coordinates is invariant.
To apply this observation after a
change of basis, start from a matrix with zero column sums and nonpositive
off-diagonal entries. A cut argument gives the sign of a right null
vector.

For a cubic pair as in arXiv:2110.03521v1, equation (51b), this criterion
allows one to pass from weak to strict inequalities off the diagonal.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.CommutingPencil

variable {ι : Type*} {A B : Matrix ι ι ℝ}

/-- Every proper nonempty set of columns has a nonzero entry outside the
corresponding set of rows. -/
def Crosses (A : Matrix ι ι ℝ) : Prop :=
  ∀ S : Set ι, S.Nonempty → Sᶜ.Nonempty → ∃ j ∈ S, ∃ i ∉ S, A i j ≠ 0

theorem Crosses.of_imp (h : Crosses A) (he : ∀ i j, i ≠ j → A i j ≠ 0 → B i j ≠ 0) :
    Crosses B := by
  intro S hs ht
  obtain ⟨j, hj, i, hi, hij⟩ := h S hs ht
  exact ⟨j, hj, i, hi, he i j (fun heq ↦ hi (heq ▸ hj)) hij⟩

theorem crosses_of_adjacent {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hl : ∀ j : Fin n, M j.succ j.castSucc ≠ 0)
    (hr : ∀ j : Fin n, M j.castSucc j.succ ≠ 0) : Crosses M := by
  rintro S ⟨i, hi⟩ ⟨k, hk⟩
  by_contra! h
  have he : ∀ j : Fin (n + 1), j ∈ S ↔ 0 ∈ S := by
    refine Fin.induction Iff.rfl ?_
    intro j ih
    rw [← ih]
    exact ⟨fun hj ↦ by_contra fun hn ↦ hr j (h _ hj _ hn),
      fun hj ↦ by_contra fun hn ↦ hl j (h _ hj _ hn)⟩
  exact hk ((he k).mpr ((he i).mp hi))

variable [Fintype ι]

/-- Test the equation by the indicator of the positive set of a solution.
A zero or negative coordinate would force a strictly positive sum. -/
theorem Crosses.positive (h : Crosses A) (hs : (1 : ι → ℝ) ᵥ* A = 0)
    (ha : ∀ i j, i ≠ j → A i j ≤ 0) {x : ι → ℝ} (hx : A *ᵥ x = 0)
    (hp : ∃ j, 0 < x j) : ∀ i, 0 < x i := by
  let S := {j | 0 < x j}
  let w : ι → ℝ := fun i ↦ if 0 < x i then 1 else 0
  let f (i j : ι) := (w i - w j) * A i j * x j
  have he : ∑ j, ∑ i, f i j = 0 := by
    have hc (j : ι) : ∑ i, A i j = 0 := by
      simpa [vecMul, dotProduct] using congrFun hs j
    have ht (j : ι) : ∑ i, f i j = (w ᵥ* A) j * x j := by
      simp only [f, ← sum_mul, sub_mul, sum_sub_distrib, ← mul_sum, hc, mul_zero,
        zero_mul, sub_zero, vecMul, dotProduct]
    simp_rw [ht]
    change (w ᵥ* A) ⬝ᵥ x = 0
    rw [← dotProduct_mulVec, hx, dotProduct_zero]
  have hn (i j : ι) : 0 ≤ f i j := by
    by_cases hij : i = j
    · simp [f, hij]
    have ha' := ha i j hij
    by_cases hi : 0 < x i <;> by_cases hj : 0 < x j
    · simp [f, w, hi, hj]
    · simpa [f, w, hi, hj] using mul_nonneg_of_nonpos_of_nonpos ha' (le_of_not_gt hj)
    · simpa [f, w, hi, hj] using mul_nonpos_of_nonpos_of_nonneg ha' hj.le
    · simp [f, w, hi, hj]
  intro k
  by_contra hk
  obtain ⟨j, hj, i, hi, hij⟩ := h S hp ⟨k, hk⟩
  have hpj : 0 < x j := hj
  have hni : ¬0 < x i := hi
  have ha' := lt_of_le_of_ne (ha i j (fun h ↦ hi (h ▸ hj))) hij
  have hf : 0 < f i j := by
    simp only [f, w, ite_eq_right hni, ite_eq_left hpj, zero_sub, neg_one_mul]
    exact mul_pos (neg_pos.mpr ha') hpj
  exact (ne_of_gt (sum_pos' (fun j _ ↦ sum_nonneg fun i _ ↦ hn i j)
    ⟨j, mem_univ j, sum_pos' (fun i _ ↦ hn i j) ⟨i, mem_univ i, hf⟩⟩)) he

/-- A closed set of columns would support a nontrivial null vector. -/
theorem crosses_of_kernels {w : ι → ℝ} (hs : w ᵥ* A = 0) (hw : ∀ i, w i ≠ 0)
    (hr : ∀ x : ι → ℝ, A *ᵥ x = 0 → x ≠ 0 → ∀ i, x i ≠ 0) : Crosses A := by
  classical
  rintro S ⟨a, ha⟩ ⟨b, hb⟩
  by_contra! h
  let N : Matrix ι ι ℝ := .of fun i j ↦ if j ∈ S then A i j else (1 : Matrix ι ι ℝ) i j
  let v : ι → ℝ := fun i ↦ if i ∈ S then w i else 0
  have hl : v ᵥ* N = 0 := by
    funext j
    by_cases hj : j ∈ S
    · rw [← hs]
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · simp [v, N, hi, hj]
      · simp [v, N, hi, hj, h j hj i hi]
    · simp [vecMul, dotProduct, N, hj, Matrix.one_apply, v]
  have hn : ¬ Function.Injective N.mulVec := by
    intro hn
    have he := (vecMul_injective_iff_isUnit.mpr (mulVec_injective_iff_isUnit.mp hn))
      (hl.trans (zero_vecMul N).symm)
    exact hw a (by simpa [v, ha] using congrFun he a)
  obtain ⟨x, y, he, hne⟩ := Function.not_injective_iff.mp hn
  let z := x - y
  have hz : N *ᵥ z = 0 := by rw [show z = x - y from rfl, mulVec_sub, he, sub_self]
  have hout (i : ι) (hi : i ∉ S) : z i = 0 := by
    have row : N i = (1 : Matrix ι ι ℝ) i := by
      funext j
      by_cases hj : j ∈ S
      · simp [N, hj, h j hj i hi, Matrix.one_apply_ne (show i ≠ j from fun e ↦ hi (e ▸ hj))]
      · simp [N, hj]
    have he : N i ⬝ᵥ z = 0 := congrFun hz i
    rw [row] at he
    simpa [dotProduct, Matrix.one_apply] using he
  have hk : A *ᵥ z = 0 := by
    rw [← hz]
    funext i
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ S
    · simp [N, hj]
    · simp [hout j hj]
  exact hr z hk (sub_ne_zero.mpr hne) b (hout b hb)

variable [DecidableEq ι]

/-- A change of basis preserves the conclusion if its column sums are
nonzero and every row of its inverse has constant strict sign. -/
theorem Crosses.change (h : Crosses A) (hs : (1 : ι → ℝ) ᵥ* A = 0)
    (ha : ∀ i j, i ≠ j → A i j ≤ 0) {W U : Matrix ι ι ℝ}
    (hu : U * W = 1) (he : A * W = W * B) (hw : ∀ i, ((1 : ι → ℝ) ᵥ* W) i ≠ 0)
    (hp : ∀ i, ∃ c : ℝ, ∀ j, 0 < c * U i j) : Crosses B := by
  have hl : ((1 : ι → ℝ) ᵥ* W) ᵥ* B = 0 := by
    rw [vecMul_vecMul, ← he, ← vecMul_vecMul, hs, zero_vecMul]
  apply crosses_of_kernels hl hw
  intro x hx hn i hi
  let y := W *ᵥ x
  have hk : A *ᵥ y = 0 := by
    rw [show y = W *ᵥ x from rfl, mulVec_mulVec, he, ← mulVec_mulVec, hx, mulVec_zero]
  have hy : U *ᵥ y = x := by rw [show y = W *ᵥ x from rfl, mulVec_mulVec, hu, one_mulVec]
  have hne : y ≠ 0 := fun h ↦ hn (by rw [← hy, h, mulVec_zero])
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  obtain ⟨c, hc⟩ := hp i
  have ht (z : ι → ℝ) (hz : ∀ k, 0 < z k) : (U *ᵥ z) i ≠ 0 := by
    have hp' : 0 < c * (U *ᵥ z) i := by
      simp only [mulVec, dotProduct, mul_sum, ← mul_assoc]
      exact sum_pos (fun k _ ↦ mul_pos (hc k) (hz k)) ⟨j, mem_univ j⟩
    exact right_ne_zero_of_mul (ne_of_gt hp')
  rcases lt_or_gt_of_ne hj with hj | hj
  · have hk' : A *ᵥ -y = 0 := by rw [mulVec_neg, hk, neg_zero]
    apply ht (-y) (h.positive hs ha hk' ⟨j, neg_pos.mpr hj⟩)
    rw [mulVec_neg, hy, Pi.neg_apply, hi, neg_zero]
  · exact ht y (h.positive hs ha hk ⟨j, hj⟩) (by rw [hy, hi])

/-- A signed version for a normalised eigenbasis. The signs in the
normalisation also conjugate the inverse basis to a positive matrix. -/
theorem Crosses.coordinates {V : Matrix ι ι ℝ} {w : ι → ℝ}
    (h : Crosses A) (hs : w ᵥ* A = 0) (hw : ∀ i, w i * w i = 1)
    (ha : ∀ i j, i ≠ j → w i * w j * A i j ≤ 0) (hv : IsUnit V)
    (he : w ᵥ* V = w) (hp : ∀ i j, 0 < w i * w j * V⁻¹ i j) :
    Crosses (coordinates V V A) := by
  let S := diagonal w
  have hn (i : ι) : w i ≠ 0 := left_ne_zero_of_mul (by rw [hw i]; exact one_ne_zero)
  have hS : S * S = 1 := by simp [S, diagonal_mul_diagonal, hw]
  have hw' : (1 : ι → ℝ) ᵥ* S = w := by ext; simp [S, vecMul_diagonal]
  have e (i j : ι) : (S * A * S) i j = w i * w j * A i j := by
    simp only [S, diagonal_mul, mul_diagonal]
    ring
  have hc : Crosses (S * A * S) := h.of_imp fun i j _ hij ↦ by
    rw [e]
    exact mul_ne_zero (mul_ne_zero (hn _) (hn _)) hij
  have hd := (isUnit_iff_isUnit_det V).mp hv
  apply hc.change (W := S * V) (U := V⁻¹ * S)
  · rw [← vecMul_vecMul, ← vecMul_vecMul, hw', hs, zero_vecMul]
  · intro i j hij
    rw [e]
    exact ha i j hij
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc V⁻¹, hS, mul_one, nonsing_inv_mul _ hd]
  · simp only [coordinates_apply, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S S, hS, one_mul, mul_nonsing_inv_cancel_left _ _ hd]
  · rw [← vecMul_vecMul, hw', he]
    exact hn
  · intro i
    refine ⟨w i, fun j ↦ ?_⟩
    rw [show S = diagonal w from rfl, mul_diagonal, mul_comm (V⁻¹ i j), ← mul_assoc]
    exact hp i j

/-- In a cubic pair a missing entry also excludes all two-step paths
between the same vertices if there is no cancellation off the diagonal. -/
theorem IsCubicPair.positive {x : ι → ℝ} {a : ℝ} (h : IsCubicPair (diagonal x) A a)
    (hc : Crosses A) (ha : ∀ i j, i ≠ j → 0 ≤ A i j) :
    ∀ i j, i ≠ j → 0 < A i j := by
  intro i j hij
  by_contra! hle
  let S : Set ι := {k | k = j ∨ 0 < A k j}
  have hi : i ∉ S := fun hi ↦ hi.elim hij (not_lt.mpr hle)
  obtain ⟨k, hk, l, hl, hlk⟩ := hc S ⟨j, Or.inl rfl⟩ ⟨i, hi⟩
  have hlj : l ≠ j := fun e ↦ hl (Or.inl e)
  have he : A l j = 0 := le_antisymm (le_of_not_gt fun h ↦ hl (Or.inr h)) (ha l j hlj)
  have hk' : 0 < A k j := hk.resolve_left fun e ↦ hlk (by rw [e, he])
  have hlk' := lt_of_le_of_ne (ha l k (fun e ↦ hl (e ▸ hk))) (Ne.symm hlk)
  have hp : 0 < (A * A) l j := by
    refine sum_pos' ?_ ⟨k, mem_univ k, mul_pos hlk' hk'⟩
    intro b _
    by_cases hb : l = b
    · simp [← hb, he]
    by_cases hb' : b = j
    · simp [hb', he]
    exact mul_nonneg (ha l b hb) (ha b j hb')
  have hz := h.offDiag hlj
  rw [he, mul_zero] at hz
  exact (mul_pos (by norm_num : (0 : ℝ) < 6) hp).ne hz

end ManyBody.CommutingPencil
