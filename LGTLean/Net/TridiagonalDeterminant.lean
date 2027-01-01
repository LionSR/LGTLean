/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Sums of products of two tridiagonal determinants

The determinant of a tridiagonal matrix with the diagonal `a_i` and the products `β_i` of the two
entries next to it satisfies `c_{n+2} = a_{n+1} c_{n+1} - β_n c_n`
(`ManyBody.det_eq_tridiagDet`). If the entries depend on a sequence `f` of labels, `a_i` on `f_i`
and `β_i` on `f_i, f_{i+1}`, the sum over all sequences of the product of two such determinants is
a transfer recursion. It involves the products of determinants whose sizes differ by one, with the
last label fixed (`ManyBody.pairSum_succ`, `ManyBody.leftSum_succ`), provided that the products
`β_i β'_i` vanish.

The file states no gauge theory and belongs in QICLean.
-/

open Finset Matrix

noncomputable section

namespace ManyBody

variable {R : Type*} [CommRing R]

/-- The determinants of the leading blocks of a tridiagonal matrix. -/
def tridiagDet (a β : ℕ → R) : ℕ → R
  | 0 => 1
  | 1 => a 0
  | n + 2 => a (n + 1) * tridiagDet a β (n + 1) - β n * tridiagDet a β n

theorem tridiagDet_congr {a a' β β' : ℕ → R} : ∀ {n : ℕ}, (∀ i < n, a i = a' i) →
    (∀ i, i + 1 < n → β i = β' i) → tridiagDet a β n = tridiagDet a' β' n
  | 0, _, _ => rfl
  | 1, ha, _ => ha 0 Nat.zero_lt_one
  | n + 2, ha, hβ => by
    rw [tridiagDet, tridiagDet, ha _ (by lia), hβ _ (by lia),
      tridiagDet_congr (n := n + 1) (fun i hi ↦ ha i (by lia)) fun i hi ↦ hβ i (by lia),
      tridiagDet_congr (n := n) (fun i hi ↦ ha i (by lia)) fun i hi ↦ hβ i (by lia)]

/-- **The determinant of a tridiagonal matrix.** -/
theorem det_eq_tridiagDet (A : ℕ → ℕ → R) (h1 : ∀ i j, i + 1 < j → A i j = 0)
    (h2 : ∀ i j, j + 1 < i → A i j = 0) : ∀ n : ℕ,
    (of fun i j : Fin n ↦ A i j).det =
      tridiagDet (fun i ↦ A i i) (fun i ↦ A i (i + 1) * A (i + 1) i) n
  | 0 => det_fin_zero
  | 1 => by simp [tridiagDet]
  | n + 2 => by
    have ih1 := det_eq_tridiagDet A h1 h2 (n + 1)
    have ih2 := det_eq_tridiagDet A h1 h2 n
    rw [tridiagDet, ← ih1, ← ih2, det_succ_row _ (Fin.last (n + 1)), Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, sum_eq_zero fun j _ ↦ ?_]
    · have e1 : ((of fun i j : Fin (n + 2) ↦ A i j).submatrix (Fin.last (n + 1)).succAbove
          (Fin.last (n + 1)).succAbove) = of fun i j : Fin (n + 1) ↦ A i j := by
        ext i j
        simp
      have e2 : ((of fun i j : Fin (n + 2) ↦ A i j).submatrix (Fin.last (n + 1)).succAbove
          (Fin.last n).castSucc.succAbove).det =
            A n (n + 1) * (of fun i j : Fin n ↦ A i j).det := by
        rw [det_succ_column _ (Fin.last n), Fin.sum_univ_castSucc, sum_eq_zero fun j _ ↦ ?_]
        · have e3 : ((of fun i j : Fin (n + 2) ↦ A i j).submatrix (Fin.last (n + 1)).succAbove
              (Fin.last n).castSucc.succAbove).submatrix (Fin.last n).succAbove
                (Fin.last n).succAbove = of fun i j : Fin n ↦ A i j := by
            ext i j
            simp [Fin.succAbove, Fin.lt_def]
          rw [e3]
          simp [Fin.succAbove, ← two_mul, pow_mul]
        · have h3 : A j (n + 1) = 0 := h1 _ _ (by simp)
          simp [Fin.succAbove, h3]
      rw [e1, e2]
      have s1 : ((-1 : R) ^ (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) +
          ((Fin.last n).castSucc : Fin (n + 2)))) = -1 := by
        simp only [Fin.val_last, Fin.val_castSucc]
        exact Odd.neg_one_pow ⟨n, by ring⟩
      have s2 : ((-1 : R) ^ (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) +
          (Fin.last (n + 1) : Fin (n + 2)))) = 1 := by
        simp only [Fin.val_last]
        exact Even.neg_one_pow ⟨n + 1, rfl⟩
      rw [s1, s2]
      simp only [of_apply, Fin.val_last, Fin.val_castSucc]
      ring
    · have h3 : A (n + 1) j = 0 := h2 _ _ (by simp)
      simp [h3]

/-! ### Sums over sequences of labels -/

variable {F : Type*} [Fintype F] [Inhabited F]

/-- The extension of a finite sequence of labels. -/
def extend {n : ℕ} (f : Fin n → F) (i : ℕ) : F :=
  if h : i < n then f ⟨i, h⟩ else default

omit [Fintype F] in
theorem extend_snoc_of_lt {n : ℕ} (f : Fin n → F) (φ : F) {i : ℕ} (hi : i < n) :
    extend (Fin.snoc f φ : Fin (n + 1) → F) i = extend f i := by
  rw [extend, extend, dite_eq_left (by lia), dite_eq_left hi]
  exact Fin.snoc_castSucc (α := fun _ ↦ F) φ f ⟨i, hi⟩

omit [Fintype F] in
theorem extend_snoc_self {n : ℕ} (f : Fin n → F) (φ : F) :
    extend (Fin.snoc f φ : Fin (n + 1) → F) n = φ := by
  rw [extend, dite_eq_left (Nat.lt_succ_self n)]
  exact Fin.snoc_last (α := fun _ ↦ F) φ f

omit [Inhabited F] in
theorem sum_snoc {M : Type*} [AddCommMonoid M] {n : ℕ} (G : (Fin (n + 1) → F) → M) :
    ∑ f, G f = ∑ φ, ∑ f : Fin n → F, G (Fin.snoc f φ) := by
  rw [← (Fin.snocEquiv fun _ ↦ F).sum_comp, Fintype.sum_prod_type]
  rfl

variable (a : ℕ → F → R) (β : ℕ → F → F → R)

/-- The leading determinants for a sequence of labels. -/
def labelDet (f : ℕ → F) (n : ℕ) : R :=
  tridiagDet (fun i ↦ a i (f i)) (fun i ↦ β i (f i) (f (i + 1))) n

omit [Fintype F] in
theorem labelDet_snoc_of_le {n m : ℕ} (hm : m ≤ n) (f : Fin n → F) (φ : F) :
    labelDet a β (extend (Fin.snoc f φ : Fin (n + 1) → F)) m = labelDet a β (extend f) m :=
  tridiagDet_congr (fun i hi ↦ by rw [extend_snoc_of_lt f φ (by lia)])
    fun i hi ↦ by rw [extend_snoc_of_lt f φ (by lia), extend_snoc_of_lt f φ (by lia)]

omit [Fintype F] in
theorem labelDet_snoc_zero (f : Fin 0 → F) (φ : F) :
    labelDet a β (extend (Fin.snoc f φ : Fin 1 → F)) 1 = a 0 φ := by
  rw [labelDet, tridiagDet, extend_snoc_self]

omit [Fintype F] in
theorem labelDet_snoc_succ {n : ℕ} (f : Fin n → F) (ψ φ : F) :
    labelDet a β (extend (Fin.snoc (Fin.snoc f ψ : Fin (n + 1) → F) φ : Fin (n + 2) → F)) (n + 2) =
      a (n + 1) φ * labelDet a β (extend (Fin.snoc f ψ : Fin (n + 1) → F)) (n + 1) -
        β n ψ φ * labelDet a β (extend f) n := by
  have h := labelDet_snoc_of_le a β (le_refl (n + 1)) (Fin.snoc f ψ : Fin (n + 1) → F) φ
  have h' := (labelDet_snoc_of_le a β (Nat.le_succ n) (Fin.snoc f ψ : Fin (n + 1) → F) φ).trans
    (labelDet_snoc_of_le a β le_rfl f ψ)
  rw [← h, ← h', labelDet, tridiagDet, extend_snoc_self,
    extend_snoc_of_lt _ φ (Nat.lt_succ_self n), extend_snoc_self]
  rfl

variable (a' : ℕ → F → R) (β' : ℕ → F → F → R)

/-- The sum over the sequences of labels of the product of two determinants. -/
def pairSum (n : ℕ) : R :=
  ∑ f : Fin n → F, labelDet a β (extend f) n * labelDet a' β' (extend f) n

/-- The sum of `c_n c'_{n+1}` with the last label fixed. -/
def leftSum (n : ℕ) (φ : F) : R :=
  ∑ f : Fin n → F, labelDet a β (extend f) n * labelDet a' β' (extend (Fin.snoc f φ)) (n + 1)

theorem pairSum_comm (n : ℕ) : pairSum a β a' β' n = pairSum a' β' a β n :=
  sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem pairSum_zero : pairSum a β a' β' 0 = 1 := by
  simp [pairSum, labelDet, tridiagDet]

theorem pairSum_one : pairSum a β a' β' 1 = ∑ φ, a 0 φ * a' 0 φ := by
  rw [pairSum, sum_snoc]
  simp only [labelDet_snoc_zero, univ_unique, sum_singleton]

theorem leftSum_zero (φ : F) : leftSum a β a' β' 0 φ = a' 0 φ := by
  have h : ∀ f : Fin 0 → F, labelDet a' β' (extend (Fin.snoc f φ)) (0 + 1) = a' 0 φ := fun f ↦
    labelDet_snoc_zero a' β' f φ
  simp only [leftSum, h, univ_unique, sum_singleton]
  simp [labelDet, tridiagDet]

/-- The recursion for the determinants of different sizes. -/
theorem leftSum_succ (n : ℕ) (φ : F) : leftSum a β a' β' (n + 1) φ =
    a' (n + 1) φ * pairSum a β a' β' (n + 1) - ∑ ψ, β' n ψ φ * leftSum a' β' a β n ψ := by
  rw [leftSum, pairSum, sum_snoc, sum_snoc, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun ψ _ ↦ ?_
  rw [leftSum, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun f _ ↦ ?_
  rw [labelDet_snoc_succ]
  ring

/-- **The recursion for the products of determinants of the same size.** -/
theorem pairSum_succ (h : ∀ n ψ φ, β n ψ φ * β' n ψ φ = 0) (n : ℕ) :
    pairSum a β a' β' (n + 2) = (∑ φ, a (n + 1) φ * a' (n + 1) φ) * pairSum a β a' β' (n + 1) -
      (∑ φ, ∑ ψ, a' (n + 1) φ * β n ψ φ * leftSum a β a' β' n ψ) -
        ∑ φ, ∑ ψ, a (n + 1) φ * β' n ψ φ * leftSum a' β' a β n ψ := by
  rw [pairSum, sum_snoc, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun φ _ ↦ ?_
  rw [sum_snoc, pairSum, sum_snoc, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun ψ _ ↦ ?_
  rw [leftSum, leftSum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun f _ ↦ ?_
  rw [labelDet_snoc_succ, labelDet_snoc_succ]
  linear_combination labelDet a β (extend f) n * labelDet a' β' (extend f) n * h n ψ φ

end ManyBody

end
