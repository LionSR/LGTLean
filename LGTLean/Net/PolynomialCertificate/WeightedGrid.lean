/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.Separation

/-!
# A weighted coefficient test

The slot map may now be any injection on a bounded simplex.
In particular it need not be a mixed-radix representation on
the much larger bounding box.

Move the calculation to QICLean once the coefficient certificate
interface has been tested on the vertex inequalities.
-/

open Finset MvPolynomial

noncomputable section

namespace ManyBody.PolynomialCertificate

variable {n d l h q : ℕ} {w : Fin n → ℕ} {P M : MvPolynomial (Fin n) ℕ}
  {x : Fin n →₀ ℕ} {f : (Fin n → ℕ) → ℕ}

/-- Sums of coefficients assigned to each slot. -/
def bucket (f : (Fin n → ℕ) → ℕ) (P : MvPolynomial (Fin n) ℕ) (i : ℕ) :=
  ∑ m ∈ P.support, if i = f m then P.coeff m else 0

theorem bucket_le (f : (Fin n → ℕ) → ℕ) (P : MvPolynomial (Fin n) ℕ) (i : ℕ) :
    bucket f P i ≤ eval (fun _ ↦ 1) P := by
  rw [bucket, eval_eq']
  apply sum_le_sum
  intro m _
  simp only [one_pow, prod_const_one, mul_one]
  split <;> simp

theorem degree_mem (hp : P.totalDegree ≤ d) (hx : x ∈ P.support) : (∑ i, x i) ≤ d := by
  have h := (le_totalDegree hx).trans hp
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h

theorem bucket_at (hf : ∀ x y, (∑ i, x i) ≤ d → (∑ i, y i) ≤ d → f x = f y → x = y)
    (hp : P.totalDegree ≤ d) (hx : (∑ i, x i) ≤ d) : bucket f P (f x) = P.coeff x := by
  rw [bucket, sum_eq_single x, ite_eq_left rfl]
  · intro m hm hm'
    exact ite_eq_right fun h ↦ hm' (DFunLike.coe_injective (hf _ _ hx (degree_mem hp hm) h)).symm
  · intro h
    simp [notMem_support_iff.mp h]

theorem bucket_zero {i : ℕ} (hp : P.totalDegree ≤ d)
    (h : ∀ x, (∑ j, x j) ≤ d → f x ≠ i) : bucket f P i = 0 := by
  exact sum_eq_zero fun m hm ↦ ite_eq_right (h _ (degree_mem hp hm)).symm

theorem pack_bucket (hp : P.totalDegree ≤ d) (hf : ∀ x, (∑ i, x i) ≤ d → f x < l) (q : ℕ) :
    pack q l (bucket f P) = ∑ m ∈ P.support, P.coeff m * q ^ f m := by
  simp only [pack, bucket, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [sum_eq_single_of_mem (f m) (mem_range.mpr (hf m (degree_mem hp hm))), ite_eq_left rfl]
  intro i _ hi
  rw [ite_eq_right hi, zero_mul]

/-- The weights are in units of one coefficient slot. -/
def point (w : Fin n → ℕ) (q : ℕ) (i : Fin n) := q ^ w i

theorem eval_point (w : Fin n → ℕ) (P : MvPolynomial (Fin n) ℕ) (q : ℕ) :
    eval (point w q) P = ∑ m ∈ P.support, P.coeff m * q ^ loc w m := by
  rw [eval_eq']
  simp only [loc, ← Finset.prod_pow_eq_pow_sum, point, ← pow_mul, mul_comm (w _)]

theorem eval_pack (hp : P.totalDegree ≤ d)
    (hf : ∀ x, (∑ i, x i) ≤ d → loc w x < l) (q : ℕ) :
    eval (point w q) P = pack q l (bucket (loc w) P) := by
  rw [eval_point, pack_bucket hp hf]

theorem loc_bound {a : ℕ} (hw : ∀ i, w i ≤ a) (x : Fin n → ℕ) (hx : (∑ i, x i) ≤ d) :
    loc w x < d * a + 1 := by
  apply Nat.lt_succ_of_le
  apply le_trans _ (Nat.mul_le_mul_right a hx)
  rw [sum_mul]
  exact sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hw i)

/-- Carry-free simultaneous comparison, with a mask built using a
shift to avoid the pessimistic size bound on powers of large naturals. -/
def compareSlots (h l p m : ℕ) : Bool :=
  let a := ((((1 : ℕ) <<< ((h + 1) * l)) - 1) / (2 ^ (h + 1) - 1)) <<< h
  ((p + a - m) &&& a) == a

theorem compareSlots_eq (h l p m : ℕ) : compareSlots h l p m = guards h l p m := by
  simp only [compareSlots, guards, mask, Nat.shiftLeft_eq, one_mul, pow_mul, mul_comm _ (2 ^ h)]

theorem coeff_le_of_compare (hs : Separates w d)
    (hf : ∀ x, (∑ i, x i) ≤ d → loc w x < l)
    (hp : P.totalDegree ≤ d) (hm : M.totalDegree ≤ d)
    (hp' : eval (fun _ ↦ 1) P < 2 ^ h) (hm' : eval (fun _ ↦ 1) M < 2 ^ h)
    (hc : compareSlots h l (eval (point w (2 ^ (h + 1))) P)
      (eval (point w (2 ^ (h + 1))) M) = true) (m : Fin n →₀ ℕ) :
    M.coeff m ≤ P.coeff m := by
  by_cases hx : m ∈ M.support
  · have hd := degree_mem hm hx
    rw [compareSlots_eq, eval_pack hp hf, eval_pack hm hf] at hc
    have he := guards_le (fun i _ ↦ (bucket_le _ P i).trans_lt hp')
      (fun i _ ↦ (bucket_le _ M i).trans_lt hm') hc (hf m hd)
    rwa [bucket_at hs hm hd, bucket_at hs hp hd] at he
  · rw [notMem_support_iff.mp hx]
    exact Nat.zero_le _

end ManyBody.PolynomialCertificate

end
