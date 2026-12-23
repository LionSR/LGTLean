/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Operators on a finite basis in the `ℓ¹` norm

Functions on a finite set `Ω` with the norm `‖f‖ = Σ_x |f x|`, and the operators on them. An
operator is determined by the images of the basis functions `|x⟩`, and its norm is the largest
norm of these images: for a matrix, the largest column sum. Eigenvalues do not depend on the
norm, and this one makes the norm of an operator that permutes basis states equal to one whatever
the number of states.

The file also has the two estimates `‖e^a‖ ≤ e^{‖a‖}` and `‖e^a - 1‖ ≤ ‖a‖ e^{‖a‖}` in a Banach
algebra, and the resulting bound for the difference of two conjugations.

This file mentions no gauge theory; it belongs in QICLean. It is stated here for the
perturbation of product vacua (`LGTLean/Reduction/ProductVacuum/Gap.lean`).

## Main definitions

* `LGT.ProductVacuum.L1`, `LGT.ProductVacuum.ket` — the functions on `Ω` and the basis functions.
* `LGT.ProductVacuum.ofColumns`, `LGT.ProductVacuum.ofMatrix`, `LGT.ProductVacuum.diag` — the
  operators with given columns, of a matrix, and multiplication by a function.

## Main results

* `LGT.ProductVacuum.norm_le_of_ket` — the norm is bounded by the norms of the columns.
* `LGT.ProductVacuum.conjExp_of_mul_eq` — `e^{-a} D e^a = D + [D, a]` when `[D, a]` commutes
  with `a`.
* `LGT.ProductVacuum.norm_conj_exp_sub_le` — `e^{-(a+b)} V e^{a+b}` and `e^{-b} V e^{b}` differ
  by at most `2 ‖a‖ ‖V‖ e^{2(‖a‖+‖b‖)}`.
-/

noncomputable section

namespace LGT

namespace ProductVacuum

/-! ### Exponentials in a Banach algebra -/

section Exp

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- `‖e^a‖ ≤ e^{‖a‖}` in a Banach algebra whose unit has norm at most one. -/
theorem norm_exp_le (h1 : ‖(1 : A)‖ ≤ 1) (a : A) : ‖NormedSpace.exp a‖ ≤ Real.exp ‖a‖ := by
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a
  have hR := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖a‖
  rw [← Real.exp_eq_exp_ℝ] at hR
  refine hsum.norm_le_of_bounded hR fun n ↦ ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast, smul_eq_mul]
  gcongr
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using h1
  · exact norm_pow_le' a hn

/-- `‖e^a - 1‖ ≤ ‖a‖ e^{‖a‖}` in a Banach algebra. -/
theorem norm_exp_sub_one_le (a : A) : ‖NormedSpace.exp a - 1‖ ≤ ‖a‖ * Real.exp ‖a‖ := by
  have hsum := (hasSum_nat_add_iff' 1).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a)
  have hR := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖a‖).mul_left ‖a‖
  rw [← Real.exp_eq_exp_ℝ] at hR
  simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
    pow_zero, one_smul] at hsum
  refine hsum.norm_le_of_bounded hR fun n ↦ ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast, smul_eq_mul, mul_left_comm, ← pow_succ']
  gcongr
  · exact Nat.le_succ n
  · exact norm_pow_le' a n.succ_pos

/-- `e^{-a} e^a = 1` in a Banach algebra. -/
theorem exp_neg_mul_exp (a : A) : NormedSpace.exp (-a) * NormedSpace.exp a = 1 := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl a)), neg_add_cancel,
    NormedSpace.exp_zero]

/-- `e^a e^{-a} = 1` in a Banach algebra. -/
theorem exp_mul_exp_neg (a : A) : NormedSpace.exp a * NormedSpace.exp (-a) = 1 := by
  simpa using exp_neg_mul_exp (-a)

/-- The exponential of a sum of commuting elements. -/
theorem exp_add_of_commute {a b : A} (h : Commute a b) :
    NormedSpace.exp (a + b) = NormedSpace.exp a * NormedSpace.exp b := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  exact NormedSpace.exp_add_of_commute h

/-- Conjugation by an exponential, `e^{-a} V e^a`. -/
def conjExp (a V : A) : A :=
  NormedSpace.exp (-a) * V * NormedSpace.exp a

theorem norm_conjExp_le (h1 : ‖(1 : A)‖ ≤ 1) (a V : A) :
    ‖conjExp a V‖ ≤ ‖V‖ * Real.exp (2 * ‖a‖) := by
  have h2 := norm_exp_le h1 (-a)
  rw [norm_neg] at h2
  calc ‖conjExp a V‖ ≤ ‖NormedSpace.exp (-a)‖ * ‖V‖ * ‖NormedSpace.exp a‖ := norm_mul₃_le
    _ ≤ Real.exp ‖a‖ * ‖V‖ * Real.exp ‖a‖ := by
        gcongr
        exact norm_exp_le h1 a
    _ = ‖V‖ * Real.exp (2 * ‖a‖) := by rw [two_mul, Real.exp_add]; ring

/-- An element that commutes with `V` and with `a` drops out of the conjugation. -/
theorem conjExp_add_of_commute {a b V : A} (hab : Commute a b) (hbV : Commute b V) :
    conjExp (a + b) V = conjExp a V := by
  have h : Commute (NormedSpace.exp b) V := hbV.exp_left
  rw [conjExp, conjExp, neg_add, exp_add_of_commute hab.neg_left.neg_right, add_comm a b,
    exp_add_of_commute hab.symm]
  calc _ = NormedSpace.exp (-a) * (NormedSpace.exp (-b) * (V * NormedSpace.exp b)) *
        NormedSpace.exp a := by simp only [mul_assoc]
    _ = _ := by rw [← h.eq, ← mul_assoc (NormedSpace.exp (-b)), exp_neg_mul_exp, one_mul]

/-- **The change of a conjugation**: for commuting `a`, `b`, the elements `e^{-(a+b)} V e^{a+b}`
and `e^{-b} V e^b` differ by at most `2 ‖a‖ ‖V‖ e^{2(‖a‖+‖b‖)}`. -/
theorem norm_conj_exp_sub_le (h1 : ‖(1 : A)‖ ≤ 1) {a b : A} (hab : Commute a b) (V : A) :
    ‖conjExp (a + b) V - conjExp b V‖ ≤ 2 * ‖a‖ * ‖V‖ * Real.exp (2 * (‖a‖ + ‖b‖)) := by
  have key : conjExp (a + b) V - conjExp b V =
      (NormedSpace.exp (-a) - 1) * NormedSpace.exp (-b) * V *
        (NormedSpace.exp a * NormedSpace.exp b) +
      NormedSpace.exp (-b) * V * ((NormedSpace.exp a - 1) * NormedSpace.exp b) := by
    rw [conjExp, conjExp, neg_add, exp_add_of_commute hab.neg_left.neg_right,
      exp_add_of_commute hab]
    noncomm_ring
  have ha := norm_exp_le h1 a
  have hb := norm_exp_le h1 b
  have hb' := norm_exp_le h1 (-b)
  have ha1 := norm_exp_sub_one_le a
  have ha1' := norm_exp_sub_one_le (-a)
  rw [norm_neg] at hb' ha1'
  rw [key]
  have e1 : 1 ≤ Real.exp ‖a‖ := Real.one_le_exp (norm_nonneg a)
  calc _ ≤ ‖NormedSpace.exp (-a) - 1‖ * ‖NormedSpace.exp (-b)‖ * ‖V‖ *
          (‖NormedSpace.exp a‖ * ‖NormedSpace.exp b‖) +
        ‖NormedSpace.exp (-b)‖ * ‖V‖ * (‖NormedSpace.exp a - 1‖ * ‖NormedSpace.exp b‖) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (norm_mul_le _ _).trans ?_
          gcongr
          · exact norm_mul₃_le
          · exact norm_mul_le _ _
        · refine (norm_mul_le _ _).trans ?_
          gcongr
          · exact norm_mul_le _ _
          · exact norm_mul_le _ _
    _ ≤ (‖a‖ * Real.exp ‖a‖) * Real.exp ‖b‖ * ‖V‖ * (Real.exp ‖a‖ * Real.exp ‖b‖) +
        Real.exp ‖b‖ * ‖V‖ * ((‖a‖ * Real.exp ‖a‖) * Real.exp ‖b‖) := by gcongr
    _ ≤ (‖a‖ * Real.exp ‖a‖) * Real.exp ‖b‖ * ‖V‖ * (Real.exp ‖a‖ * Real.exp ‖b‖) +
        Real.exp ‖b‖ * ‖V‖ * ((‖a‖ * Real.exp ‖a‖) * Real.exp ‖b‖) * Real.exp ‖a‖ := by
        exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) e1)
    _ = _ := by
        rw [show 2 * (‖a‖ + ‖b‖) = ‖a‖ + ‖a‖ + (‖b‖ + ‖b‖) by ring, Real.exp_add, Real.exp_add,
          Real.exp_add]
        ring

/-- **Conjugation of a derivation**: if `D a = a D + a'` with `a'` commuting with `a`, then
`e^{-a} D e^a = D + a'`. -/
theorem conjExp_of_mul_eq {D a a' : A} (h : D * a = a * D + a') (h' : Commute a' a) :
    conjExp a D = D + a' := by
  have hpow : ∀ n : ℕ, D * a ^ (n + 1) - a ^ (n + 1) * D = ((n + 1 : ℕ) : ℂ) • (a ^ n * a') := by
    intro n
    induction n with
    | zero => simp [h]
    | succ n ih =>
      have e1 : D * a ^ (n + 1) = a ^ (n + 1) * D + ((n + 1 : ℕ) : ℂ) • (a ^ n * a') :=
        sub_eq_iff_eq_add'.mp ih
      have e2 : a ^ n * a' * a = a ^ (n + 1) * a' := by
        rw [mul_assoc, h'.eq, ← mul_assoc, ← pow_succ]
      rw [pow_succ a (n + 1), ← mul_assoc, e1, add_mul, mul_assoc (a ^ (n + 1)) D a, h, mul_add,
        smul_mul_assoc, e2, ← mul_assoc]
      push_cast
      module
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a
  have h1 := (hasSum_nat_add_iff' 1).2 ((hsum.mul_left D).sub (hsum.mul_right D))
  have h2 := hsum.mul_right a'
  have h3 : D * NormedSpace.exp a - NormedSpace.exp a * D = NormedSpace.exp a * a' := by
    refine HasSum.unique (f := fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • a ^ n) * a') ?_ h2
    convert h1 using 1
    · funext n
      rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← smul_sub, hpow, smul_smul,
        Nat.factorial_succ]
      congr 1
      have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
      push_cast
      field_simp
    · simp
  rw [conjExp, mul_assoc, sub_eq_iff_eq_add'.mp h3, ← mul_add, ← mul_assoc, exp_neg_mul_exp,
    one_mul]

/-- If `B a = 0` then `B e^a = B`. -/
theorem mul_exp_of_mul_eq_zero {B a : A} (h : B * a = 0) : B * NormedSpace.exp a = B := by
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).mul_left B
  refine h1.unique ?_
  convert hasSum_single (f := fun n : ℕ ↦ B * ((n.factorial : ℂ)⁻¹ • a ^ n)) 0 fun n hn ↦ ?_
    using 1
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [mul_smul_comm, pow_succ', ← mul_assoc, h, zero_mul, smul_zero]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem commute_conjExp {a V B : A} (ha : Commute a B) (hV : Commute V B) :
    Commute (conjExp a V) B :=
  ((ha.neg_left.exp_left).mul_left hV).mul_left ha.exp_left

theorem continuous_conjExp (V : A) : Continuous fun a ↦ conjExp a V := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have h : Continuous (NormedSpace.exp : A → A) := NormedSpace.exp_continuous
  exact ((h.comp continuous_neg).mul continuous_const).mul h

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem conjExp_add (a V W : A) : conjExp a (V + W) = conjExp a V + conjExp a W := by
  simp only [conjExp, mul_add, add_mul]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem conjExp_sum {ι : Type*} (a : A) (s : Finset ι) (V : ι → A) :
    conjExp a (∑ i ∈ s, V i) = ∑ i ∈ s, conjExp a (V i) := by
  simp only [conjExp, Finset.mul_sum, Finset.sum_mul]

end Exp

/-! ### Functions on a finite set -/

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The functions on a finite set `Ω` with the norm `‖f‖ = Σ_x |f x|`. -/
abbrev L1 (Ω : Type*) := PiLp 1 fun _ : Ω ↦ ℂ

-- The norm of the statement needs the finite type, although it enters through proofs only.
set_option linter.unusedFintypeInType false in
omit [DecidableEq Ω] in
instance : CompleteSpace (L1 Ω →L[ℂ] L1 Ω) :=
  ContinuousLinearMap.instCompleteSpace

omit [DecidableEq Ω] in
theorem norm_one_le : ‖(1 : L1 Ω →L[ℂ] L1 Ω)‖ ≤ 1 :=
  ContinuousLinearMap.norm_id_le

/-- The basis function `|x⟩`. -/
def ket (x : Ω) : L1 Ω :=
  PiLp.single 1 x 1

omit [Fintype Ω] in
theorem ket_apply (x y : Ω) : ket x y = if y = x then 1 else 0 :=
  PiLp.single_apply 1 ℂ x 1 y

theorem norm_ket (x : Ω) : ‖ket x‖ = 1 := by
  simp [PiLp.norm_eq_of_L1, ket_apply, apply_ite]

omit [Fintype Ω] in
theorem ket_ne_zero (x : Ω) : ket x ≠ 0 := fun h ↦ by
  simpa [ket_apply] using congrArg (fun f : L1 Ω ↦ f x) h

/-- The operator sending `|x⟩` to `c x`. -/
def ofColumns (c : Ω → L1 Ω) : L1 Ω →L[ℂ] L1 Ω :=
  ∑ x, (PiLp.proj 1 (fun _ : Ω ↦ ℂ) x).smulRight (c x)

omit [DecidableEq Ω] in
theorem ofColumns_apply (c : Ω → L1 Ω) (f : L1 Ω) : ofColumns c f = ∑ x, f x • c x := by
  simp [ofColumns]

@[simp]
theorem ofColumns_ket (c : Ω → L1 Ω) (x : Ω) : ofColumns c (ket x) = c x := by
  simp [ofColumns_apply, ket_apply, ite_smul]

theorem sum_smul_ket (f : L1 Ω) : ∑ x, f x • ket x = f := by
  ext y
  simp [ket_apply]

theorem apply_eq_sum (A : L1 Ω →L[ℂ] L1 Ω) (f : L1 Ω) : A f = ∑ x, f x • A (ket x) := by
  conv_lhs => rw [← sum_smul_ket f]
  simp only [map_sum, map_smul]

omit [Fintype Ω] in
/-- Operators agreeing on the basis functions are equal. -/
theorem ext_ket [Finite Ω] {A B : L1 Ω →L[ℂ] L1 Ω} (h : ∀ x, A (ket x) = B (ket x)) :
    A = B := by
  have := Fintype.ofFinite Ω
  ext1 f
  rw [apply_eq_sum, apply_eq_sum B]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [h]

/-- **The norm of an operator is bounded by the norms of its columns.** -/
theorem norm_le_of_ket {A : L1 Ω →L[ℂ] L1 Ω} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖A (ket x)‖ ≤ C) :
    ‖A‖ ≤ C := by
  refine A.opNorm_le_bound hC fun f ↦ ?_
  rw [apply_eq_sum, PiLp.norm_eq_of_L1 f, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun x _ ↦ ?_
  rw [norm_smul, mul_comm C]
  gcongr
  exact h x

theorem norm_apply_ket_le (A : L1 Ω →L[ℂ] L1 Ω) (x : Ω) : ‖A (ket x)‖ ≤ ‖A‖ := by
  simpa [norm_ket] using A.le_opNorm (ket x)

/-- The operator of multiplication by a function. -/
def diag (w : Ω → ℂ) : L1 Ω →L[ℂ] L1 Ω :=
  ofColumns fun x ↦ w x • ket x

@[simp]
theorem diag_ket (w : Ω → ℂ) (x : Ω) : diag w (ket x) = w x • ket x :=
  ofColumns_ket _ x

@[simp]
theorem diag_apply (w : Ω → ℂ) (f : L1 Ω) (x : Ω) : diag w f x = w x * f x := by
  simp [diag, ofColumns_apply, ket_apply, mul_comm]

/-- The operator of a matrix. -/
def ofMatrix (A : Matrix Ω Ω ℂ) : L1 Ω →L[ℂ] L1 Ω :=
  ofColumns fun y ↦ WithLp.toLp 1 fun x ↦ A x y

@[simp]
theorem ofMatrix_ket_apply (A : Matrix Ω Ω ℂ) (x y : Ω) : ofMatrix A (ket y) x = A x y := by
  rw [ofMatrix, ofColumns_ket]

omit [DecidableEq Ω] in
/-- The operator of a matrix is its action on column vectors. -/
theorem ofMatrix_apply (A : Matrix Ω Ω ℂ) (f : L1 Ω) (x : Ω) :
    ofMatrix A f x = A.mulVec (WithLp.ofLp f) x := by
  simp [ofMatrix, ofColumns_apply, Matrix.mulVec, dotProduct, mul_comm]

omit [DecidableEq Ω] in
theorem ofMatrix_add (A B : Matrix Ω Ω ℂ) : ofMatrix (A + B) = ofMatrix A + ofMatrix B := by
  classical
  exact ext_ket fun y ↦ by ext x; simp

omit [DecidableEq Ω] in
theorem ofMatrix_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix Ω Ω ℂ) :
    ofMatrix (∑ i ∈ s, A i) = ∑ i ∈ s, ofMatrix (A i) := by
  classical
  exact ext_ket fun y ↦ by ext x; simp [Matrix.sum_apply]

theorem ofMatrix_diagonal (w : Ω → ℂ) : ofMatrix (Matrix.diagonal w) = diag w :=
  ext_ket fun y ↦ by
    ext x
    by_cases h : x = y
    · simp [h, ket_apply]
    · simp [h, ket_apply]

omit [DecidableEq Ω] in
/-- The norm of the operator of a matrix is at most its largest column sum. -/
theorem norm_ofMatrix_le {A : Matrix Ω Ω ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ y, ∑ x, ‖A x y‖ ≤ C) :
    ‖ofMatrix A‖ ≤ C := by
  classical
  exact norm_le_of_ket hC fun y ↦ by simpa [PiLp.norm_eq_of_L1] using h y

end ProductVacuum

end LGT

end
