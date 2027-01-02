/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Exponential.ProductFormula
import Mathlib.Analysis.Analytic.Order

/-!
# Product formulas with arbitrary coefficients

In a complete normed real algebra `𝔸`, a product formula for the elements `A k`, `k : κ`, is a
finite ordered product `𝒮(t) = ∏_j e^{t a_j A_{k_j}}` with real coefficients `a_j`. It is given by
the list `l : List (ℝ × κ)` of the pairs `(a_j, k_j)`, the head of the list applied first (it is
the rightmost factor, as in the source and in `ProductFormula.step`). The formula of the source,
`∏_{υ=1}^{Υ} ∏_{γ=1}^{Γ} e^{t a_{(υ,γ)} H_{π_υ(γ)}}` (`eq:pf`), is the list
`ProductFormula.stages a π`; neither the shape in stages nor the permutations are needed for any
of the statements, and every list of pairs is allowed.

The Lie formula `𝒮₁`, the symmetric formula `𝒮₂` and the Suzuki formulas `𝒮_{2k}` are the lists
`lieList`, `strangList` and `suzukiList`.

These statements mention no gauge theory and belong in QICLean, next to
`QICLean/Analysis/Exponential/ProductFormula.lean`; they move there with `LGTLean.Net.Trotter`.

Source: Childs, Su, Tran, Wiebe and Zhu, "A Theory of Trotter Error", arXiv:1912.08854,
`prelim.tex`, lines 126–151.

## Main definitions

* `ProductFormula.expProd r t` — `∏_{X ∈ r} e^{tX}` for a list `r` of elements of the algebra.
* `ProductFormula.productFormula A l t` — the product formula of the list `l` of pairs.
* `ProductFormula.stages` — the list of the source's formula with stages.
* `ProductFormula.lieList`, `ProductFormula.strangList`, `ProductFormula.suzukiList` — the
  formulas `𝒮₁`, `𝒮₂`, `𝒮_{2k+2}`.
* `ProductFormula.weight l k` — `∑_{j : k_j = k} |a_j|`.

## Main results

* `ProductFormula.hasDerivAt_expProd`, `ProductFormula.analyticAt_expProd`.
* `ProductFormula.expProd_mul_reverse_neg` — `𝒮(t)` of `l` and `𝒮(-t)` of the reversed list are
  inverse to each other.
* `ProductFormula.weight_suzukiList_le` — `weight` of `𝒮_{2k+2}` is at most `(7/3)^k` when no
  summand is repeated.
-/

open NormedSpace Set

namespace ProductFormula

variable {𝔸 κ : Type*} [NormedRing 𝔸]

/-! ### Products of exponentials along a list -/

section ExpProd

/-- `∏_{X ∈ r} e^{tX}`, the head of the list being the rightmost factor. -/
noncomputable def expProd [NormedAlgebra ℝ 𝔸] (r : List 𝔸) (t : ℝ) : 𝔸 :=
  (r.map fun X ↦ exp (t • X)).reverse.prod

/-- The derivative of `ProductFormula.expProd`. -/
noncomputable def expProdDeriv [NormedAlgebra ℝ 𝔸] : List 𝔸 → ℝ → 𝔸
  | [], _ => 0
  | X :: r, t => (expProdDeriv r t + expProd r t * X) * exp (t • X)

variable [NormedAlgebra ℝ 𝔸]

@[simp] theorem expProd_nil (t : ℝ) : expProd ([] : List 𝔸) t = 1 := rfl

theorem expProd_cons (X : 𝔸) (r : List 𝔸) (t : ℝ) :
    expProd (X :: r) t = expProd r t * exp (t • X) := by
  simp [expProd]

theorem expProd_append (r s : List 𝔸) (t : ℝ) :
    expProd (r ++ s) t = expProd s t * expProd r t := by
  simp [expProd]

theorem expProd_zero (r : List 𝔸) : expProd r 0 = 1 := by
  induction r with
  | nil => rfl
  | cons X r ih => rw [expProd_cons, ih, zero_smul, exp_zero, mul_one]

/-- Scaling the exponents scales the time. -/
theorem expProd_map_smul (c : ℝ) (r : List 𝔸) (t : ℝ) :
    expProd (r.map (c • ·)) t = expProd r (t * c) := by
  simp only [expProd, List.map_map, Function.comp_def, smul_smul]

/-- Reversing the sign of the exponents reverses the time. -/
theorem expProd_map_neg (r : List 𝔸) (t : ℝ) :
    expProd (r.map (-·)) t = expProd r (-t) := by
  simp only [expProd, List.map_map, Function.comp_def, smul_neg, neg_smul]

variable [CompleteSpace 𝔸]

/-- `e^{tX} e^{-tX} = 1`. -/
theorem exp_smul_mul_exp_neg_smul (X : 𝔸) (t : ℝ) : exp (t • X) * exp ((-t) • X) = 1 := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  rw [← exp_add_of_commute (((Commute.refl X).smul_left t).smul_right (-t)), ← add_smul,
    add_neg_cancel, zero_smul, exp_zero]

/-- `e^{-tX} e^{tX} = 1`. -/
theorem exp_neg_smul_mul_exp_smul (X : 𝔸) (t : ℝ) : exp ((-t) • X) * exp (t • X) = 1 := by
  simpa only [neg_neg] using exp_smul_mul_exp_neg_smul X (-t)

/-- `e^X e^{-X} = 1` in a Banach algebra. -/
theorem exp_mul_exp_neg (X : 𝔸) : exp X * exp (-X) = 1 := by
  simpa using exp_smul_mul_exp_neg_smul X 1

/-- `e^{-X} e^X = 1` in a Banach algebra. -/
theorem exp_neg_mul_exp (X : 𝔸) : exp (-X) * exp X = 1 := by
  simpa using exp_neg_smul_mul_exp_smul X 1

/-- The product of the reversed list at `-t` is a right inverse of the product at `t`. -/
theorem expProd_mul_reverse_neg (r : List 𝔸) (t : ℝ) :
    expProd r t * expProd r.reverse (-t) = 1 := by
  induction r with
  | nil => simp
  | cons X r ih =>
    rw [expProd_cons, List.reverse_cons, expProd_append, expProd_cons, expProd_nil, one_mul,
      mul_assoc, ← mul_assoc (exp (t • X)), exp_smul_mul_exp_neg_smul, one_mul, ih]

theorem hasDerivAt_expProd (r : List 𝔸) (t : ℝ) :
    HasDerivAt (expProd r) (expProdDeriv r t) t := by
  induction r with
  | nil => exact hasDerivAt_const t (1 : 𝔸)
  | cons X r ih =>
    have h := ih.mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X t)
    refine (h.congr_of_eventuallyEq (.of_forall fun s ↦ expProd_cons X r s)).congr_deriv ?_
    rw [expProdDeriv, add_mul, mul_assoc]

omit [CompleteSpace 𝔸] in
theorem expProdDeriv_zero (r : List 𝔸) : expProdDeriv r 0 = r.sum := by
  induction r with
  | nil => rfl
  | cons X r ih =>
    rw [expProdDeriv, ih, expProd_zero, zero_smul, exp_zero, one_mul, mul_one, List.sum_cons,
      add_comm]

theorem analyticAt_exp_smul (X : 𝔸) (t : ℝ) : AnalyticAt ℝ (fun t : ℝ ↦ exp (t • X)) t :=
  (exp_analytic (𝕂 := ℝ) (t • X)).comp (f := fun t : ℝ ↦ t • X)
    (analyticAt_id.smul analyticAt_const)

theorem analyticAt_expProd (r : List 𝔸) (t : ℝ) : AnalyticAt ℝ (expProd r) t := by
  induction r with
  | nil => exact analyticAt_const (v := (1 : 𝔸))
  | cons X r ih =>
    exact (ih.mul (analyticAt_exp_smul X t)).congr
      (.of_forall fun s ↦ (expProd_cons X r s).symm)

end ExpProd

/-! ### Product formulas for a family -/

section Formula

/-- The exponents `a_j A_{k_j}` of the product formula of `l`. -/
def exponents [SMul ℝ 𝔸] (A : κ → 𝔸) (l : List (ℝ × κ)) : List 𝔸 :=
  l.map fun x ↦ x.1 • A x.2

variable [NormedAlgebra ℝ 𝔸] (A : κ → 𝔸)

/-- **The product formula** `𝒮(t) = ∏_j e^{t a_j A_{k_j}}` of the list `l` of the pairs
`(a_j, k_j)`, the head of the list being the rightmost factor (arXiv:1912.08854, `eq:pf`). -/
noncomputable def productFormula (l : List (ℝ × κ)) (t : ℝ) : 𝔸 :=
  expProd (exponents A l) t

@[simp] theorem exponents_nil : exponents A ([] : List (ℝ × κ)) = [] := rfl

@[simp] theorem exponents_cons (x : ℝ × κ) (l : List (ℝ × κ)) :
    exponents A (x :: l) = x.1 • A x.2 :: exponents A l := rfl

@[simp] theorem exponents_append (l l' : List (ℝ × κ)) :
    exponents A (l ++ l') = exponents A l ++ exponents A l' := List.map_append

theorem exponents_reverse (l : List (ℝ × κ)) :
    exponents A l.reverse = (exponents A l).reverse := List.map_reverse

/-- The product formula, factor by factor. -/
theorem productFormula_eq_prod (l : List (ℝ × κ)) (t : ℝ) :
    productFormula A l t = (l.map fun x ↦ exp ((t * x.1) • A x.2)).reverse.prod := by
  simp only [productFormula, expProd, exponents, List.map_map, Function.comp_def, smul_smul]

@[simp] theorem productFormula_nil (t : ℝ) : productFormula A [] t = 1 := rfl

theorem productFormula_append (l l' : List (ℝ × κ)) (t : ℝ) :
    productFormula A (l ++ l') t = productFormula A l' t * productFormula A l t := by
  rw [productFormula, exponents_append, expProd_append]
  rfl

/-- Reversing the time is reversing the sign of the summands. -/
theorem productFormula_neg_time (l : List (ℝ × κ)) (t : ℝ) :
    productFormula A l (-t) = productFormula (fun k ↦ -A k) l t := by
  simp only [productFormula_eq_prod, smul_neg, neg_mul, neg_smul]

/-- The list `l` with every coefficient multiplied by `c`. -/
def scale (c : ℝ) (l : List (ℝ × κ)) : List (ℝ × κ) :=
  l.map fun x ↦ (c * x.1, x.2)

theorem exponents_scale (c : ℝ) (l : List (ℝ × κ)) :
    exponents A (scale c l) = (exponents A l).map (c • ·) := by
  simp only [exponents, scale, List.map_map, Function.comp_def, mul_smul]

theorem productFormula_scale (c : ℝ) (l : List (ℝ × κ)) (t : ℝ) :
    productFormula A (scale c l) t = productFormula A l (t * c) := by
  rw [productFormula, exponents_scale, expProd_map_smul, productFormula]

/-- **The formula with stages** of arXiv:1912.08854, `eq:pf`:
`∏_{υ} ∏_{γ} e^{t a_{(υ,γ)} H_{π_υ(γ)}}`. -/
def stages {Υ Γ : ℕ} (a : Fin Υ → Fin Γ → ℝ) (π : Fin Υ → Equiv.Perm (Fin Γ)) :
    List (ℝ × Fin Γ) :=
  (List.ofFn fun υ ↦ List.ofFn fun γ ↦ (a υ γ, π υ γ)).flatten

/-! ### The formulas of Lie, Strang and Suzuki -/

/-- The first-order formula `𝒮₁(t) = ∏_k e^{t A_k}` over the list `order`. -/
def lieList (order : List κ) : List (ℝ × κ) :=
  order.map fun k ↦ (1, k)

/-- The second-order formula `𝒮₂(t) = ∏_k e^{t A_k / 2} ∏_k^{rev} e^{t A_k / 2}`. -/
noncomputable def strangList (order : List κ) : List (ℝ × κ) :=
  (order.map fun k ↦ (1 / 2, k)) ++ (order.map fun k ↦ (1 / 2, k)).reverse

/-- The coefficient `1/(4 - 4^{1/(2k+3)})` that leads from `𝒮_{2k+2}` to `𝒮_{2k+4}`. It is `u_{k+2}`
of arXiv:1912.08854, `prelim.tex`, line 140, where `u_k = 1/(4 - 4^{1/(2k-1)})` leads to
`𝒮_{2k}`. -/
noncomputable def suzukiCoeff (k : ℕ) : ℝ :=
  1 / (4 - (4 : ℝ) ^ (1 / (2 * k + 3 : ℝ)))

/-- **Suzuki's formulas**: `suzukiList order k` is `𝒮_{2k+2}`, with `𝒮₂` the symmetric formula and
`𝒮_{2k+4}(t) = 𝒮_{2k+2}(ut)² 𝒮_{2k+2}((1-4u)t) 𝒮_{2k+2}(ut)²`, `u = suzukiCoeff k`
(arXiv:1912.08854, `prelim.tex`, lines 134–141). -/
noncomputable def suzukiList (order : List κ) : ℕ → List (ℝ × κ)
  | 0 => strangList order
  | k + 1 =>
    scale (suzukiCoeff k) (suzukiList order k) ++ (scale (suzukiCoeff k) (suzukiList order k) ++
      (scale (1 - 4 * suzukiCoeff k) (suzukiList order k) ++
        (scale (suzukiCoeff k) (suzukiList order k) ++
          scale (suzukiCoeff k) (suzukiList order k))))

theorem scale_reverse (c : ℝ) (l : List (ℝ × κ)) : (scale c l).reverse = scale c l.reverse := by
  rw [scale, scale, List.map_reverse]

/-- The symmetric formula is a palindrome. -/
theorem strangList_reverse (order : List κ) :
    (strangList order).reverse = strangList order := by
  simp [strangList]

/-- Suzuki's formulas are palindromes. -/
theorem suzukiList_reverse (order : List κ) (k : ℕ) :
    (suzukiList order k).reverse = suzukiList order k := by
  induction k with
  | zero => exact strangList_reverse order
  | succ k ih => simp only [suzukiList, List.reverse_append, scale_reverse, ih, List.append_assoc]

/-- The recursion of Suzuki's formulas (arXiv:1912.08854, `prelim.tex`, line 137). -/
theorem productFormula_suzukiList_succ (order : List κ) (k : ℕ) (t : ℝ) :
    productFormula A (suzukiList order (k + 1)) t =
      productFormula A (suzukiList order k) (t * suzukiCoeff k) ^ 2 *
        productFormula A (suzukiList order k) (t * (1 - 4 * suzukiCoeff k)) *
          productFormula A (suzukiList order k) (t * suzukiCoeff k) ^ 2 := by
  simp only [suzukiList, productFormula_append, productFormula_scale, pow_two, mul_assoc]

/-- A palindromic formula satisfies `𝒮(t) 𝒮(-t) = 1`. -/
theorem productFormula_mul_neg [CompleteSpace 𝔸] {l : List (ℝ × κ)} (hl : l.reverse = l) (t : ℝ) :
    productFormula A l t * productFormula A l (-t) = 1 := by
  have h := expProd_mul_reverse_neg (exponents A l) t
  rwa [← exponents_reverse, hl] at h

end Formula

/-! ### Comparison with the first- and second-order steps -/

section Compare

variable [NormedAlgebra ℂ 𝔸]

/-- `𝒮₁` is `ProductFormula.step`. -/
theorem productFormula_lieList (A : κ → 𝔸) (order : List κ) (t : ℝ) :
    productFormula A (lieList order) t = step A order t := by
  rw [productFormula_eq_prod, lieList, step, List.map_map]
  simp only [Function.comp_def, mul_one, Complex.coe_smul]

/-- `𝒮₂` is `ProductFormula.symmStep`. -/
theorem productFormula_strangList (A : κ → 𝔸) (order : List κ) (t : ℝ) :
    productFormula A (strangList order) t = symmStep A order t := by
  have h2 : (t : ℂ) / 2 = ((t * (1 / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [productFormula_eq_prod, strangList, symmStep, step, step, h2]
  simp only [List.map_append, List.map_map, List.map_reverse, List.reverse_append,
    List.reverse_reverse, List.prod_append, Function.comp_def, Complex.coe_smul]

end Compare

/-! ### The weight of an index -/

section Weight

variable [DecidableEq κ]

/-- `∑_{j : k_j = k} |a_j|`, the total length of the exponentials of `A k` in the formula. -/
def weight (l : List (ℝ × κ)) (k : κ) : ℝ :=
  (l.map fun x ↦ if x.2 = k then |x.1| else 0).sum

@[simp] theorem weight_nil (k : κ) : weight ([] : List (ℝ × κ)) k = 0 := rfl

theorem weight_cons (x : ℝ × κ) (l : List (ℝ × κ)) (k : κ) :
    weight (x :: l) k = (if x.2 = k then |x.1| else 0) + weight l k := by
  simp [weight]

theorem weight_append (l l' : List (ℝ × κ)) (k : κ) :
    weight (l ++ l') k = weight l k + weight l' k := by
  simp [weight]

theorem weight_nonneg (l : List (ℝ × κ)) (k : κ) : 0 ≤ weight l k := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih => rw [weight_cons]; split_ifs <;> positivity

theorem weight_scale (c : ℝ) (l : List (ℝ × κ)) (k : κ) :
    weight (scale c l) k = |c| * weight l k := by
  induction l with
  | nil => simp [scale]
  | cons x l ih =>
    rw [show scale c (x :: l) = (c * x.1, x.2) :: scale c l from rfl, weight_cons, weight_cons,
      ih, mul_add, mul_ite, mul_zero, abs_mul]

theorem weight_reverse (l : List (ℝ × κ)) (k : κ) : weight l.reverse k = weight l k := by
  rw [weight, List.map_reverse, List.sum_reverse, weight]

theorem weight_map_const (c : ℝ) (order : List κ) (k : κ) :
    weight (order.map fun k ↦ (c, k)) k = order.count k * |c| := by
  induction order with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, weight_cons, ih, List.count_cons]
    by_cases h : a = k <;> simp [h, add_mul, add_comm]

theorem weight_lieList (order : List κ) (k : κ) : weight (lieList order) k = order.count k := by
  rw [lieList, weight_map_const, abs_one, mul_one]

theorem weight_strangList (order : List κ) (k : κ) :
    weight (strangList order) k = order.count k := by
  rw [strangList, weight_append, weight_reverse, weight_map_const, abs_of_pos one_half_pos]
  ring

/-- `1/4 ≤ u ≤ 5/12` for the coefficients of Suzuki's formulas. -/
theorem suzukiCoeff_mem (k : ℕ) : suzukiCoeff k ∈ Icc (1 / 4 : ℝ) (5 / 12) := by
  have h0 : (0 : ℝ) < (4 : ℝ) ^ (1 / (2 * k + 3 : ℝ)) := by positivity
  have h3 : (4 : ℝ) ^ (1 / (2 * k + 3 : ℝ)) ≤ 8 / 5 := by
    have h : (4 : ℝ) ^ ((3 : ℝ)⁻¹) ≤ 8 / 5 := by
      rw [Real.rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num),
        show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans h
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [k.cast_nonneg (α := ℝ)])
  constructor
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · rw [suzukiCoeff, div_le_iff₀ (by linarith)]
    linarith

/-- The total length of the exponentials of one summand in `𝒮_{2k+2}` is at most `(7/3)^k` times
the number of its occurrences in `order`. -/
theorem weight_suzukiList_le (order : List κ) (k : ℕ) (i : κ) :
    weight (suzukiList order k) i ≤ (7 / 3) ^ k * order.count i := by
  induction k with
  | zero => rw [suzukiList, weight_strangList, pow_zero, one_mul]
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := suzukiCoeff_mem k
    have h0 := weight_nonneg (suzukiList order k) i
    simp only [suzukiList, weight_append, weight_scale]
    rw [abs_of_nonneg (by linarith : 0 ≤ suzukiCoeff k),
      abs_of_nonpos (by linarith : 1 - 4 * suzukiCoeff k ≤ 0), pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right h₂ h0]

/-- **The weight of a formula with stages** is at most `Υ max |a|`. -/
theorem weight_stages_le {Υ Γ : ℕ} (a : Fin Υ → Fin Γ → ℝ) (π : Fin Υ → Equiv.Perm (Fin Γ))
    {M : ℝ} (ha : ∀ υ γ, |a υ γ| ≤ M) (γ : Fin Γ) : weight (stages a π) γ ≤ Υ * M := by
  have h1 : ∀ υ, weight (List.ofFn fun γ ↦ (a υ γ, π υ γ)) γ ≤ M := fun υ ↦ by
    rw [weight, List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    rw [Finset.sum_eq_single ((π υ).symm γ) (fun b _ hb ↦ ite_eq_right fun h ↦ hb (by
      rw [← h, Equiv.symm_apply_apply])) (by simp)]
    simpa using ha _ _
  have h2 : ∀ L : List (List (ℝ × Fin Γ)), (∀ l ∈ L, weight l γ ≤ M) →
      weight L.flatten γ ≤ L.length * M := by
    intro L
    induction L with
    | nil => simp
    | cons l L ih =>
      intro h
      rw [List.flatten_cons, weight_append, List.length_cons, Nat.cast_succ, add_mul, one_mul,
        add_comm]
      exact add_le_add (ih fun l' hl' ↦ h l' (List.mem_cons_of_mem _ hl'))
        (h l List.mem_cons_self)
  refine (h2 _ fun l hl ↦ ?_).trans_eq (by rw [List.length_ofFn])
  obtain ⟨υ, rfl⟩ := List.mem_ofFn.mp hl
  exact h1 υ

end Weight

end ProductFormula
