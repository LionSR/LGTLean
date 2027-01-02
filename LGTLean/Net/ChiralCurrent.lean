/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SU2Current
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Copies of `su(2)` from a grading and an odd matrix

Let `P` and `h` be complex square matrices with `P² = 1` and `P h = -h P`, and let `h²` be
annihilated by `∏_j (X - lam_j²)` with `lam : ι → ℝ` injective and positive
(`ManyBody.ChiralCurrent.Data P h lam`). Let `e_j` be the Lagrange interpolation polynomial of the
node `lam_j²` at the matrix `h²` (`ManyBody.ChiralCurrent.proj`). The `e_j` are orthogonal
idempotents with the sum `1` that commute with `P` and `h`, and `h² e_j = lam_j² e_j`. The products

`u_{ab} = (1 ± P)/2 · (h / lam_j or 1) · e_j` (`ManyBody.ChiralCurrent.unit`)

are `2 × 2` matrix units for every `j`. They define a homomorphism of real Lie algebras from
`∏_j su(2)` to the matrices, whose image contains `i P` and `i h`. They are the images of
`(i σ_z)_j` and `(lam_j i σ_x)_j`, which by `ManyBody.su2.lieSpan_eq_top` generate the product of
the copies.

For the hopping matrix `h` of a bipartite lattice and the staggering sign `P`, this is the
one-particle form of the hopping and mass terms.

## Main results

* `ManyBody.ChiralCurrent.Data.unit_mul_unit`: the relations of the matrix units.
* `ManyBody.ChiralCurrent.Data.lieHom`: the homomorphism.
* `ManyBody.ChiralCurrent.Data.lieHom_grading`, `ManyBody.ChiralCurrent.Data.lieHom_odd`: the
  preimages of `i P` and `i h`.
* `ManyBody.ChiralCurrent.Data.eq_zero_of_half_mul_lieHom`: a criterion for an element to be
  diagonal in every copy.
-/

open Matrix Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace ManyBody.ChiralCurrent

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-! ### The projections -/

/-- The matrix `e_j`: the Lagrange interpolation polynomial that is `1` at `lam_j²` and `0` at the
other `lam_i²`, evaluated at `h²`. -/
def proj (h : Matrix n n ℂ) (lam : ι → ℝ) (j : ι) : Matrix n n ℂ :=
  aeval (h * h) (Lagrange.basis Finset.univ (fun i ↦ ((lam i ^ 2 : ℝ) : ℂ)) j)

/-- The hypotheses on the grading `P`, the odd matrix `h` and the numbers `lam`. -/
structure Data (P h : Matrix n n ℂ) (lam : ι → ℝ) : Prop where
  /-- `P` is an involution. -/
  mul_self : P * P = 1
  /-- `h` is odd: it anticommutes with `P`. -/
  anticomm : P * h = -(h * P)
  /-- The numbers `lam_j` are different. -/
  injective : Function.Injective lam
  /-- The numbers `lam_j` are positive. -/
  pos : ∀ j, 0 < lam j
  /-- `∏_j (h² - lam_j²) = 0`. -/
  annihilate : aeval (h * h) (∏ j, (X - C ((lam j ^ 2 : ℝ) : ℂ))) = 0

variable {P h : Matrix n n ℂ} {lam : ι → ℝ}

theorem commute_proj_right (j : ι) : Commute h (proj h lam j) := by
  have h1 : Commute h (h * h) := (Commute.refl h).mul_right (Commute.refl h)
  rw [proj, aeval_eq_sum_range]
  exact Commute.sum_right _ _ _ fun i _ ↦ (h1.pow_right i).smul_right _

namespace Data

variable (D : Data P h lam)

include D

theorem commute_proj_left (j : ι) : Commute P (proj h lam j) := by
  have h1 : Commute P (h * h) := by
    rw [Commute, SemiconjBy, ← mul_assoc, D.anticomm, neg_mul, mul_assoc, D.anticomm, mul_neg,
      neg_neg, mul_assoc]
  rw [proj, aeval_eq_sum_range]
  exact Commute.sum_right _ _ _ fun i _ ↦ (h1.pow_right i).smul_right _

omit [DecidableEq ι] in
theorem nodes_injective : Function.Injective fun i ↦ ((lam i ^ 2 : ℝ) : ℂ) := fun i j hij ↦
  D.injective ((pow_left_inj₀ (D.pos i).le (D.pos j).le two_ne_zero).1
    (Complex.ofReal_injective hij))

omit [DecidableEq ι] in
/-- A polynomial that vanishes at all the nodes vanishes at `h²`. -/
theorem aeval_eq_zero {p : ℂ[X]} (hp : ∀ j, p.eval ((lam j ^ 2 : ℝ) : ℂ) = 0) :
    aeval (h * h) p = 0 := by
  have hdvd : (∏ j, (X - C ((lam j ^ 2 : ℝ) : ℂ))) ∣ p :=
    Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦
      pairwise_coprime_X_sub_C D.nodes_injective hij) fun j _ ↦ dvd_iff_isRoot.2 (hp j)
  obtain ⟨q, rfl⟩ := hdvd
  rw [map_mul, D.annihilate, zero_mul]

omit [DecidableEq ι] in
/-- Two polynomials that agree at all `lam_j²` have the same value at `h²`. -/
theorem aeval_eq {p q : ℂ[X]}
    (hp : ∀ j, p.eval ((lam j ^ 2 : ℝ) : ℂ) = q.eval ((lam j ^ 2 : ℝ) : ℂ)) :
    aeval (h * h) p = aeval (h * h) q := by
  rw [← sub_eq_zero, ← map_sub]
  exact D.aeval_eq_zero fun j ↦ by rw [eval_sub, hp j, sub_self]

theorem eval_basis (i j : ι) :
    (Lagrange.basis Finset.univ (fun i ↦ ((lam i ^ 2 : ℝ) : ℂ)) i).eval ((lam j ^ 2 : ℝ) : ℂ) =
      if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij
    exact Lagrange.eval_basis_self (v := fun i ↦ ((lam i ^ 2 : ℝ) : ℂ))
      D.nodes_injective.injOn (Finset.mem_univ i)
  · exact Lagrange.eval_basis_of_ne (v := fun i ↦ ((lam i ^ 2 : ℝ) : ℂ)) hij (Finset.mem_univ j)

/-- The `e_j` are idempotents, and `e_i e_j = 0` for `i ≠ j`. -/
theorem proj_mul_proj (i j : ι) :
    proj h lam i * proj h lam j = if i = j then proj h lam i else 0 := by
  rw [proj, proj, ← map_mul]
  split_ifs with hij
  · subst hij
    refine D.aeval_eq fun k ↦ ?_
    rw [eval_mul, D.eval_basis]
    split_ifs <;> simp
  · refine D.aeval_eq_zero fun k ↦ ?_
    rw [eval_mul, D.eval_basis, D.eval_basis]
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) hij
    all_goals simp

/-- The `e_j` add up to one. -/
theorem sum_proj : ∑ j, proj h lam j = 1 := by
  simp only [proj]
  rw [← map_sum, ← map_one (aeval (R := ℂ) (h * h))]
  refine D.aeval_eq fun k ↦ ?_
  rw [eval_finsetSum, eval_one]
  simp only [D.eval_basis, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `h² e_j = lam_j² e_j`. -/
theorem mul_proj (j : ι) : h * h * proj h lam j = ((lam j ^ 2 : ℝ) : ℂ) • proj h lam j := by
  have h1 : h * h * proj h lam j =
      aeval (h * h) (X * Lagrange.basis Finset.univ (fun i ↦ ((lam i ^ 2 : ℝ) : ℂ)) j) := by
    rw [map_mul, aeval_X, proj]
  rw [h1, proj, ← map_smul]
  refine D.aeval_eq fun k ↦ ?_
  rw [eval_mul, eval_X, eval_smul, D.eval_basis, smul_eq_mul]
  split_ifs with hjk
  · rw [hjk]
  · simp

end Data

/-! ### The matrix units -/

/-- The idempotents `(1 + P)/2`, for `a = 0`, and `(1 - P)/2`, for `a = 1`. -/
def half (P : Matrix n n ℂ) (a : Fin 2) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (1 + (if a = 0 then 1 else -1 : ℂ) • P)

/-- The matrix units `u_{ab}` of the copy `j`: `(1 ± P)/2 · e_j` on the diagonal and
`(1 ± P)/2 · h / lam_j · e_j` off it. -/
def unit (P h : Matrix n n ℂ) (lam : ι → ℝ) (j : ι) (a b : Fin 2) : Matrix n n ℂ :=
  half P a * (if a = b then 1 else ((lam j : ℂ)⁻¹ • h)) * proj h lam j

namespace Data

variable (D : Data P h lam)

include D

omit [DecidableEq ι] in
theorem half_mul_half (a b : Fin 2) : half P a * half P b = if a = b then half P a else 0 := by
  have h1 := D.mul_self
  fin_cases a <;> fin_cases b <;>
    simp [half, mul_add, add_mul, h1] <;> module

omit [DecidableEq ι] in
theorem half_mul (a : Fin 2) : half P a * h = h * half P (1 - a) := by
  have h1 := D.anticomm
  fin_cases a <;> simp [half, mul_add, add_mul, h1]

theorem commute_half_proj (a : Fin 2) (j : ι) : Commute (half P a) (proj h lam j) :=
  ((Commute.one_left _).add_left ((D.commute_proj_left j).smul_left _)).smul_left _

/-- The products of the matrix units: `u_{ab}` of the copy `i` times `u_{cd}` of the copy `j` is
`u_{ad}` if `i = j` and `b = c`, and zero otherwise. -/
theorem unit_mul_unit (i j : ι) (a b c d : Fin 2) :
    unit P h lam i a b * unit P h lam j c d =
      if i = j ∧ b = c then unit P h lam i a d else 0 := by
  -- move the projections to the right
  have hc : ∀ x y : Fin 2, Commute (proj h lam i)
      (half P x * (if x = y then 1 else ((lam j : ℂ)⁻¹ • h))) := fun x y ↦ by
    refine (D.commute_half_proj x i).symm.mul_right ?_
    split_ifs
    · exact Commute.one_right _
    · exact (commute_proj_right i).symm.smul_right _
  have h0 : unit P h lam i a b * unit P h lam j c d =
      half P a * (if a = b then 1 else ((lam i : ℂ)⁻¹ • h)) *
        (half P c * (if c = d then 1 else ((lam j : ℂ)⁻¹ • h))) *
        (proj h lam i * proj h lam j) := by
    rw [unit, unit, ← mul_assoc, mul_assoc (half P a * _), (hc c d).eq]
    simp only [mul_assoc]
  rw [h0, D.proj_mul_proj]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, true_and]
    have hs : ((lam i : ℂ)⁻¹ • h) * ((lam i : ℂ)⁻¹ • h) * proj h lam i = proj h lam i := by
      rw [smul_mul_smul_comm, smul_mul_assoc, D.mul_proj, smul_smul]
      have h2 : (lam i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (D.pos i).ne'
      have h3 : (lam i : ℂ)⁻¹ * (lam i : ℂ)⁻¹ * ((lam i ^ 2 : ℝ) : ℂ) = 1 := by
        push_cast
        field_simp
      rw [h3, one_smul]
    have hh : ∀ x : Fin 2, ((lam i : ℂ)⁻¹ • h) * half P x =
        half P (1 - x) * ((lam i : ℂ)⁻¹ • h) := fun x ↦ by
      rw [mul_smul_comm, D.half_mul, smul_mul_assoc, sub_sub_cancel]
    set g := (lam i : ℂ)⁻¹ • h
    set e := proj h lam i
    -- the middle factor
    have hm : (if a = b then (1 : Matrix n n ℂ) else g) * half P c =
        half P (if a = b then c else 1 - c) * (if a = b then 1 else g) := by
      split_ifs
      · rw [one_mul, mul_one]
      · exact hh c
    have h4 : half P a * (if a = b then 1 else g) * (half P c * (if c = d then 1 else g)) * e =
        (half P a * half P (if a = b then c else 1 - c)) *
          ((if a = b then 1 else g) * (if c = d then 1 else g) * e) := by
      calc _ = half P a * ((if a = b then 1 else g) * half P c) * (if c = d then 1 else g) * e := by
            simp only [mul_assoc]
        _ = _ := by rw [hm]; simp only [mul_assoc]
    rw [h4, D.half_mul_half, unit]
    change _ = if b = c then half P a * (if a = d then 1 else g) * e else 0
    rw [mul_assoc] at hs
    clear_value g e
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [mul_assoc, hs]
  · simp [hij]

end Data

/-! ### The homomorphism -/

/-- The linear map `x ↦ ∑_j ∑_{a,b} (x_j)_{ab} u_{ab}^{(j)}` from families of `2 × 2` matrices. -/
def ofUnits (P h : Matrix n n ℂ) (lam : ι → ℝ) (x : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix n n ℂ :=
  ∑ j, ∑ a, ∑ b, x j a b • unit P h lam j a b

/-- The map `ofUnits` is multiplicative. -/
theorem Data.ofUnits_mul (D : Data P h lam) (x y : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    ofUnits P h lam x * ofUnits P h lam y = ofUnits P h lam fun j ↦ x j * y j := by
  simp only [ofUnits, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, D.unit_mul_unit,
    Matrix.mul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ite_and, smul_ite, smul_zero, Fin.sum_univ_two, Finset.sum_add_distrib, ite_true]
  simp
  abel

/-- **The homomorphism of real Lie algebras** from `∏_j su(2)` to the matrices that is given by the
matrix units. -/
def Data.lieHom (D : Data P h lam) : (ι → su2) →ₗ⁅ℝ⁆ Matrix n n ℂ where
  toFun x := ofUnits P h lam fun j ↦ (x j : Matrix (Fin 2) (Fin 2) ℂ)
  map_add' x y := by
    simp [ofUnits, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp [ofUnits, Finset.smul_sum, mul_smul]
  map_lie' {x y} := by
    rw [Ring.lie_def, D.ofUnits_mul, D.ofUnits_mul]
    simp only [ofUnits, ← Finset.sum_sub_distrib, ← sub_smul]
    rfl

/-- The image of the element with the coordinates `a_j, b_j, c_j` is
`∑_j (i a_j P + i b_j lam_j⁻¹ h + c_j lam_j⁻¹ P h) e_j`. -/
theorem Data.lieHom_ofFun (D : Data P h lam) (a b c : ι → ℝ) :
    D.lieHom (su2.ofFun a b c) = ∑ j, ((Complex.I * a j) • (P * proj h lam j) +
      (Complex.I * b j * (lam j : ℂ)⁻¹) • (h * proj h lam j) +
      (c j * (lam j : ℂ)⁻¹) • (P * h * proj h lam j)) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have e1 : (⟨0, a j⟩ : ℂ) = Complex.I * a j := by apply Complex.ext <;> simp
  have e2 : (⟨0, -a j⟩ : ℂ) = -(Complex.I * a j) := by apply Complex.ext <;> simp
  have e3 : (⟨c j, b j⟩ : ℂ) = c j + Complex.I * b j := by apply Complex.ext <;> simp
  have e4 : (⟨-c j, b j⟩ : ℂ) = -c j + Complex.I * b j := by apply Complex.ext <;> simp
  simp only [su2.ofFun, su2.ofCoord, su2.coordMatrix, Fin.sum_univ_two, e1, e2, e3, e4, unit, half]
  simp [add_mul]
  module

/-- The element with the coordinates `a = 1`, `b = c = 0` in every copy is mapped to `i P`. -/
theorem Data.lieHom_grading (D : Data P h lam) :
    D.lieHom (su2.ofFun 1 0 0) = Complex.I • P := by
  rw [D.lieHom_ofFun]
  simp only [Pi.one_apply, Pi.zero_apply, Complex.ofReal_one, Complex.ofReal_zero, mul_one,
    mul_zero, zero_mul, zero_smul, add_zero]
  rw [← Finset.smul_sum, ← Finset.mul_sum, D.sum_proj, mul_one]

/-- The element with the coordinates `b = lam`, `a = c = 0` is mapped to `i h`. -/
theorem Data.lieHom_odd (D : Data P h lam) :
    D.lieHom (su2.ofFun 0 lam 0) = Complex.I • h := by
  rw [D.lieHom_ofFun]
  have h1 : ∀ j, Complex.I * (lam j : ℂ) * (lam j : ℂ)⁻¹ = Complex.I := fun j ↦ by
    rw [mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (D.pos j).ne'), mul_one]
  simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul, zero_smul, add_zero,
    zero_add, h1]
  rw [← Finset.smul_sum, ← Finset.mul_sum, D.sum_proj, mul_one]

/-- Assume that no `e_j (1 - P)/2` vanishes. If the image `A` of the element with the coordinates
`a, b, c` satisfies `(1 + P)/2 · A · (1 - P)/2 = 0`, then `b = c = 0`, so that the element is a
multiple of `σ_z` in every copy. -/
theorem Data.eq_zero_of_half_mul_lieHom (D : Data P h lam)
    (hne : ∀ j, proj h lam j * half P 1 ≠ 0) {a b c : ι → ℝ}
    (hx : half P 0 * D.lieHom (su2.ofFun a b c) * half P 1 = 0) : b = 0 ∧ c = 0 := by
  have key : ∀ j, (Complex.I * b j + c j) = 0 := by
    intro j
    by_contra hj
    refine hne j ?_
    have hP1 : P * half P 1 = -half P 1 := by
      simp [half, mul_add, D.mul_self]
    have hP0 : half P 0 * P = half P 0 := by
      simp [half, add_mul, D.mul_self, add_comm]
    have h01 : half P 0 * half P 1 = 0 := by simp [D.half_mul_half]
    have hh : half P 0 * h = h * half P 1 := by simpa using D.half_mul 0
    have h11 : half P 1 * half P 1 = half P 1 := by simp [D.half_mul_half]
    -- the surviving terms
    have h1 : half P 0 * D.lieHom (su2.ofFun a b c) * half P 1 =
        ∑ i, ((Complex.I * b i + c i) * (lam i : ℂ)⁻¹) • (h * (proj h lam i * half P 1)) := by
      rw [D.lieHom_ofFun, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have t1 : half P 0 * (P * proj h lam i) * half P 1 = 0 := by
        rw [← mul_assoc, hP0, mul_assoc, ← (D.commute_half_proj 1 i).eq, ← mul_assoc, h01, zero_mul]
      have t2 : half P 0 * (h * proj h lam i) * half P 1 = h * (proj h lam i * half P 1) := by
        rw [← mul_assoc, hh, mul_assoc, mul_assoc, ← (D.commute_half_proj 1 i).eq,
          ← mul_assoc (half P 1), h11]
      have t3 : half P 0 * (P * h * proj h lam i) * half P 1 = h * (proj h lam i * half P 1) := by
        rw [← t2, ← mul_assoc, ← mul_assoc, hP0, mul_assoc (half P 0)]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, t1, t2, t3, smul_zero, zero_add]
      rw [← add_smul, ← add_mul]
    rw [h1] at hx
    have h2 := congrArg (h * proj h lam j * ·) hx
    simp only [Finset.mul_sum, mul_smul_comm, mul_zero] at h2
    have h3 : ∀ i, h * proj h lam j * (h * (proj h lam i * half P 1)) =
        if i = j then ((lam j ^ 2 : ℝ) : ℂ) • (proj h lam j * half P 1) else 0 := fun i ↦ by
      have : h * proj h lam j * (h * (proj h lam i * half P 1)) =
          h * h * (proj h lam j * proj h lam i) * half P 1 := by
        rw [mul_assoc h, ← mul_assoc (proj h lam j), ← (commute_proj_right j).eq]
        simp only [mul_assoc]
      rw [this, D.proj_mul_proj]
      split_ifs with h4 h5 h5
      · rw [D.mul_proj, smul_mul_assoc]
      · exact absurd h4.symm h5
      · exact absurd h5.symm h4
      · simp
    simp only [h3, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      smul_smul] at h2
    have hl : (lam j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (D.pos j).ne'
    refine (smul_eq_zero.1 h2).resolve_left ?_
    push_cast
    exact mul_ne_zero (mul_ne_zero hj (inv_ne_zero hl)) (pow_ne_zero 2 hl)
  constructor <;> funext j
  · simpa using congrArg Complex.im (key j)
  · simpa using congrArg Complex.re (key j)

end ManyBody.ChiralCurrent
