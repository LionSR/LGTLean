/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The Fock space of finitely many bosons as polynomials

The algebraic Fock space of bosons with modes `σ` is the polynomial ring in the variables `σ`:
the creation operator of a mode is multiplication by the variable, the annihilation operator is
the partial derivative, and the monomials are orthogonal with `‖x^α‖² = α!`.

It is the same space as `LGT.Boson.Fock` of `LGTLean/Realization/Boson.lean`, which uses the
orthonormal basis `x^α / √α!`; here the ring structure is needed.

The statements mention no gauge theory; they move to QICLean with its next pin.

## Main definitions

* `MvPolynomial.fockCore` — the inner product, with `⟪x^α, x^β⟫ = α! δ_{αβ}`.
* `MvPolynomial.fockNormedAddCommGroup`, `MvPolynomial.fockInnerProductSpace` — the scoped
  instances of the inner product space.

## Main results

* `MvPolynomial.inner_X_mul_left` — multiplication by a variable is adjoint to the partial
  derivative.
-/

open scoped ComplexConjugate

noncomputable section

namespace MvPolynomial

variable {σ : Type*}

/-- The squared norm `α!` of the monomial `x^α`. -/
def fockWeight (α : σ →₀ ℕ) : ℝ := α.prod fun _ n ↦ (n.factorial : ℝ)

theorem fockWeight_pos (α : σ →₀ ℕ) : 0 < fockWeight α :=
  Finset.prod_pos fun _ _ ↦ by positivity

theorem fockWeight_add_single (α : σ →₀ ℕ) (i : σ) :
    fockWeight (α + Finsupp.single i 1) = (α i + 1) * fockWeight α := by
  classical
  have h : ∀ β : σ →₀ ℕ, (fockWeight β = ((β i).factorial : ℝ) * ∏ j ∈ (α.support ∪ {i}).erase i,
      ((β j).factorial : ℝ)) ∨ ¬ β.support ⊆ α.support ∪ {i} := fun β ↦ by
    by_cases hβ : β.support ⊆ α.support ∪ {i}
    · left
      rw [fockWeight, Finsupp.prod_of_support_subset _ hβ _ (by simp),
        ← Finset.mul_prod_erase _ _ (by simp : i ∈ α.support ∪ {i})]
    · exact Or.inr hβ
  have h1 := (h (α + Finsupp.single i 1)).resolve_right (not_not.mpr
    (Finsupp.support_add.trans (Finset.union_subset_union_right Finsupp.support_single_subset)))
  have h2 := (h α).resolve_right (not_not.mpr Finset.subset_union_left)
  have h3 : ∏ j ∈ (α.support ∪ {i}).erase i, (((α + Finsupp.single i 1 : σ →₀ ℕ) j).factorial : ℝ) =
      ∏ j ∈ (α.support ∪ {i}).erase i, ((α j).factorial : ℝ) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]
  rw [h1, h2, h3, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  push_cast
  ring

/-- The Fock pairing `Σ_α α! conj(p_α) q_α`. -/
def fockPairing (p q : MvPolynomial σ ℂ) : ℂ :=
  ∑ α ∈ p.support, conj (p.coeff α) * (fockWeight α * q.coeff α)

theorem fockPairing_eq {p : MvPolynomial σ ℂ} {s : Finset (σ →₀ ℕ)} (h : p.support ⊆ s)
    (q : MvPolynomial σ ℂ) :
    fockPairing p q = ∑ α ∈ s, conj (p.coeff α) * (fockWeight α * q.coeff α) :=
  Finset.sum_subset h fun α _ hα ↦ by rw [notMem_support_iff.mp hα, map_zero, zero_mul]

variable (σ) in
/-- **The inner product of the Fock space**: monomials are orthogonal and `‖x^α‖² = α!`. -/
@[reducible]
def fockCore : InnerProductSpace.Core ℂ (MvPolynomial σ ℂ) where
  inner := fockPairing
  conj_inner_symm p q := by
    classical
    rw [fockPairing_eq (s := p.support ∪ q.support) Finset.subset_union_right,
      fockPairing_eq (s := p.support ∪ q.support) Finset.subset_union_left, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  re_inner_nonneg p := by
    rw [fockPairing, map_sum]
    refine Finset.sum_nonneg fun α _ ↦ ?_
    have : conj (p.coeff α) * (fockWeight α * p.coeff α) =
        ((fockWeight α * Complex.normSq (p.coeff α) : ℝ) : ℂ) := by
      push_cast
      rw [Complex.normSq_eq_conj_mul_self]
      ring
    rw [this]
    exact mul_nonneg (fockWeight_pos α).le (Complex.normSq_nonneg _)
  add_left p q r := by
    classical
    rw [fockPairing_eq support_add, fockPairing_eq (s := p.support ∪ q.support)
      Finset.subset_union_left, fockPairing_eq (s := p.support ∪ q.support)
      Finset.subset_union_right, ← Finset.sum_add_distrib]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul]
  smul_left p q c := by
    rw [fockPairing_eq (support_smul (a := c) (f := p)), fockPairing, Finset.mul_sum]
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, map_mul, mul_assoc]
  definite p h := by
    have h' : ∑ α ∈ p.support, fockWeight α * Complex.normSq (p.coeff α) = 0 := by
      have := congrArg Complex.re h
      refine Eq.trans ?_ this
      rw [fockPairing, Complex.re_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← Complex.ofReal_re (fockWeight α * Complex.normSq (p.coeff α))]
      push_cast
      rw [Complex.normSq_eq_conj_mul_self]
      ring_nf
    ext α
    by_contra hα
    replace hα : p.coeff α ≠ 0 := by simpa using hα
    have := (Finset.sum_eq_zero_iff_of_nonneg fun β _ ↦
      mul_nonneg (fockWeight_pos β).le (Complex.normSq_nonneg _)).mp h' α (mem_support_iff.mpr hα)
    exact hα (Complex.normSq_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (fockWeight_pos α).ne'))

/-- The Fock norm on polynomials. -/
@[reducible]
def fockNormedAddCommGroup : NormedAddCommGroup (MvPolynomial σ ℂ) :=
  (fockCore σ).toNormedAddCommGroup

scoped[MvPolynomial.Fock] attribute [instance] MvPolynomial.fockNormedAddCommGroup

open scoped MvPolynomial.Fock

/-- The Fock inner product on polynomials. -/
@[reducible]
def fockInnerProductSpace : InnerProductSpace ℂ (MvPolynomial σ ℂ) :=
  InnerProductSpace.ofCore (fockCore σ).toCore

scoped[MvPolynomial.Fock] attribute [instance] MvPolynomial.fockInnerProductSpace

open scoped InnerProductSpace

theorem inner_eq_fockPairing (p q : MvPolynomial σ ℂ) : ⟪p, q⟫_ℂ = fockPairing p q := rfl

theorem inner_monomial_left (α : σ →₀ ℕ) (q : MvPolynomial σ ℂ) :
    ⟪monomial α (1 : ℂ), q⟫_ℂ = fockWeight α * q.coeff α := by
  classical
  rw [inner_eq_fockPairing, fockPairing_eq support_monomial_subset, Finset.sum_singleton,
    coeff_monomial, ite_eq_left rfl, map_one, one_mul]

/-- **Creation is adjoint to annihilation**: `⟪x_i p, q⟫ = ⟪p, ∂_i q⟫`. -/
theorem inner_X_mul_left (i : σ) (p q : MvPolynomial σ ℂ) :
    ⟪X i * p, q⟫_ℂ = ⟪p, pderiv i q⟫_ℂ := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr => rw [mul_add, inner_add_left, inner_add_left, hp, hr]
  | monomial α c =>
    have hc : (monomial α c : MvPolynomial σ ℂ) = c • monomial α 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    have hX : (X i * monomial α 1 : MvPolynomial σ ℂ) = monomial (α + Finsupp.single i 1) 1 := by
      rw [X, monomial_mul_monomial, one_mul, add_comm]
    rw [hc, mul_smul_comm, inner_smul_left, inner_smul_left, hX, inner_monomial_left,
      inner_monomial_left, coeff_pderiv, fockWeight_add_single]
    push_cast
    ring

/-- `⟪∂_i p, q⟫ = ⟪p, x_i q⟫`. -/
theorem inner_pderiv_left (i : σ) (p q : MvPolynomial σ ℂ) :
    ⟪pderiv i p, q⟫_ℂ = ⟪p, X i * q⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_X_mul_left, inner_conj_symm]

end MvPolynomial
