/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Trigonometric polynomials on the characters of a finite abelian group

A function `f` of the characters of an abelian group `K` is a trigonometric polynomial with
frequencies in the finite set `B ⊆ K` if `f(χ) = Σ_{y ∈ B} a_y χ(y)`
(`LGT.IsTrigPoly`). Sums and products of such functions are of the same kind, with the sum set of
the frequencies for products, and so are the determinant and the adjugate of a matrix of
trigonometric polynomials (`LGT.IsTrigPoly.det`, `LGT.IsTrigPoly.adjugate`).

On a finite group every function is of this form with `B` the whole group. The content is the
dependence on `B`, for example on a set of short translations that does not grow with a torus.

Nothing in this file mentions gauge theory. It belongs in QICLean, next to the block-circulant
matrices, and is here until its interface is settled.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837 (`Papers/1507.08837/U1PEPS.tex`), lines
700–707 and 742–748, where the finite range of a parent Hamiltonian is deduced from the degrees of
trigonometric polynomials.
-/

open scoped Pointwise

noncomputable section

namespace LGT

variable {K : Type*} [AddCommGroup K]

/-- **A trigonometric polynomial with frequencies in `B`**: `f(χ) = Σ_{y ∈ B} a_y χ(y)`. -/
def IsTrigPoly (B : Finset K) (f : AddChar K ℂ → ℂ) : Prop :=
  ∃ a : K → ℂ, ∀ χ, f χ = ∑ y ∈ B, a y * χ y

namespace IsTrigPoly

variable {B C : Finset K} {f g : AddChar K ℂ → ℂ}

theorem zero : IsTrigPoly B fun _ ↦ 0 :=
  ⟨0, fun χ ↦ by simp⟩

theorem apply {y : K} (hy : y ∈ B) : IsTrigPoly B fun χ ↦ χ y := by
  classical
  exact ⟨Pi.single y 1, fun χ ↦ by simp [Pi.single_apply, hy]⟩

theorem add (hf : IsTrigPoly B f) (hg : IsTrigPoly B g) : IsTrigPoly B fun χ ↦ f χ + g χ := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun χ ↦ by simp [ha, hb, add_mul, Finset.sum_add_distrib]⟩

theorem const_mul (z : ℂ) (hf : IsTrigPoly B f) : IsTrigPoly B fun χ ↦ z * f χ := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨z • a, fun χ ↦ by simp [ha, mul_assoc, Finset.mul_sum]⟩

theorem mul_const (z : ℂ) (hf : IsTrigPoly B f) : IsTrigPoly B fun χ ↦ f χ * z := by
  simpa only [mul_comm] using hf.const_mul z

theorem neg (hf : IsTrigPoly B f) : IsTrigPoly B fun χ ↦ -f χ := by
  simpa only [neg_one_mul] using hf.const_mul (-1)

theorem sub (hf : IsTrigPoly B f) (hg : IsTrigPoly B g) : IsTrigPoly B fun χ ↦ f χ - g χ := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type*} (s : Finset ι) {f : ι → AddChar K ℂ → ℂ}
    (hf : ∀ i ∈ s, IsTrigPoly B (f i)) : IsTrigPoly B fun χ ↦ ∑ i ∈ s, f i χ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The frequencies of a product are the sums of the frequencies of the factors. -/
theorem mul [DecidableEq K] (hf : IsTrigPoly B f) (hg : IsTrigPoly C g) :
    IsTrigPoly (B + C) fun χ ↦ f χ * g χ := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  simp only [ha, hb, Finset.sum_mul_sum]
  exact sum _ fun y hy ↦ sum _ fun z hz ↦ by
    have h := (apply (Finset.add_mem_add hy hz)).const_mul (a y * b z)
    simpa only [AddChar.map_add_eq_mul, mul_mul_mul_comm] using h

theorem prod [DecidableEq K] {ι : Type*} (s : Finset ι) {f : ι → AddChar K ℂ → ℂ}
    (hf : ∀ i ∈ s, IsTrigPoly B (f i)) : IsTrigPoly (s.card • B) fun χ ↦ ∏ i ∈ s, f i χ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun χ ↦ by simp [show (0 : Finset K) = {0} from rfl]⟩
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, succ_nsmul']
    exact (hf i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The determinant of an `n × n` matrix of trigonometric polynomials with frequencies in `B` has
its frequencies in the `n`-fold sum set of `B`. -/
theorem det [DecidableEq K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : AddChar K ℂ → Matrix ι ι ℂ} (hM : ∀ i j, IsTrigPoly B fun χ ↦ M χ i j) :
    IsTrigPoly (Fintype.card ι • B) fun χ ↦ (M χ).det := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact sum _ fun σ _ ↦ (prod Finset.univ fun i _ ↦ hM (σ i) i).const_mul _

/-- The entries of the adjugate of an `(n + 1) × (n + 1)` matrix of trigonometric polynomials with
frequencies in `B` have their frequencies in the `n`-fold sum set of `B`. -/
theorem adjugate [DecidableEq K] {n : ℕ} {M : AddChar K ℂ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hM : ∀ i j, IsTrigPoly B fun χ ↦ M χ i j) (i j : Fin (n + 1)) :
    IsTrigPoly (n • B) fun χ ↦ (M χ).adjugate i j := by
  simp only [Matrix.adjugate_fin_succ_eq_det_submatrix]
  have h := det (M := fun χ ↦ (M χ).submatrix j.succAbove i.succAbove) fun k l ↦ hM _ _
  rw [Fintype.card_fin] at h
  exact h.const_mul _

/-- The coefficients of a trigonometric polynomial as a function that vanishes outside `B`. -/
theorem exists_coeff [Fintype K] (hf : IsTrigPoly B f) :
    ∃ a : K → ℂ, (∀ y, a y ≠ 0 → y ∈ B) ∧ ∀ χ, f χ = ∑ y, a y * χ y := by
  classical
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun y ↦ if y ∈ B then a y else 0, fun y hy ↦ by_contra fun h ↦ hy (ite_eq_right h),
    fun χ ↦ ?_⟩
  simp only [ha, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

end IsTrigPoly

end LGT
