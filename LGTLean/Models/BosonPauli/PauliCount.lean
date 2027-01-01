/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BosonPauli.SquareRoots
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The number of Pauli strings of the truncated position and momentum operators

A boson, such as a link of the orbifold lattice, truncated to the lowest `2^Q` levels of the
harmonic oscillator is stored in `Q` qubits by the binary digits of the level. arXiv:2505.02553v3
counts the Pauli strings in the expansion of `x̂ ∝ Â† + Â` and `p̂ ∝ i(Â† - Â)` for `Q ≤ 14` and
conjectures that their number is `Q · 2^{Q-1}` for every `Q`. **The conjecture holds**
(`LGT.BosonPauli.card_pauli_position`, `LGT.BosonPauli.card_pauli_momentum`).

The Pauli strings form a basis of the matrices (`LGT.BosonPauli.linearIndependent_pauliString`),
and the coefficient of `P` in `M` is `2^{-Q} tr(P M)` (`LGT.BosonPauli.eq_sum_pauliString`).

## Proof

The coefficients of `Â†` satisfy a recursion in the lowest digit. A string `τ ⊗ σ`, with `τ` on the
lowest digit, has a nonzero coefficient only for `τ = X, Y`, and then either `σ` consists of `1` and
`Z`, with the coefficient `∑_u ± √(2u+1)` up to a factor, or `σ` is a string of the operator for
`Q - 1` digits. The signed sums do not vanish (`LGT.BosonPauli.sum_sqrt_odd_ne_zero`). A string
occurs in `x̂` if the number of its factors `Y` is even and in `p̂` if it is odd, and both numbers
satisfy `n_{Q+1} = 2^Q + 2 n_Q`.

The upper bound, by the same counting of the strings that can occur, is in
arXiv:2110.00968v2, `main.tex`, line 554, where the count is stated for `x̂ ⊗ x̂`; that the
coefficients do not cancel in the sum over the levels is not discussed there.

## Reference

* M. Hanada, S. Matsuura, E. Mendicelli, E. Rinaldi, arXiv:2505.02553v3, `arxiv_v3.tex`, line 811.
-/

open Matrix

noncomputable section

namespace LGT

namespace BosonPauli

/-! ### Pauli strings -/

/-- The labels of the Pauli matrices. -/
inductive Pauli
  | one
  | X
  | Y
  | Z
  deriving DecidableEq, Fintype

namespace Pauli

/-- The Pauli matrices, with the rows and columns labelled by the digits `0 = false`, `1 = true`. -/
def mat : Pauli → Bool → Bool → ℂ
  | one, b, c => if b = c then 1 else 0
  | X, b, c => if b = c then 0 else 1
  | Y, false, true => -Complex.I
  | Y, true, false => Complex.I
  | Y, _, _ => 0
  | Z, false, false => 1
  | Z, true, true => -1
  | Z, _, _ => 0

/-- The sign of a Pauli matrix under transposition. -/
def sign : Pauli → ℤˣ
  | Y => -1
  | _ => 1

theorem mat_swap (τ : Pauli) (b c : Bool) : τ.mat c b = ((τ.sign : ℤ) : ℂ) * τ.mat b c := by
  cases τ <;> cases b <;> cases c <;> simp [mat, sign]

/-- The completeness relation of the Pauli matrices. -/
theorem sum_mat (a b c d : Bool) :
    ∑ τ : Pauli, τ.mat a b * τ.mat c d = if a = d ∧ b = c then 2 else 0 := by
  have h : (Finset.univ : Finset Pauli) = {one, X, Y, Z} := rfl
  rw [h]
  cases a <;> cases b <;> cases c <;> cases d <;> simp [mat] <;> norm_num

end Pauli

open Pauli

variable {Q : ℕ}

/-- The matrix element of a Pauli string between the levels `i` and `j`, by their binary digits. -/
def entry (σ : Fin Q → Pauli) (i j : ℕ) : ℂ :=
  ∏ q : Fin Q, (σ q).mat (i.testBit q) (j.testBit q)

/-- **The Pauli string** `σ_{Q-1} ⊗ ⋯ ⊗ σ_0` on `Q` qubits, as a matrix on the `2^Q` levels. -/
def pauliString (σ : Fin Q → Pauli) : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ :=
  of fun i j ↦ entry σ i j

/-- **The expansion in Pauli strings**: `M = 2^{-Q} ∑_P tr(P M) P`. -/
theorem eq_sum_pauliString (M : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ) :
    M = ∑ σ : Fin Q → Pauli, ((2 ^ Q : ℂ)⁻¹ * (pauliString σ * M).trace) • pauliString σ := by
  have key : ∀ i j k l : Fin (2 ^ Q), ∑ σ : Fin Q → Pauli, entry σ i j * entry σ k l =
      if i = l ∧ j = k then 2 ^ Q else 0 := by
    intro i j k l
    simp only [entry, ← Finset.prod_mul_distrib]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ ↦ Finset.univ)
      fun (q : Fin Q) (τ : Pauli) ↦ τ.mat (i.val.testBit q) (j.val.testBit q) *
        τ.mat (k.val.testBit q) (l.val.testBit q)]
    simp only [sum_mat]
    have hext : ∀ a b : Fin (2 ^ Q), a = b ↔ ∀ q : Fin Q, a.val.testBit q = b.val.testBit q := by
      intro a b
      refine ⟨fun h q ↦ by rw [h], fun h ↦ Fin.ext (Nat.eq_of_testBit_eq fun q ↦ ?_)⟩
      by_cases hq : q < Q
      · exact h ⟨q, hq⟩
      · have hp : 2 ^ Q ≤ 2 ^ q := Nat.pow_le_pow_right two_pos (not_lt.1 hq)
        rw [Nat.testBit_lt_two_pow (a.isLt.trans_le hp),
          Nat.testBit_lt_two_pow (b.isLt.trans_le hp)]
    by_cases h : i = l ∧ j = k
    · rw [ite_eq_left h, h.1, h.2]
      simp
    · rw [ite_eq_right h]
      rw [hext, hext, ← forall_and, not_forall] at h
      obtain ⟨q, hq⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ q) (ite_eq_right hq)
  ext i j
  have h1 : ∀ σ : Fin Q → Pauli, ((2 ^ Q : ℂ)⁻¹ * (pauliString σ * M).trace) * entry σ i j =
      ∑ k, ∑ l, (2 ^ Q : ℂ)⁻¹ * M l k * (entry σ k l * entry σ i j) := by
    intro σ
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauliString, of_apply,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  change _ = ∑ σ : Fin Q → Pauli, _ * entry σ i j
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin Q → Pauli))), ← Finset.mul_sum, key]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
  · have h2 : (2 ^ Q : ℂ) ≠ 0 := by positivity
    simp only [and_self, ite_true]
    field_simp
  · intro l _ hl
    simp [hl]
  · simp
  · intro k _ hk
    exact Finset.sum_eq_zero fun l _ ↦ by simp [hk]
  · simp

/-- **The Pauli strings are a basis** of the matrices on `Q` qubits, so that the expansion is
unique. -/
theorem linearIndependent_pauliString :
    LinearIndependent ℂ (pauliString : (Fin Q → Pauli) → _) := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank (fun M _ ↦ ?_) ?_
  · rw [eq_sum_pauliString M]
    exact Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)
  · rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_fin, show Fintype.card Pauli = 2 * 2 from rfl, mul_pow]

/-! ### The operators -/

/-- **The truncated position operator** `Â† + Â` on the levels `0, …, 2^Q - 1`, with the matrix
elements `√n` between `n - 1` and `n`. -/
def position (Q : ℕ) : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ :=
  of fun i j ↦ if i.val = j + 1 then (√(i : ℝ) : ℂ) else if j.val = i + 1 then (√(j : ℝ) : ℂ) else 0

/-- **The truncated momentum operator** `i(Â† - Â)`. -/
def momentum (Q : ℕ) : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ :=
  of fun i j ↦ if i.val = j + 1 then Complex.I * (√(i : ℝ) : ℂ) else
    if j.val = i + 1 then -Complex.I * (√(j : ℝ) : ℂ) else 0

/-! ### The coefficients of the raising operator -/

/-- `tr(P Â†)` for the raising operator with the matrix elements `c √n`. -/
def raise (c : ℝ) (σ : Fin Q → Pauli) : ℂ :=
  ∑ j ∈ Finset.range (2 ^ Q - 1), ((c * √((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * entry σ j (j + 1)

/-- The diagonal sum `∑_u c √(2u+1) ⟨u|P|u⟩`. -/
def diagSum (c : ℝ) (σ : Fin Q → Pauli) : ℂ :=
  ∑ u ∈ Finset.range (2 ^ Q), ((c * √((2 * u + 1 : ℕ) : ℝ) : ℝ) : ℂ) * entry σ u u

theorem entry_cons (τ : Pauli) (σ : Fin Q → Pauli) (b c : Bool) (i j : ℕ) :
    entry (Fin.cons τ σ : Fin (Q + 1) → Pauli) (2 * i + b.toNat) (2 * j + c.toNat) =
      τ.mat b c * entry σ i j := by
  have h0 : ∀ (b : Bool) (i : ℕ), (2 * i + b.toNat).testBit 0 = b := fun b i ↦ by
    cases b <;> simp [Nat.testBit_zero, Nat.add_mod]
  have h1 : ∀ (b : Bool) (i q : ℕ), (2 * i + b.toNat).testBit (q + 1) = i.testBit q :=
    fun b i q ↦ by
      rw [Nat.testBit_add_one]
      congr 1
      cases b
      · simp
      · simp; omega
  rw [entry, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, h0, h1]
  rfl

private theorem sum_range_two_mul_add_one (f : ℕ → ℂ) (k : ℕ) :
    ∑ j ∈ Finset.range (2 * k + 1), f j =
      ∑ u ∈ Finset.range (k + 1), f (2 * u) + ∑ u ∈ Finset.range k, f (2 * u + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ _ (k + 1),
      Finset.sum_range_succ (fun u ↦ f (2 * u + 1)) k, show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
    ring

/-- **The recursion in the lowest digit.** The transitions from even levels change only this
digit; the others change it from `1` to `0` and raise the number formed by the other digits. -/
theorem raise_cons (c : ℝ) (τ : Pauli) (σ : Fin Q → Pauli) :
    raise c (Fin.cons τ σ : Fin (Q + 1) → Pauli) =
      τ.mat false true * diagSum c σ + τ.mat true false * raise (c * √2) σ := by
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ Q = k + 1 := ⟨2 ^ Q - 1, by have := Nat.one_le_two_pow (n := Q); omega⟩
  rw [raise, diagSum, raise, show 2 ^ (Q + 1) - 1 = 2 * k + 1 by rw [pow_succ]; omega, hk,
    Nat.add_sub_cancel, sum_range_two_mul_add_one, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    have h := entry_cons τ σ false true u u
    simp only [Bool.toNat_false, Bool.toNat_true, add_zero] at h
    rw [h]
    ring
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    have h := entry_cons τ σ true false u (u + 1)
    simp only [Bool.toNat_false, Bool.toNat_true, add_zero] at h
    rw [show 2 * u + 1 + 1 = 2 * (u + 1) by ring, h, Nat.cast_mul, Real.sqrt_mul (by simp)]
    push_cast
    ring

/-- The strings of `1` and `Z`. -/
def IsDiagString (σ : Fin Q → Pauli) : Prop :=
  ∀ q, σ q = .one ∨ σ q = .Z

theorem diagSum_eq_zero {σ : Fin Q → Pauli} (h : ¬ IsDiagString σ) (c : ℝ) : diagSum c σ = 0 := by
  obtain ⟨q, hq⟩ := not_forall.1 h
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [entry, Finset.prod_eq_zero (Finset.mem_univ q), mul_zero]
  revert hq
  cases σ q <;> cases u.testBit q <;> simp [mat]

theorem diagSum_ne_zero {σ : Fin Q → Pauli} (h : IsDiagString σ) {c : ℝ} (hc : c ≠ 0) :
    diagSum c σ ≠ 0 := by
  have h1 : ∀ u : ℕ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ entry σ u u = s := by
    intro u
    refine Finset.prod_induction _ (fun z : ℂ ↦ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ z = s) ?_ ?_ ?_
    · rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
      refine ⟨s * t, ?_, by push_cast; rfl⟩
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
    · exact ⟨1, .inl rfl, by simp⟩
    · intro q _
      rcases h q with h | h <;> rw [h] <;> cases u.testBit q
      · exact ⟨1, .inl rfl, by simp [mat]⟩
      · exact ⟨1, .inl rfl, by simp [mat]⟩
      · exact ⟨1, .inl rfl, by simp [mat]⟩
      · exact ⟨-1, .inr rfl, by simp [mat]⟩
  choose χ hχ hχ' using h1
  have h2 : diagSum c σ =
      ((c * ∑ u ∈ Finset.range (2 ^ Q), χ u * √((2 * u + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [diagSum, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hχ']
    push_cast
    ring
  rw [h2, Complex.ofReal_ne_zero]
  exact mul_ne_zero hc (sum_sqrt_odd_ne_zero Q hχ)

theorem raise_eq_zero {σ : Fin Q → Pauli} (h : IsDiagString σ) (c : ℝ) : raise c σ = 0 := by
  cases Q with
  | zero => simp [raise]
  | succ Q =>
    rw [← Fin.cons_self_tail σ, raise_cons]
    rcases h 0 with h | h <;> rw [h] <;> simp [mat]

/-- **The strings of the raising operator**, by recursion in the lowest digit. -/
theorem raise_cons_ne_zero_iff {c : ℝ} (hc : c ≠ 0) (τ : Pauli) (σ : Fin Q → Pauli) :
    raise c (Fin.cons τ σ : Fin (Q + 1) → Pauli) ≠ 0 ↔
      (τ = .X ∨ τ = .Y) ∧ (IsDiagString σ ∨ raise (c * √2) σ ≠ 0) := by
  rw [raise_cons]
  by_cases h : IsDiagString σ
  · have h1 := diagSum_ne_zero h hc
    rw [raise_eq_zero h]
    cases τ <;> simp [mat, h, h1]
  · rw [diagSum_eq_zero h]
    cases τ <;> simp [mat, h]

/-! ### The count -/

/-- The sign of a Pauli string under transposition: `-1` for an odd number of factors `Y`. -/
def stringSign (σ : Fin Q → Pauli) : ℤˣ :=
  ∏ q, (σ q).sign

theorem entry_swap (σ : Fin Q → Pauli) (i j : ℕ) :
    entry σ j i = ((stringSign σ : ℤ) : ℂ) * entry σ i j := by
  rw [entry, entry, stringSign, Units.coe_prod]
  push_cast
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun q _ ↦ mat_swap _ _ _

open Classical in
theorem card_isDiagString : Fintype.card {σ : Fin Q → Pauli // IsDiagString σ} = 2 ^ Q := by
  have h : (Finset.univ.filter fun σ : Fin Q → Pauli ↦ IsDiagString σ) =
      Fintype.piFinset fun _ ↦ ({.one, .Z} : Finset Pauli) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.mem_insert, Finset.mem_singleton]
    rfl
  rw [Fintype.card_subtype, h, Fintype.card_piFinset]
  simp

open Classical in
/-- **The strings of the raising operator with a given sign** are `Q 2^{Q-1}` in number. -/
theorem card_raise (s : ℤˣ) {c : ℝ} (hc : c ≠ 0) :
    (Finset.univ.filter fun σ : Fin Q → Pauli ↦ raise c σ ≠ 0 ∧ stringSign σ = s).card =
      Q * 2 ^ (Q - 1) := by
  induction Q generalizing s c with
  | zero => simp [raise]
  | succ Q ih =>
    have hc' : c * √2 ≠ 0 := mul_ne_zero hc (by positivity)
    have h1 : (Finset.univ.filter fun σ : Fin (Q + 1) → Pauli ↦
        raise c σ ≠ 0 ∧ stringSign σ = s).card = (Finset.univ.filter fun σ : Fin Q → Pauli ↦
          IsDiagString σ ∨ raise (c * √2) σ ≠ 0).card := by
      refine Finset.card_nbij' (fun σ ↦ Fin.tail σ)
        (fun σ ↦ Fin.cons (if stringSign σ = s then .X else .Y) σ) ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
        rw [← Fin.cons_self_tail σ, raise_cons_ne_zero_iff hc] at hσ
        exact hσ.1.2
      · intro σ hσ
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
        rw [raise_cons_ne_zero_iff hc]
        refine ⟨⟨by split_ifs <;> simp, hσ⟩, ?_⟩
        rw [stringSign, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        change _ * stringSign σ = s
        split_ifs with h
        · rw [h]
          exact one_mul s
        · rcases Int.units_eq_one_or (stringSign σ) with h1 | h1 <;>
            rcases Int.units_eq_one_or s with h2 | h2 <;> simp_all [sign]
      · intro σ hσ
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ
        have h3 := hσ.1
        rw [← Fin.cons_self_tail σ, raise_cons_ne_zero_iff hc] at h3
        have h4 : (σ 0).sign * stringSign (Fin.tail σ) = s := by
          rw [← hσ.2, stringSign, stringSign, Fin.prod_univ_succ]
          rfl
        change Fin.cons (if stringSign (Fin.tail σ) = s then .X else .Y) (Fin.tail σ) = σ
        conv_rhs => rw [← Fin.cons_self_tail σ]
        congr 1
        rcases h3.1 with h5 | h5 <;> rw [h5] at h4 ⊢
        · rw [ite_eq_left]
          simpa [sign] using h4
        · rw [ite_eq_right]
          intro h6
          rw [h6] at h4
          rcases Int.units_eq_one_or s with h2 | h2 <;> simp [sign, h2] at h4
      · intro σ _
        exact Fin.tail_cons _ _
    have h2 : (Finset.univ.filter fun σ : Fin Q → Pauli ↦ IsDiagString σ ∨ raise (c * √2) σ ≠ 0) =
        (Finset.univ.filter fun σ : Fin Q → Pauli ↦ IsDiagString σ) ∪
          ((Finset.univ.filter fun σ : Fin Q → Pauli ↦ raise (c * √2) σ ≠ 0 ∧ stringSign σ = 1) ∪
          (Finset.univ.filter fun σ : Fin Q → Pauli ↦
            raise (c * √2) σ ≠ 0 ∧ stringSign σ = -1)) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rcases Int.units_eq_one_or (stringSign σ) with h | h <;> simp [h]
    rw [h1, h2, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, ih 1 hc', ih (-1) hc',
      ← Fintype.card_subtype, card_isDiagString]
    · rcases Q with _ | Q
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ]
        ring
    · refine Finset.disjoint_filter.2 fun σ _ h h' ↦ ?_
      rw [h.2] at h'
      exact absurd h'.2 (by decide)
    · rw [← Finset.filter_or]
      refine Finset.disjoint_filter.2 fun σ _ h h' ↦ ?_
      rcases h' with h' | h' <;> exact h'.1 (raise_eq_zero h _)

private theorem sum_band (g : ℕ → ℕ → ℂ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), (if j = i + 1 then g i j else 0) =
      ∑ i ∈ Finset.range k, g i (i + 1) := by
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
  exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left (by have := Finset.mem_range.1 hi; omega)

/-- The coefficient of a string in a band matrix with elements `α √n` and `β √n` next to the
diagonal. -/
theorem trace_band (α β : ℂ) (σ : Fin Q → Pauli) :
    (pauliString σ * of fun i j : Fin (2 ^ Q) ↦ if i.val = j + 1 then α * (√(i : ℝ) : ℂ) else
      if j.val = i + 1 then β * (√(j : ℝ) : ℂ) else 0).trace =
      (α + β * ((stringSign σ : ℤ) : ℂ)) * raise 1 σ := by
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ Q = k + 1 :=
    ⟨2 ^ Q - 1, by have := Nat.one_le_two_pow (n := Q); omega⟩
  have h1 : (pauliString σ * of fun i j : Fin (2 ^ Q) ↦ if i.val = j + 1 then
      α * (√(i : ℝ) : ℂ) else if j.val = i + 1 then β * (√(j : ℝ) : ℂ) else 0).trace =
      ∑ i ∈ Finset.range (2 ^ Q), ∑ j ∈ Finset.range (2 ^ Q),
        ((if j = i + 1 then α * (√(j : ℝ) : ℂ) * entry σ i j else 0) +
          if i = j + 1 then β * (√(i : ℝ) : ℂ) * entry σ i j else 0) := by
    rw [Matrix.trace, ← Fin.sum_univ_eq_sum_range (fun i ↦ ∑ j ∈ Finset.range (2 ^ Q),
      ((if j = i + 1 then α * (√(j : ℝ) : ℂ) * entry σ i j else 0) +
        if i = j + 1 then β * (√(i : ℝ) : ℂ) * entry σ i j else 0))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range (fun j ↦
      ((if j = i.val + 1 then α * (√(j : ℝ) : ℂ) * entry σ i j else 0) +
        if i.val = j + 1 then β * (√(i : ℝ) : ℂ) * entry σ i j else 0))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [pauliString, of_apply]
    by_cases h1 : j.val = i.val + 1
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega), add_zero]
      ring
    · rw [ite_eq_right h1, ite_eq_right h1, zero_add]
      by_cases h2 : i.val = j.val + 1
      · rw [ite_eq_left h2, ite_eq_left h2]
        ring
      · rw [ite_eq_right h2, ite_eq_right h2, mul_zero]
  rw [h1]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : ℕ ↦
      if i = j + 1 then β * (√(i : ℝ) : ℂ) * entry σ i j else 0), raise, hk, Nat.add_sub_cancel,
    sum_band fun i j : ℕ ↦ α * (√(j : ℝ) : ℂ) * entry σ i j,
    sum_band fun j i : ℕ ↦ β * (√(i : ℝ) : ℂ) * entry σ i j, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [entry_swap σ i (i + 1), one_mul]
  ring

/-- **The position operator truncated to `2^Q` levels has `Q · 2^{Q-1}` Pauli strings**: this is
the number of strings `P` with a coefficient `2^{-Q} tr(P x̂) ≠ 0`. This is the conjecture of
arXiv:2505.02553v3, `arxiv_v3.tex`, line 811, for `x̂`. -/
theorem card_pauli_position (Q : ℕ) :
    Nat.card {σ : Fin Q → Pauli // (pauliString σ * position Q).trace ≠ 0} = Q * 2 ^ (Q - 1) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_raise 1 one_ne_zero]
  congr 1
  refine Finset.filter_congr fun σ _ ↦ ?_
  have h := trace_band 1 1 σ
  simp only [one_mul] at h
  rw [position, h]
  rcases Int.units_eq_one_or (stringSign σ) with h | h <;> simp [h]

/-- **The momentum operator truncated to `2^Q` levels has `Q · 2^{Q-1}` Pauli strings**: the
conjecture of arXiv:2505.02553v3, `arxiv_v3.tex`, line 811, for `p̂`. -/
theorem card_pauli_momentum (Q : ℕ) :
    Nat.card {σ : Fin Q → Pauli // (pauliString σ * momentum Q).trace ≠ 0} = Q * 2 ^ (Q - 1) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_raise (-1) one_ne_zero]
  congr 1
  refine Finset.filter_congr fun σ _ ↦ ?_
  rw [momentum, trace_band Complex.I (-Complex.I) σ]
  rcases Int.units_eq_one_or (stringSign σ) with h | h <;> simp [h]

end BosonPauli

end LGT

end
