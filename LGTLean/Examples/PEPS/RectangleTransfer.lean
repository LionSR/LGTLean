/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TridiagonalDeterminant
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp

/-!
# The transfer recursion along a strip of plaquettes

In the expansion of the pure gauge `SU(2)` state of arXiv:1607.08115 the loops of the lowest order
around a strip of `l` plaquettes use every link of the two long sides once. Between the two long
sides they run along the rungs of the strip. The sum of these loop configurations is a sum of
products of two tridiagonal determinants, one for the way from the bottom to the top and one for the
way back. For the matrices `b_i`, `t_i` of the bottom and top links and `v_i` of the rungs, all of
determinant one, the sum is `tr(t_{l-1}⁻¹ M_{l-1} b_{l-1} v_l)` with the recursion

`M_0 = ½ v_0⁻¹`,
`M_{n+1} = ½ tr(K_n v_{n+1}) v_{n+1}⁻¹ - ¼ (v_{n+1} K_n v_{n+1})⁻¹`, `K_n = t_n⁻¹ M_n b_n`,

in which the last inverse stands for the adjugate (`LGT.RectangleTransfer.sums_eq`). The first
term closes the loops at the rung, the second one lets them pass.

Source of the loop expansion: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, lines 1584–1586.
-/

open Finset Matrix ManyBody

noncomputable section

namespace LGT

namespace RectangleTransfer

/-- The mode of a horizontal link: whether it leads forward, and the colour. -/
abbrev LinkMode : Type :=
  Bool × Fin 2

/-- The modes of the bottom and the top link of one plaquette. -/
abbrev CellMode : Type :=
  LinkMode × LinkMode

variable (b t v : ℕ → Matrix (Fin 2) (Fin 2) ℂ)

/-- The step from the bottom link to the top link of the same plaquette. -/
def upDiag (i : ℕ) (φ : CellMode) : ℂ :=
  match φ with
  | ((true, s), (false, s')) => 1 / 2 * (b i * v (i + 1)) s s'
  | ((false, s), (true, s')) => 1 / 2 * ((b i).adjugate * v i) s s'
  | _ => 0

/-- The product of the two steps from the bottom to the top that exchange two plaquettes. -/
def upCross (i : ℕ) (ψ φ : CellMode) : ℂ :=
  match ψ, φ with
  | ((true, s), (false, s')), ((false, r), (true, r')) =>
    1 / 4 * ((b i * v (i + 1)) s r' * ((b (i + 1)).adjugate * v (i + 1)) r s')
  | _, _ => 0

/-- The step from the top link to the bottom link of the same plaquette. -/
def downDiag (i : ℕ) (φ : CellMode) : ℂ :=
  match φ with
  | ((false, s), (true, s')) => 1 / 2 * (t i * (v (i + 1)).adjugate) s' s
  | ((true, s), (false, s')) => 1 / 2 * ((t i).adjugate * (v i).adjugate) s' s
  | _ => 0

/-- The product of the two steps from the top to the bottom that exchange two plaquettes. -/
def downCross (i : ℕ) (ψ φ : CellMode) : ℂ :=
  match ψ, φ with
  | ((false, s), (true, s')), ((true, r), (false, r')) =>
    1 / 4 * ((t i * (v (i + 1)).adjugate) s' r *
      ((t (i + 1)).adjugate * (v (i + 1)).adjugate) r' s)
  | _, _ => 0

/-- **The transfer recursion** along the strip. -/
def transfer : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => (1 / 2 : ℂ) • (v 0).adjugate
  | n + 1 => (1 / 2 * ((t n).adjugate * transfer n * b n * v (n + 1)).trace : ℂ) •
      (v (n + 1)).adjugate - (1 / 4 : ℂ) •
        (v (n + 1) * ((t n).adjugate * transfer n * b n) * v (n + 1)).adjugate

theorem upCross_mul_downCross (i : ℕ) (ψ φ : CellMode) :
    upCross b v i ψ φ * downCross t v i ψ φ = 0 := by
  obtain ⟨⟨_ | _, s⟩, ⟨_ | _, s'⟩⟩ := ψ <;> obtain ⟨⟨_ | _, r⟩, ⟨_ | _, r'⟩⟩ := φ <;>
    simp [upCross, downCross]

theorem trace_adjugate_two (A : Matrix (Fin 2) (Fin 2) ℂ) : A.adjugate.trace = A.trace := by
  rw [adjugate_fin_two, trace_fin_two_of, trace_fin_two, add_comm]

theorem adjugate_sub_two (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (A - B).adjugate = A.adjugate - B.adjugate := by
  rw [adjugate_fin_two, adjugate_fin_two, adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem adjugate_smul_two (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (c • A).adjugate = c • A.adjugate := by
  rw [adjugate_fin_two, adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem adjugate_adjugate_two (A : Matrix (Fin 2) (Fin 2) ℂ) : A.adjugate.adjugate = A := by
  rw [adjugate_fin_two, adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem trace_cycle_three (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    (A * (B * (C * D))).trace = (D * (A * (B * C))).trace := by
  rw [trace_mul_comm D]
  simp only [Matrix.mul_assoc]

private theorem sum_two (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ s, ∑ s', 1 / 2 * A s s' * (1 / 2 * B s' s) = 1 / 4 * (A * B).trace := by
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem sum_two' (A B C : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    ∑ s, ∑ s', 1 / 4 * (A s' i * B j s) * C s s' =
      1 / 4 * (B * C * A) j i := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem sum_two'' (A B C : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    ∑ s, ∑ s', 1 / 4 * (A s i * B j s') * C s' s = 1 / 4 * (B * C * A) j i := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem sum_four (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ x, ∑ x₁, ∑ x₂, ∑ x₃, 1 / 2 * A x₁ x * (1 / 4 * (B x₂ x₁ * C x x₃)) * D x₃ x₂ =
      1 / 8 * (A * C * D * B).trace := by
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem sum_four' (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ x, ∑ x₁, ∑ x₂, ∑ x₃, 1 / 2 * A x x₁ * (1 / 4 * (B x₃ x * C x₁ x₂)) * D x₂ x₃ =
      1 / 8 * (A * C * D * B).trace := by
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The sum over the two sides of one rung. -/
private theorem sum_diag (n : ℕ) : ∑ φ, upDiag b v n φ * downDiag t v n φ =
    1 / 2 * ((v n).adjugate * b n * v (n + 1) * (t n).adjugate).trace := by
  have h1 : ((b n).adjugate * v n * (t n * (v (n + 1)).adjugate)).trace =
      (b n * v (n + 1) * ((t n).adjugate * (v n).adjugate)).trace := by
    rw [← trace_adjugate_two]
    simp only [adjugate_mul_distrib, adjugate_adjugate_two, Matrix.mul_assoc]
    rw [trace_mul_comm (b n)]
    simp only [Matrix.mul_assoc]
  have h2 : ((v n).adjugate * b n * v (n + 1) * (t n).adjugate).trace =
      (b n * v (n + 1) * ((t n).adjugate * (v n).adjugate)).trace := by
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm (v n).adjugate]
    simp only [Matrix.mul_assoc]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, upDiag, downDiag, mul_zero,
    sum_const_zero, add_zero, zero_add, sum_two]
  rw [h1, h2]
  ring

/-- **The three sums of products of determinants**: the closed configurations of the first `n + 1`
plaquettes, and those with one path left open at the last bottom and top link. -/
theorem sums_eq (n : ℕ) :
    pairSum (upDiag b v) (upCross b v) (downDiag t v) (downCross t v) (n + 1) =
        ((t n).adjugate * transfer b t v n * b n * v (n + 1)).trace ∧
      (∀ s s', leftSum (upDiag b v) (upCross b v) (downDiag t v) (downCross t v) n
        ((true, s), (false, s')) = ((t n).adjugate * transfer b t v n) s' s) ∧
      ∀ s s', leftSum (downDiag t v) (downCross t v) (upDiag b v) (upCross b v) n
        ((false, s), (true, s')) = ((b n).adjugate * (transfer b t v n).adjugate) s s' := by
  induction n with
  | zero =>
    refine ⟨?_, fun s s' ↦ ?_, fun s s' ↦ ?_⟩
    · rw [pairSum_one, sum_diag, transfer, trace_mul_comm]
      simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_assoc]
    · rw [leftSum_zero]
      simp [downDiag, transfer]
    · rw [leftSum_zero]
      simp [upDiag, transfer, adjugate_smul_two, adjugate_adjugate_two]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, fun s s' ↦ ?_, fun s s' ↦ ?_⟩
    · rw [pairSum_succ _ _ _ _ (upCross_mul_downCross b t v), sum_diag]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, upCross, downCross, upDiag, downDiag, h2,
        h3, h1, zero_mul, mul_zero, sum_const_zero, add_zero, zero_add, sum_four, sum_four']
      rw [transfer]
      generalize transfer b t v n = M
      generalize ((t n).adjugate * M * b n * v (n + 1)).trace = c
      have e1 : (t (n + 1) * (v (n + 1 + 1)).adjugate * ((b (n + 1)).adjugate * v (n + 1)) *
          ((t n).adjugate * M) * (b n * v (n + 1))).trace =
          (b (n + 1) * v (n + 1 + 1) * ((t (n + 1)).adjugate * (v (n + 1)).adjugate) *
            ((b n).adjugate * M.adjugate) * (t n * (v (n + 1)).adjugate)).trace := by
        rw [← trace_adjugate_two]
        simp only [adjugate_mul_distrib, adjugate_adjugate_two, Matrix.mul_assoc]
        rw [trace_cycle_three (b (n + 1))]
        simp only [Matrix.mul_assoc]
      have e2 : ((t (n + 1)).adjugate * (v (n + 1) * ((t n).adjugate * M * b n) *
          v (n + 1)).adjugate * b (n + 1) * v (n + 1 + 1)).trace =
          (b (n + 1) * v (n + 1 + 1) * ((t (n + 1)).adjugate * (v (n + 1)).adjugate) *
            ((b n).adjugate * M.adjugate) * (t n * (v (n + 1)).adjugate)).trace := by
        rw [Matrix.mul_assoc _ (b (n + 1)), trace_mul_comm]
        simp only [adjugate_mul_distrib, adjugate_adjugate_two, Matrix.mul_assoc]
      have e3 : ((v (n + 1)).adjugate * b (n + 1) * v (n + 1 + 1) * (t (n + 1)).adjugate).trace =
          ((t (n + 1)).adjugate * (v (n + 1)).adjugate * b (n + 1) * v (n + 1 + 1)).trace := by
        rw [trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [e1, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, trace_sub, Matrix.mul_smul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        trace_smul, trace_smul, e2, e3, smul_eq_mul, smul_eq_mul]
      ring
    · rw [leftSum_succ, h1]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, downCross, downDiag, h3, zero_mul,
        sum_const_zero, add_zero, zero_add, sum_two']
      rw [transfer]
      simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        adjugate_mul_distrib, adjugate_adjugate_two, Matrix.mul_assoc]
      ring
    · rw [leftSum_succ, pairSum_comm, h1]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, upCross, upDiag, h2, zero_mul,
        sum_const_zero, add_zero, zero_add, sum_two'']
      rw [transfer]
      simp only [adjugate_sub_two, adjugate_smul_two, Matrix.mul_sub, Matrix.mul_smul,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, adjugate_adjugate_two, Matrix.mul_assoc]
      ring

end RectangleTransfer

end LGT

end
