/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.Boson
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing

/-!
# Example: the prepotential link of `SU(2)`

In the prepotential formulation of `SU(2)` lattice gauge theory a link carries two doublets of
harmonic oscillators, `a₁, a₂` at its left end and `b₁, b₂` at its right end, with equal numbers
of excitations `N_L = a†₁a₁ + a†₂a₂ = b†₁b₁ + b†₂b₂ = N_R`. The left and right generators are
`L_α = ½ Σ a†_i (σ_α)_{ji} a_j` and `R_α = ½ Σ b†_i (σ_α)_{ij} b_j`, and the link variable is
`U = U_L U_R` with
`U_L = (N_L + 1)^{-1/2} [[a†₁, -a₂], [a†₂, a₁]]`, `U_R = [[b†₁, b†₂], [-b₂, b₁]] (N_R + 1)^{-1/2}`.

The modes are `0 = a₁`, `1 = a₂`, `2 = b₁`, `3 = b₂`. This file proves:

* `U_L U_L† = 1` and `U_R† U_R = 1` on the whole Fock space, and `U_R U_R† = 1 - P(N_R = 0) E₁₁`,
  `U_L† U_L = 1 - P(N_L = 0) E₂₂`;
* **`U U† = U† U = 1` on the states with `N_L = N_R`**: the link variable is unitary on the
  physical Hilbert space of the link;
* the generator relations `[L_T, U] = T U` and `[R_T, U] = U T` for every traceless `T`, with
  `L_T = Σ a†_i T_{ji} a_j` and `R_T = Σ b†_i T_{ij} b_j` (for `T = σ_α / 2` these are `L_α`
  and `R_α`): `U` transforms in the defining representation on both ends.

The adjoints are written out entry by entry, `U† = U_R† U_L†`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 2106–2150 (the left and right
Schwinger representations, `N_L = N_R`, and `U = U_L U_R`).

## Main results

* `LGT.SU2Prepotential.U_mul_Udag_single`, `LGT.SU2Prepotential.Udag_mul_U_single` — unitarity
  on the physical states.
* `LGT.SU2Prepotential.left_comm_U`, `LGT.SU2Prepotential.right_comm_U` — the generator
  relations.
-/

open Matrix

noncomputable section

namespace LGT

namespace SU2Prepotential

open Boson

/-- The Fock space of the four oscillators. -/
abbrev Space := Fock (Fin 4)

/-- `N_L = n_{a₁} + n_{a₂}`. -/
def NL (n : Fin 4 → ℕ) : ℕ :=
  n 0 + n 1

/-- `N_R = n_{b₁} + n_{b₂}`. -/
def NR (n : Fin 4 → ℕ) : ℕ :=
  n 2 + n 3

/-- `(N_L + 1)^{-1/2}`. -/
def fL : Module.End ℂ Space :=
  diagEnd fun n ↦ (sq (NL n + 1))⁻¹

/-- `(N_R + 1)^{-1/2}`. -/
def fR : Module.End ℂ Space :=
  diagEnd fun n ↦ (sq (NR n + 1))⁻¹

/-- The projector onto `N_L = 0`. -/
def QL : Module.End ℂ Space :=
  diagEnd fun n ↦ if NL n = 0 then 1 else 0

/-- The projector onto `N_R = 0`. -/
def PR : Module.End ℂ Space :=
  diagEnd fun n ↦ if NR n = 0 then 1 else 0

/-- `U_L`. -/
def UL : Matrix (Fin 2) (Fin 2) (Module.End ℂ Space) :=
  !![fL * cr 0, -(fL * an 1); fL * cr 1, fL * an 0]

/-- `U_L†`, entry by entry. -/
def ULdag : Matrix (Fin 2) (Fin 2) (Module.End ℂ Space) :=
  !![an 0 * fL, an 1 * fL; -(cr 1 * fL), cr 0 * fL]

/-- `U_R`. -/
def UR : Matrix (Fin 2) (Fin 2) (Module.End ℂ Space) :=
  !![cr 2 * fR, cr 3 * fR; -(an 3 * fR), an 2 * fR]

/-- `U_R†`, entry by entry. -/
def URdag : Matrix (Fin 2) (Fin 2) (Module.End ℂ Space) :=
  !![fR * an 2, -(fR * cr 3); fR * an 3, fR * cr 2]

/-- The link variable `U = U_L U_R`. Source: arXiv:1503.02312v2, lines 2133–2147. -/
def U : Matrix (Fin 2) (Fin 2) (Module.End ℂ Space) :=
  UL * UR

/-- `U† = U_R† U_L†`. -/
def Udag : Matrix (Fin 2) (Fin 2) (Module.End ℂ Space) :=
  URdag * ULdag

theorem inv_sq_mul_inv_sq (m : ℕ) : (sq (m + 1))⁻¹ * (sq (m + 1))⁻¹ = ((m : ℂ) + 1)⁻¹ := by
  rw [← mul_inv, sq_mul_sq]
  push_cast
  rfl

private theorem diagEnd_inv_sq_mul (k : (Fin 4 → ℕ) → ℕ) (X : (Fin 4 → ℕ) → ℂ) :
    diagEnd (fun n ↦ (sq (k n + 1))⁻¹) * diagEnd X * diagEnd (fun n ↦ (sq (k n + 1))⁻¹) =
      diagEnd fun n ↦ X n / ((k n : ℂ) + 1) := by
  rw [diagEnd_mul, diagEnd_mul]
  congr 1
  funext n
  simp only [Pi.mul_apply]
  rw [mul_comm, ← mul_assoc, inv_sq_mul_inv_sq, div_eq_mul_inv, mul_comm]

theorem fL_mul (X : (Fin 4 → ℕ) → ℂ) :
    fL * diagEnd X * fL = diagEnd fun n ↦ X n / ((NL n : ℂ) + 1) :=
  diagEnd_inv_sq_mul NL X

theorem fR_mul (X : (Fin 4 → ℕ) → ℂ) :
    fR * diagEnd X * fR = diagEnd fun n ↦ X n / ((NR n : ℂ) + 1) :=
  diagEnd_inv_sq_mul NR X

theorem natCast_add_one_ne_zero (k : ℕ) : (k : ℂ) + 1 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero k

theorem diag_eq_one {X : (Fin 4 → ℕ) → ℂ} (h : ∀ n, X n = 1) : diagEnd X = 1 := by
  rw [← diagEnd_one]
  congr 1
  funext n
  exact h n

theorem num_add_one_eq (i : Fin 4) :
    (diagEnd fun n : Fin 4 → ℕ ↦ (n i : ℂ) + 1) = num i + 1 := by
  rw [num, ← diagEnd_one, ← diagEnd_add]
  rfl

/-- **`U_L U_L† = 1`** on the whole Fock space. -/
theorem UL_mul_ULdag : UL * ULdag = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp only [UL, ULdag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Fin.reduceEq, not_false_eq_true]
  · rw [show fL * cr 0 * (an 0 * fL) + -(fL * an 1) * -(cr 1 * fL) =
        fL * (cr 0 * an 0 + an 1 * cr 1) * fL by noncomm_ring,
      cr_mul_an, an_mul_cr, num, ← diagEnd_add, fL_mul]
    refine diag_eq_one fun n ↦ ?_
    have h := natCast_add_one_ne_zero (NL n)
    simp only [Pi.add_apply, NL] at h ⊢
    push_cast at h ⊢
    field_simp
    ring
  · rw [show fL * cr 0 * (an 1 * fL) + -(fL * an 1) * (cr 0 * fL) =
        fL * (cr 0 * an 1 - an 1 * cr 0) * fL by noncomm_ring,
      an_mul_cr_of_ne (by decide : (0 : Fin 4) ≠ 1), sub_self, mul_zero, zero_mul]
  · rw [show fL * cr 1 * (an 0 * fL) + fL * an 0 * -(cr 1 * fL) =
        fL * (cr 1 * an 0 - an 0 * cr 1) * fL by noncomm_ring,
      an_mul_cr_of_ne (by decide : (1 : Fin 4) ≠ 0), sub_self, mul_zero, zero_mul]
  · rw [show fL * cr 1 * (an 1 * fL) + fL * an 0 * (cr 0 * fL) =
        fL * (cr 1 * an 1 + an 0 * cr 0) * fL by noncomm_ring,
      cr_mul_an, an_mul_cr, num, ← diagEnd_add, fL_mul]
    refine diag_eq_one fun n ↦ ?_
    have h := natCast_add_one_ne_zero (NL n)
    simp only [Pi.add_apply, NL] at h ⊢
    push_cast at h ⊢
    field_simp
    ring

/-- **`U_R† U_R = 1`** on the whole Fock space. -/
theorem URdag_mul_UR : URdag * UR = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp only [UR, URdag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Fin.reduceEq, not_false_eq_true]
  · rw [show fR * an 2 * (cr 2 * fR) + -(fR * cr 3) * -(an 3 * fR) =
        fR * (an 2 * cr 2 + cr 3 * an 3) * fR by noncomm_ring,
      cr_mul_an, an_mul_cr, num, ← diagEnd_add, fR_mul]
    refine diag_eq_one fun n ↦ ?_
    have h := natCast_add_one_ne_zero (NR n)
    simp only [Pi.add_apply, NR] at h ⊢
    push_cast at h ⊢
    field_simp
    ring
  · rw [show fR * an 2 * (cr 3 * fR) + -(fR * cr 3) * (an 2 * fR) =
        fR * (an 2 * cr 3 - cr 3 * an 2) * fR by noncomm_ring,
      an_mul_cr_of_ne (by decide : (3 : Fin 4) ≠ 2), sub_self, mul_zero, zero_mul]
  · rw [show fR * an 3 * (cr 2 * fR) + fR * cr 2 * -(an 3 * fR) =
        fR * (an 3 * cr 2 - cr 2 * an 3) * fR by noncomm_ring,
      an_mul_cr_of_ne (by decide : (2 : Fin 4) ≠ 3), sub_self, mul_zero, zero_mul]
  · rw [show fR * an 3 * (cr 3 * fR) + fR * cr 2 * (an 2 * fR) =
        fR * (an 3 * cr 3 + cr 2 * an 2) * fR by noncomm_ring,
      cr_mul_an, an_mul_cr, num, ← diagEnd_add, fR_mul]
    refine diag_eq_one fun n ↦ ?_
    have h := natCast_add_one_ne_zero (NR n)
    simp only [Pi.add_apply, NR] at h ⊢
    push_cast at h ⊢
    field_simp
    ring

theorem diagEnd_sub (f g : (Fin 4 → ℕ) → ℂ) : diagEnd (f - g) = diagEnd f - diagEnd g := by
  rw [eq_sub_iff_add_eq, ← diagEnd_add, sub_add_cancel]

theorem fL_mul_fL : fL * fL = diagEnd fun n ↦ ((NL n : ℂ) + 1)⁻¹ := by
  rw [fL, diagEnd_mul]
  congr 1
  funext n
  exact inv_sq_mul_inv_sq _

theorem fR_mul_fR : fR * fR = diagEnd fun n ↦ ((NR n : ℂ) + 1)⁻¹ := by
  rw [fR, diagEnd_mul]
  congr 1
  funext n
  exact inv_sq_mul_inv_sq _

theorem NL_add_e {i : Fin 4} (hi : i = 0 ∨ i = 1) (n : Fin 4 → ℕ) : NL (n + e i) = NL n + 1 := by
  rcases hi with rfl | rfl <;> simp [NL, e] <;> omega

theorem NR_add_e {i : Fin 4} (hi : i = 2 ∨ i = 3) (n : Fin 4 → ℕ) : NR (n + e i) = NR n + 1 := by
  rcases hi with rfl | rfl <;> simp [NR, e] <;> omega

theorem NL_sub_e {i : Fin 4} (hi : i = 0 ∨ i = 1) {n : Fin 4 → ℕ} (h : n i ≠ 0) :
    NL (n - e i) + 1 = NL n := by
  rcases hi with rfl | rfl <;> simp [NL, e] <;> omega

theorem NR_sub_e {i : Fin 4} (hi : i = 2 ∨ i = 3) {n : Fin 4 → ℕ} (h : n i ≠ 0) :
    NR (n - e i) + 1 = NR n := by
  rcases hi with rfl | rfl <;> simp [NR, e] <;> omega

theorem NL_sub_e_right {i : Fin 4} (hi : i = 2 ∨ i = 3) (n : Fin 4 → ℕ) : NL (n - e i) = NL n := by
  rcases hi with rfl | rfl <;> simp [NL, e]

theorem NR_sub_e_left {i : Fin 4} (hi : i = 0 ∨ i = 1) (n : Fin 4 → ℕ) : NR (n - e i) = NR n := by
  rcases hi with rfl | rfl <;> simp [NR, e]

/-- `n_i / (N(n - e_i) + 1) = n_i / N(n)` for a mode `i` counted by `N`. -/
theorem num_div_NR_sub {i : Fin 4} (hi : i = 2 ∨ i = 3) (n : Fin 4 → ℕ) :
    (n i : ℂ) * ((NR (n - e i) : ℂ) + 1)⁻¹ = (n i : ℂ) / NR n := by
  by_cases h : n i = 0
  · simp [h]
  · rw [div_eq_mul_inv]
    congr 2
    exact_mod_cast NR_sub_e hi h

theorem num_div_NL_sub {i : Fin 4} (hi : i = 0 ∨ i = 1) (n : Fin 4 → ℕ) :
    (n i : ℂ) * ((NL (n - e i) : ℂ) + 1)⁻¹ = (n i : ℂ) / NL n := by
  by_cases h : n i = 0
  · simp [h]
  · rw [div_eq_mul_inv]
    congr 2
    exact_mod_cast NL_sub_e hi h

/-- Two annihilations kill every state where either mode is empty, so the function to their right
matters only where both modes are occupied. -/
theorem an_mul_an_mul_diagEnd_congr (i j : Fin 4) {f f' : (Fin 4 → ℕ) → ℂ}
    (h : ∀ n, n i ≠ 0 → n j ≠ 0 → f n = f' n) :
    an i * an j * diagEnd f = an i * an j * diagEnd f' :=
  Finsupp.lhom_ext fun n z ↦ by
    simp only [Module.End.mul_apply, diagEnd_single, an_single]
    by_cases hj : n j = 0
    · simp [hj]
    by_cases hi : (n - e j) i = 0
    · simp [hi]
    have hi' : n i ≠ 0 := by
      intro h0
      apply hi
      simp [h0]
    rw [h n hi' hj]

/-- **`U_R U_R† = 1 - P(N_R = 0) E₁₁`**. -/
theorem UR_mul_URdag : UR * URdag = !![1 - PR, 0; 0, 1] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp only [UR, URdag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · rw [show cr 2 * fR * (fR * an 2) + cr 3 * fR * (fR * an 3) =
        cr 2 * (fR * fR * an 2) + cr 3 * (fR * fR * an 3) by noncomm_ring,
      fR_mul_fR, diagEnd_mul_an, diagEnd_mul_an, ← mul_assoc, ← mul_assoc, cr_mul_an, cr_mul_an,
      num, num, diagEnd_mul, diagEnd_mul, ← diagEnd_add, PR, ← diagEnd_one, ← diagEnd_sub]
    congr 1
    funext n
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
    rw [num_div_NR_sub (Or.inl rfl), num_div_NR_sub (Or.inr rfl), ← add_div]
    by_cases h : NR n = 0
    · rw [ite_eq_left h, h]
      simp
    · rw [ite_eq_right h, sub_zero, div_eq_one_iff_eq (by exact_mod_cast h)]
      simp only [NR]
      push_cast
      ring
  · rw [show cr 2 * fR * -(fR * cr 3) + cr 3 * fR * (fR * cr 2) =
        -(cr 2 * (fR * fR * cr 3)) + cr 3 * (fR * fR * cr 2) by noncomm_ring,
      fR_mul_fR, diagEnd_mul_cr, diagEnd_mul_cr, ← mul_assoc, ← mul_assoc, cr_mul_cr 2 3]
    simp_rw [NR_add_e (i := 3) (Or.inr rfl), NR_add_e (i := 2) (Or.inl rfl)]
    abel
  · rw [show -(an 3 * fR) * (fR * an 2) + an 2 * fR * (fR * an 3) =
        -(an 3 * (fR * fR * an 2)) + an 2 * (fR * fR * an 3) by noncomm_ring,
      fR_mul_fR, diagEnd_mul_an, diagEnd_mul_an, ← mul_assoc, ← mul_assoc, an_mul_an 2 3,
      an_mul_an_mul_diagEnd_congr 3 2 (f := fun n ↦ ((NR (n - e 2) : ℂ) + 1)⁻¹)
        (f' := fun n ↦ ((NR (n - e 3) : ℂ) + 1)⁻¹) (fun n h3 h2 ↦ by
          rw [show (NR (n - e 2) : ℂ) + 1 = NR n by exact_mod_cast NR_sub_e (Or.inl rfl) h2,
            show (NR (n - e 3) : ℂ) + 1 = NR n by exact_mod_cast NR_sub_e (Or.inr rfl) h3])]
    abel
  · rw [show -(an 3 * fR) * -(fR * cr 3) + an 2 * fR * (fR * cr 2) =
        an 3 * (fR * fR * cr 3) + an 2 * (fR * fR * cr 2) by noncomm_ring,
      fR_mul_fR, diagEnd_mul_cr, diagEnd_mul_cr, ← mul_assoc, ← mul_assoc, an_mul_cr, an_mul_cr,
      diagEnd_mul, diagEnd_mul, ← diagEnd_add]
    refine diag_eq_one fun n ↦ ?_
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [NR_add_e (Or.inr rfl), NR_add_e (Or.inl rfl)]
    have h := natCast_add_one_ne_zero (NR n + 1)
    push_cast at h ⊢
    field_simp
    simp only [NR]
    push_cast
    ring

/-- **`U_L† U_L = 1 - P(N_L = 0) E₂₂`**. -/
theorem ULdag_mul_UL : ULdag * UL = !![1, 0; 0, 1 - QL] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp only [UL, ULdag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · rw [show an 0 * fL * (fL * cr 0) + an 1 * fL * (fL * cr 1) =
        an 0 * (fL * fL * cr 0) + an 1 * (fL * fL * cr 1) by noncomm_ring,
      fL_mul_fL, diagEnd_mul_cr, diagEnd_mul_cr, ← mul_assoc, ← mul_assoc, an_mul_cr, an_mul_cr,
      diagEnd_mul, diagEnd_mul, ← diagEnd_add]
    refine diag_eq_one fun n ↦ ?_
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [NL_add_e (Or.inl rfl), NL_add_e (Or.inr rfl)]
    have h := natCast_add_one_ne_zero (NL n + 1)
    push_cast at h ⊢
    field_simp
    simp only [NL]
    push_cast
    ring
  · rw [show an 0 * fL * -(fL * an 1) + an 1 * fL * (fL * an 0) =
        -(an 0 * (fL * fL * an 1)) + an 1 * (fL * fL * an 0) by noncomm_ring,
      fL_mul_fL, diagEnd_mul_an, diagEnd_mul_an, ← mul_assoc, ← mul_assoc, an_mul_an 1 0,
      an_mul_an_mul_diagEnd_congr 0 1 (f := fun n ↦ ((NL (n - e 1) : ℂ) + 1)⁻¹)
        (f' := fun n ↦ ((NL (n - e 0) : ℂ) + 1)⁻¹) (fun n h0 h1 ↦ by
          rw [show (NL (n - e 1) : ℂ) + 1 = NL n by exact_mod_cast NL_sub_e (Or.inr rfl) h1,
            show (NL (n - e 0) : ℂ) + 1 = NL n by exact_mod_cast NL_sub_e (Or.inl rfl) h0])]
    abel
  · rw [show -(cr 1 * fL) * (fL * cr 0) + cr 0 * fL * (fL * cr 1) =
        -(cr 1 * (fL * fL * cr 0)) + cr 0 * (fL * fL * cr 1) by noncomm_ring,
      fL_mul_fL, diagEnd_mul_cr, diagEnd_mul_cr, ← mul_assoc, ← mul_assoc, cr_mul_cr 1 0]
    simp_rw [NL_add_e (i := 0) (Or.inl rfl), NL_add_e (i := 1) (Or.inr rfl)]
    abel
  · rw [show -(cr 1 * fL) * -(fL * an 1) + cr 0 * fL * (fL * an 0) =
        cr 1 * (fL * fL * an 1) + cr 0 * (fL * fL * an 0) by noncomm_ring,
      fL_mul_fL, diagEnd_mul_an, diagEnd_mul_an, ← mul_assoc, ← mul_assoc, cr_mul_an, cr_mul_an,
      num, num, diagEnd_mul, diagEnd_mul, ← diagEnd_add, QL, ← diagEnd_one, ← diagEnd_sub]
    congr 1
    funext n
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
    rw [num_div_NL_sub (Or.inr rfl), num_div_NL_sub (Or.inl rfl), ← add_div]
    by_cases h : NL n = 0
    · rw [ite_eq_left h, h]
      simp
    · rw [ite_eq_right h, sub_zero, div_eq_one_iff_eq (by exact_mod_cast h)]
      simp only [NL]
      push_cast
      ring

/-- A state with `N_L = N_R`: the physical Hilbert space of the link. -/
def IsPhysical (n : Fin 4 → ℕ) : Prop :=
  NL n = NR n

theorem fL_single (n : Fin 4 → ℕ) (z : ℂ) :
    fL (Finsupp.single n z) = Finsupp.single n ((sq (NL n + 1))⁻¹ * z) :=
  diagEnd_single _ _ _

theorem fR_single (n : Fin 4 → ℕ) (z : ℂ) :
    fR (Finsupp.single n z) = Finsupp.single n ((sq (NR n + 1))⁻¹ * z) :=
  diagEnd_single _ _ _

theorem PR_an_left {i : Fin 4} (hi : i = 0 ∨ i = 1) {n : Fin 4 → ℕ} (hn : IsPhysical n)
    (z : ℂ) : PR (an i (Finsupp.single n z)) = 0 := by
  rw [an_single, PR, diagEnd_single, NR_sub_e_left hi]
  by_cases h : NR n = 0
  · have h0 : n i = 0 := by
      rcases hi with rfl | rfl <;> simp only [IsPhysical, NL, NR] at hn h <;> omega
    simp [h0]
  · simp [h]

theorem QL_an_right {i : Fin 4} (hi : i = 2 ∨ i = 3) {n : Fin 4 → ℕ} (hn : IsPhysical n)
    (z : ℂ) : QL (an i (Finsupp.single n z)) = 0 := by
  rw [an_single, QL, diagEnd_single, NL_sub_e_right hi]
  by_cases h : NL n = 0
  · have h0 : n i = 0 := by
      rcases hi with rfl | rfl <;> simp only [IsPhysical, NL, NR] at hn h <;> omega
    simp [h0]
  · simp [h]

theorem one_sub_PR_matrix :
    (!![1 - PR, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (Module.End ℂ Space)) = 1 - !![PR, 0; 0, 0] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp

theorem one_sub_QL_matrix :
    (!![1, 0; 0, 1 - QL] : Matrix (Fin 2) (Fin 2) (Module.End ℂ Space)) = 1 - !![0, 0; 0, QL] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp

/-- **`U U† = 1` on the physical states** `N_L = N_R`. Source: arXiv:1503.02312v2,
lines 2127–2147. -/
theorem U_mul_Udag_single (i j : Fin 2) {n : Fin 4 → ℕ} (hn : IsPhysical n) (z : ℂ) :
    (U * Udag) i j (Finsupp.single n z) = if i = j then Finsupp.single n z else 0 := by
  have h : U * Udag = 1 - UL * !![PR, 0; 0, 0] * ULdag := by
    rw [U, Udag, Matrix.mul_assoc, ← Matrix.mul_assoc UR, UR_mul_URdag, ← Matrix.mul_assoc,
      one_sub_PR_matrix, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, UL_mul_ULdag]
  rw [h]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ULdag, Module.End.mul_apply, fL_single,
      PR_an_left (Or.inl rfl) hn, PR_an_left (Or.inr rfl) hn, -Finsupp.single_mul]

/-- **`U† U = 1` on the physical states** `N_L = N_R`. Source: arXiv:1503.02312v2,
lines 2127–2147. -/
theorem Udag_mul_U_single (i j : Fin 2) {n : Fin 4 → ℕ} (hn : IsPhysical n) (z : ℂ) :
    (Udag * U) i j (Finsupp.single n z) = if i = j then Finsupp.single n z else 0 := by
  have h : Udag * U = 1 - URdag * !![0, 0; 0, QL] * UR := by
    rw [U, Udag, Matrix.mul_assoc, ← Matrix.mul_assoc ULdag, ULdag_mul_UL, ← Matrix.mul_assoc,
      one_sub_QL_matrix, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, URdag_mul_UR]
  rw [h]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, UR, Module.End.mul_apply, fR_single,
      QL_an_right (Or.inl rfl) hn, QL_an_right (Or.inr rfl) hn, -Finsupp.single_mul]

/-! ### Generators -/

/-- The left modes `a₁, a₂`. -/
def lm : Fin 2 → Fin 4 :=
  ![0, 1]

/-- The right modes `b₁, b₂`. -/
def rm : Fin 2 → Fin 4 :=
  ![2, 3]

theorem lm_injective : Function.Injective lm := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [lm]

theorem rm_injective : Function.Injective rm := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [rm]

/-- The left generator `L_T = Σ a†_i T_{ji} a_j`; for `T = σ_α/2` this is
`L_α = ½ Σ a†_i (σ_α)_{ji} a_j`. Source: arXiv:1503.02312v2, line 2115. -/
def leftGen (T : Matrix (Fin 2) (Fin 2) ℂ) : Module.End ℂ Space :=
  bilin lm Tᵀ

/-- The right generator `R_T = Σ b†_i T_{ij} b_j`; for `T = σ_α/2` this is
`R_α = ½ Σ b†_i (σ_α)_{ij} b_j`. Source: arXiv:1503.02312v2, line 2120. -/
def rightGen (T : Matrix (Fin 2) (Fin 2) ℂ) : Module.End ℂ Space :=
  bilin rm T

variable (T : Matrix (Fin 2) (Fin 2) ℂ)

theorem leftGen_comm_fL : leftGen T * fL = fL * leftGen T := by
  rw [← sub_eq_zero, leftGen, fL]
  refine bilin_comm_diagEnd _ _ _ fun i j n hn ↦ ?_
  congr 3
  fin_cases i <;> fin_cases j <;> simp_all [lm, NL, e] <;> omega

theorem leftGen_comm_fR : leftGen T * fR = fR * leftGen T := by
  rw [← sub_eq_zero, leftGen, fR]
  refine bilin_comm_diagEnd _ _ _ fun i j n hn ↦ ?_
  congr 3
  fin_cases i <;> fin_cases j <;> simp_all [lm, NR, e]

theorem rightGen_comm_fL : rightGen T * fL = fL * rightGen T := by
  rw [← sub_eq_zero, rightGen, fL]
  refine bilin_comm_diagEnd _ _ _ fun i j n hn ↦ ?_
  congr 3
  fin_cases i <;> fin_cases j <;> simp_all [rm, NL, e]

theorem rightGen_comm_fR : rightGen T * fR = fR * rightGen T := by
  rw [← sub_eq_zero, rightGen, fR]
  refine bilin_comm_diagEnd _ _ _ fun i j n hn ↦ ?_
  congr 3
  fin_cases i <;> fin_cases j <;> simp_all [rm, NR, e] <;> omega

theorem lm_ne_right {r : Fin 4} (hr : r = 2 ∨ r = 3) (i : Fin 2) : lm i ≠ r := by
  rcases hr with rfl | rfl <;> fin_cases i <;> decide

theorem rm_ne_left {r : Fin 4} (hr : r = 0 ∨ r = 1) (i : Fin 2) : rm i ≠ r := by
  rcases hr with rfl | rfl <;> fin_cases i <;> decide

theorem comm_mul (A X Y : Module.End ℂ Space) :
    A * (X * Y) - X * Y * A = (A * X - X * A) * Y + X * (A * Y - Y * A) := by
  noncomm_ring

theorem comm_neg (A X : Module.End ℂ Space) : A * -X - -X * A = -(A * X - X * A) := by
  noncomm_ring

/-- The left generators do not act on the right end: `[L_T, (U_R)_{kb}] = 0`. -/
theorem leftGen_comm_UR (k b : Fin 2) : leftGen T * UR k b - UR k b * leftGen T = 0 := by
  have hfR : leftGen T * fR - fR * leftGen T = 0 := by rw [leftGen_comm_fR, sub_self]
  have hc : ∀ r, (r = 2 ∨ r = 3) → leftGen T * cr r - cr r * leftGen T = 0 :=
    fun r hr ↦ bilin_comm_cr_other _ _ (lm_ne_right hr)
  have ha : ∀ r, (r = 2 ∨ r = 3) → leftGen T * an r - an r * leftGen T = 0 :=
    fun r hr ↦ bilin_comm_an_other _ _ (lm_ne_right hr)
  fin_cases k <;> fin_cases b <;>
    simp only [UR, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      comm_mul, comm_neg, hfR, hc 2 (Or.inl rfl), hc 3 (Or.inr rfl), ha 2 (Or.inl rfl),
      ha 3 (Or.inr rfl), zero_mul, mul_zero, add_zero, neg_zero]

/-- The right generators do not act on the left end: `[R_T, (U_L)_{ak}] = 0`. -/
theorem rightGen_comm_UL (a k : Fin 2) : rightGen T * UL a k - UL a k * rightGen T = 0 := by
  have hfL : rightGen T * fL - fL * rightGen T = 0 := by rw [rightGen_comm_fL, sub_self]
  have hc : ∀ r, (r = 0 ∨ r = 1) → rightGen T * cr r - cr r * rightGen T = 0 :=
    fun r hr ↦ bilin_comm_cr_other _ _ (rm_ne_left hr)
  have ha : ∀ r, (r = 0 ∨ r = 1) → rightGen T * an r - an r * rightGen T = 0 :=
    fun r hr ↦ bilin_comm_an_other _ _ (rm_ne_left hr)
  fin_cases a <;> fin_cases k <;>
    simp only [UL, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      comm_mul, comm_neg, hfL, hc 0 (Or.inl rfl), hc 1 (Or.inr rfl), ha 0 (Or.inl rfl),
      ha 1 (Or.inr rfl), zero_mul, mul_zero, add_zero, neg_zero]

variable {T}

/-- **`[L_T, U_L] = T U_L`** for traceless `T`. -/
theorem leftGen_comm_UL (hT : T.trace = 0) (a k : Fin 2) :
    leftGen T * UL a k - UL a k * leftGen T = ∑ m, T a m • UL m k := by
  have h11 : T 1 1 = -T 0 0 := by
    rw [Matrix.trace_fin_two] at hT
    linear_combination hT
  have hfL : leftGen T * fL - fL * leftGen T = 0 := by rw [leftGen_comm_fL, sub_self]
  have hc : ∀ k, leftGen T * cr (lm k) - cr (lm k) * leftGen T = ∑ i, Tᵀ i k • cr (lm i) :=
    bilin_comm_cr lm_injective _
  have ha : ∀ k, leftGen T * an (lm k) - an (lm k) * leftGen T = -∑ j, Tᵀ k j • an (lm j) :=
    bilin_comm_an lm_injective _
  have hc0 := hc 0
  have hc1 := hc 1
  have ha0 := ha 0
  have ha1 := ha 1
  simp only [lm, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc0 hc1 ha0 ha1
  fin_cases a <;> fin_cases k <;>
    simp only [UL, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Fin.sum_univ_two] <;>
    (try rw [comm_neg]) <;>
    simp only [comm_mul, hfL, hc0, hc1, ha0, ha1, zero_mul, zero_add,
      mul_add, mul_neg, mul_smul_comm, smul_neg, h11, neg_smul, neg_neg, neg_add_rev]
  all_goals abel

/-- **`[R_T, U_R] = U_R T`** for traceless `T`. -/
theorem rightGen_comm_UR (hT : T.trace = 0) (k b : Fin 2) :
    rightGen T * UR k b - UR k b * rightGen T = ∑ m, T m b • UR k m := by
  have h11 : T 1 1 = -T 0 0 := by
    rw [Matrix.trace_fin_two] at hT
    linear_combination hT
  have hfR : rightGen T * fR - fR * rightGen T = 0 := by rw [rightGen_comm_fR, sub_self]
  have hc : ∀ k, rightGen T * cr (rm k) - cr (rm k) * rightGen T = ∑ i, T i k • cr (rm i) :=
    bilin_comm_cr rm_injective _
  have ha : ∀ k, rightGen T * an (rm k) - an (rm k) * rightGen T = -∑ j, T k j • an (rm j) :=
    bilin_comm_an rm_injective _
  have hc0 := hc 0
  have hc1 := hc 1
  have ha0 := ha 0
  have ha1 := ha 1
  simp only [rm, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hc0 hc1 ha0 ha1
  fin_cases k <;> fin_cases b <;>
    simp only [UR, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Fin.sum_univ_two] <;>
    (try rw [comm_neg]) <;>
    simp only [comm_mul, hfR, hc0, hc1, ha0, ha1, mul_zero, add_zero,
      add_mul, neg_mul, smul_mul_assoc, smul_neg, h11, neg_smul, neg_neg, neg_add_rev]
  all_goals abel

/-- **`[L_T, U] = T U`**: the link variable transforms in the defining representation at its
left end. Source: arXiv:1503.02312v2, lines 2112–2147 (with arXiv:1409.3085v2, `generators`). -/
theorem left_comm_U (hT : T.trace = 0) (a b : Fin 2) :
    leftGen T * U a b - U a b * leftGen T = ∑ m, T a m • U m b := by
  simp only [U, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    comm_mul, leftGen_comm_UL hT, leftGen_comm_UR, mul_zero, add_zero, Finset.smul_sum,
    smul_mul_assoc]
  exact Finset.sum_comm

/-- **`[R_T, U] = U T`**: the link variable transforms in the defining representation at its
right end. Source: arXiv:1503.02312v2, lines 2112–2147. -/
theorem right_comm_U (hT : T.trace = 0) (a b : Fin 2) :
    rightGen T * U a b - U a b * rightGen T = ∑ m, T m b • U a m := by
  simp only [U, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    comm_mul, rightGen_comm_UL, rightGen_comm_UR hT, zero_mul, zero_add, Finset.smul_sum,
    mul_smul_comm]
  exact Finset.sum_comm

end SU2Prepotential

end LGT

end
