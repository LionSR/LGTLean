/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.FermionicU1Vertex

/-!
# Rotation-invariant fiducial states of the fermionic `U(1)` PEPS

A rotation of the square lattice by a quarter turn permutes the four legs at a vertex. It acts on
the fermions by `ψ† ↦ η_p ψ†`, `l_±† ↦ η_u u_∓†`, `r_∓† ↦ η_d d_±†`, `u_∓† ↦ η_r r_∓†` and
`d_±† ↦ η_l l_±†`, with phases that satisfy `η_u η_d = 1` and `η_r η_l = -1`. This file determines
the matrices `T` for which the fiducial state `exp(Σ T_{ij} a_i† b_j†) |Ω⟩` of the Gauss law is
fixed.

* `LGT.FermionicPEPS.U1.secondQ_rotation_fiducial` — the rotation acts by `T ↦ R_Aᵀ T R_B`, on even
  and odd vertices alike.
* `LGT.FermionicPEPS.U1.rotation_fiducial_iff` — the state is fixed if and only if `T` has the form
  `T_η` with parameters `t, x, y, z, w`, where `t = 0` unless `η_p⁴ = -1`. The source says that the
  condition `T = R_Aᵀ T R_B` can be satisfied only for `η_p⁴ = -1` (line 571); this is so for
  `t ≠ 0`, and for `t = 0` the matter fermion is decoupled.
* `LGT.FermionicPEPS.U1.rotation_one_fiducial_iff` — Statement `lemma:rot`, the case
  `η_u = η_r = 1`, for the fiducial state.
* `LGT.FermionicPEPS.U1.virtualPhase_mul_rotForm` — the phases `η_r, η_u` are removed by a phase
  transformation of the virtual modes.
* `LGT.FermionicPEPS.U1.rotForm_and_antisymm_iff` — when the block of `T` between virtual modes is
  antisymmetric, the condition of the source for translation invariance, `T` is the matrix
  `T(t, y, z)` of Statement `th:Tmatrix`.

The statements concern one vertex. The invariance of the state of the whole torus, obtained by
projecting the virtual fermions on the bonds, under rotations and translations is in
`LGTLean/Examples/PEPS/GaussianU1Torus.lean`; the reduction to `t > 0` is not proved.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 366–436 and
458–663.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionicPEPS

open FermionFock

namespace U1

/-! ### Changes of modes that preserve the two families -/

section Families

variable {n ι κ : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [Fintype κ] {a : ι → n} {b : κ → n}

/-- A change of modes that maps `a_i† ↦ Σ_j (R_A)_{ij} a_j†` and `b_i† ↦ Σ_j (R_B)_{ij} b_j†` acts
on the pairing states by `T ↦ R_Aᵀ T R_B`. Source: arXiv:1507.08837, lines 536–569. -/
theorem secondQ_exp_pairingOf {M : Matrix n n ℂ} {RA : Matrix ι ι ℂ} {RB : Matrix κ κ ℂ}
    (hA : ∀ i, ∑ y, M y (a i) • cdag (n := n) y = ∑ j, RA i j • cdag (a j))
    (hB : ∀ i, ∑ y, M y (b i) • cdag (n := n) y = ∑ j, RB i j • cdag (b j)) (T : Matrix ι κ ℂ) :
    secondQ M (IsNilpotent.exp (pairingOf a b T) 1) =
      IsNilpotent.exp (pairingOf a b (RAᵀ * T * RB)) (1 : Fock n) := by
  have h : secondQ M * pairingOf a b T = pairingOf a b (RAᵀ * T * RB) * secondQ M := by
    have h1 : ∀ i j, secondQ M * (cdag (a i) * cdag (b j)) =
        ((∑ k, RAᵀ k i • cdag (a k)) * ∑ l, RBᵀ l j • cdag (b l)) * secondQ M := fun i j ↦ by
      rw [← mul_assoc, secondQ_mul_cdag, hA, mul_assoc, secondQ_mul_cdag, hB, mul_assoc]
      rfl
    have h2 := sum_smul_sum_mul_sum RAᵀ RBᵀ T (fun k ↦ cdag (n := n) (a k)) fun l ↦ cdag (b l)
    rw [Matrix.transpose_transpose] at h2
    rw [pairingOf_apply, pairingOf_apply, ← h2]
    simp only [Finset.mul_sum, Finset.sum_mul _ _ (secondQ M), mul_smul_comm, h1, smul_mul_assoc]
  have h3 := LinearMap.congr_fun (mul_exp_eq_exp_mul_of_isNilpotent (isNilpotent_pairingOf a b T)
    (isNilpotent_pairingOf a b _) h) 1
  rwa [mul_apply_eq_comp, mul_apply_eq_comp, secondQ_apply_one] at h3

/-- Phases `p` of the modes act on the pairing states by `T_{ij} ↦ p_{a_i} T_{ij} p_{b_j}`. Source:
arXiv:1507.08837, lines 366–435. -/
theorem secondQ_diagonal_exp_pairingOf [DecidableEq ι] [DecidableEq κ] (p : n → ℂ)
    (T : Matrix ι κ ℂ) :
    secondQ (diagonal p) (IsNilpotent.exp (pairingOf a b T) 1) =
      IsNilpotent.exp (pairingOf a b (diagonal (p ∘ a) * T * diagonal (p ∘ b))) (1 : Fock n) := by
  rw [secondQ_exp_pairingOf (RA := diagonal (p ∘ a)) (RB := diagonal (p ∘ b)),
    Matrix.diagonal_transpose] <;> intro i <;>
    simp [Matrix.diagonal_apply, ite_smul]

end Families

/-! ### The rotation of the modes at a vertex -/

/-- The mode to which the rotation carries a mode: `l_± ↦ u_∓`, `r_∓ ↦ d_±`, `u_∓ ↦ r_∓`,
`d_± ↦ l_±`, `ψ ↦ ψ`. Source: arXiv:1507.08837, `virtrot` (lines 465–477). -/
def rotMode : Mode (Fin 2) (Fin 2) → Mode (Fin 2) (Fin 2)
  | .psi => .psi
  | .inc 0 σ => .out 1 (-σ)
  | .out 0 σ => .inc 1 (-σ)
  | .out 1 σ => .out 0 σ
  | .inc 1 σ => .inc 0 σ

/-- The phase that a mode acquires under the rotation: `η_u, η_d, η_r, η_l` for the modes of the
legs `l, r, u, d`, and `η_p` for the matter mode. Source: arXiv:1507.08837, `virtrot`
(lines 465–477). -/
def rotPhase (ηp ηl ηr ηu ηd : ℂ) : Mode (Fin 2) (Fin 2) → ℂ
  | .psi => ηp
  | .inc 0 _ => ηu
  | .out 0 _ => ηd
  | .out 1 _ => ηr
  | .inc 1 _ => ηl

/-- **The rotation of the modes at a vertex**, `c†_x ↦ η(x) c†_{rot(x)}`, as a matrix. Source:
arXiv:1507.08837, `virtrot` (lines 465–477). -/
def rotation (ηp ηl ηr ηu ηd : ℂ) :
    Matrix (Mode (Fin 2) (Fin 2)) (Mode (Fin 2) (Fin 2)) ℂ :=
  Matrix.of fun y x ↦ if y = rotMode x then rotPhase ηp ηl ηr ηu ηd x else 0

/-- **The matrix `R_A`** of the rotation on the five modes `ψ, l₊, r₋, u₋, d₊`. Source:
arXiv:1507.08837, lines 546–554. -/
def rotA (ηp ηl ηr ηu ηd : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![ηp, 0, 0, 0, 0;
     0, 0, 0, ηu, 0;
     0, 0, 0, 0, ηd;
     0, 0, ηr, 0, 0;
     0, ηl, 0, 0, 0]

/-- **The matrix `R_B`** of the rotation on the four modes `l₋, r₊, u₊, d₋`. Source:
arXiv:1507.08837, lines 556–563. -/
def rotB (ηl ηr ηu ηd : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, ηu, 0;
     0, 0, 0, ηd;
     0, ηr, 0, 0;
     ηl, 0, 0, 0]

/-- **The matrix `T_η`** with the five parameters `t, x, y, z, w`. Source: arXiv:1507.08837,
`rotinvt` (lines 573–582). -/
def rotForm (ηp ηr ηu t x y z w : ℂ) : Matrix (Fin 5) (Fin 4) ℂ :=
  !![t, -(ηr * ηu * (ηp ^ 2)⁻¹) * t, -(ηu * (ηp ^ 3)⁻¹) * t, -(ηr * ηp⁻¹) * t;
     x, y, z, w;
     -y, ηr ^ 2 * ηu ^ 2 * x, -ηu ^ 2 * w, ηr ^ 2 * z;
     -(ηr⁻¹ * ηu) * w, ηr * ηu * z, ηu ^ 2 * x, y;
     -(ηu⁻¹ * ηr) * z, -(ηr * ηu) * w, -y, ηr ^ 2 * x]

/-- **The rotation acts on the fiducial states by `T ↦ R_Aᵀ T R_B`**, on even (`s = 1`) and odd
(`s = -1`) vertices. Source: arXiv:1507.08837, lines 536–569. -/
theorem secondQ_rotation_fiducial (s : ℤˣ) (ηp ηl ηr ηu ηd : ℂ) (T : Matrix (Fin 5) (Fin 4) ℂ) :
    secondQ (rotation ηp ηl ηr ηu ηd)
        (IsNilpotent.exp (pairingOf (sameModes s) (oppModes s) T) 1) =
      IsNilpotent.exp (pairingOf (sameModes s) (oppModes s)
        ((rotA ηp ηl ηr ηu ηd)ᵀ * T * rotB ηl ηr ηu ηd)) 1 := by
  have h : ∀ x, ∑ y, rotation ηp ηl ηr ηu ηd y x • cdag y =
      rotPhase ηp ηl ηr ηu ηd x • cdag (rotMode x) := fun x ↦ by
    simp [rotation, ite_smul]
  refine secondQ_exp_pairingOf (fun i ↦ ?_) (fun i ↦ ?_) T <;> rw [h] <;> fin_cases i <;>
    simp [sameModes, oppModes, rotMode, rotPhase, rotA, rotB, Fin.sum_univ_succ]

/-- The entries of `R_Aᵀ T R_B`. -/
theorem rotA_mul_mul_rotB (ηp ηl ηr ηu ηd : ℂ) (T : Matrix (Fin 5) (Fin 4) ℂ) :
    (rotA ηp ηl ηr ηu ηd)ᵀ * T * rotB ηl ηr ηu ηd =
      !![ηp * ηl * T 0 3, ηp * ηr * T 0 2, ηp * ηu * T 0 0, ηp * ηd * T 0 1;
         ηl * ηl * T 4 3, ηl * ηr * T 4 2, ηl * ηu * T 4 0, ηl * ηd * T 4 1;
         ηr * ηl * T 3 3, ηr * ηr * T 3 2, ηr * ηu * T 3 0, ηr * ηd * T 3 1;
         ηu * ηl * T 1 3, ηu * ηr * T 1 2, ηu * ηu * T 1 0, ηu * ηd * T 1 1;
         ηd * ηl * T 2 3, ηd * ηr * T 2 2, ηd * ηu * T 2 0, ηd * ηd * T 2 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, rotA, rotB, Fin.sum_univ_succ] <;> ring

/-- **The solutions of `T = R_Aᵀ T R_B`** are the matrices `T_η`, where the first row vanishes
unless `η_p⁴ = -1`. Source: arXiv:1507.08837, `rotcond` and `rotinvt` (lines 565–582). -/
theorem rot_eq_iff {ηp ηl ηr ηu ηd : ℂ} (hp : ηp ≠ 0) (hud : ηu * ηd = 1) (hrl : ηr * ηl = -1)
    (T : Matrix (Fin 5) (Fin 4) ℂ) :
    T = (rotA ηp ηl ηr ηu ηd)ᵀ * T * rotB ηl ηr ηu ηd ↔
      ∃ t x y z w, T = rotForm ηp ηr ηu t x y z w ∧ (ηp ^ 4 ≠ -1 → t = 0) := by
  have hu : ηu ≠ 0 := left_ne_zero_of_mul_eq_one hud
  have hr : ηr ≠ 0 := fun h ↦ by simp [h] at hrl
  obtain rfl : ηd = ηu⁻¹ := (eq_inv_of_mul_eq_one_right hud)
  obtain rfl : ηl = -ηr⁻¹ := by
    field_simp
    linear_combination hrl
  rw [rotA_mul_mul_rotB]
  constructor
  · intro h
    have e := fun i j ↦ congrFun (congrFun h i) j
    have e00 := e 0 0
    have e01 := e 0 1
    have e02 := e 0 2
    have e03 := e 0 3
    have e20 := e 2 0
    have e21 := e 2 1
    have e22 := e 2 2
    have e23 := e 2 3
    have e30 := e 3 0
    have e31 := e 3 1
    have e32 := e 3 2
    have e33 := e 3 3
    have e40 := e 4 0
    have e41 := e 4 1
    have e42 := e 4 2
    have e43 := e 4 3
    clear e h
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val] at *
    have f32 : T 3 2 = ηu ^ 2 * T 1 0 := by rw [e32]; ring
    have f21 : T 2 1 = ηr ^ 2 * ηu ^ 2 * T 1 0 := by rw [e21, f32]; ring
    have f43 : T 4 3 = ηr ^ 2 * T 1 0 := by rw [e43, f21]; field_simp
    have f33 : T 3 3 = T 1 1 := by rw [e33]; field_simp
    have f20 : T 2 0 = -T 1 1 := by rw [e20, f33]; field_simp
    have f42 : T 4 2 = -T 1 1 := by rw [e42, f20]; field_simp
    have f31 : T 3 1 = ηr * ηu * T 1 2 := by rw [e31]; ring
    have f23 : T 2 3 = ηr ^ 2 * T 1 2 := by rw [e23, f31]; field_simp
    have f40 : T 4 0 = -(ηu⁻¹ * ηr) * T 1 2 := by rw [e40, f23]; field_simp
    have f30 : T 3 0 = -(ηr⁻¹ * ηu) * T 1 3 := by rw [e30]; ring
    have f22 : T 2 2 = -ηu ^ 2 * T 1 3 := by rw [e22, f30]; field_simp
    have f41 : T 4 1 = -(ηr * ηu) * T 1 3 := by rw [e41, f22]; field_simp
    have f02 : T 0 2 = ηp * ηu * T 0 0 := e02
    have f01 : T 0 1 = ηp ^ 2 * ηr * ηu * T 0 0 := by rw [e01, f02]; ring
    have f03 : T 0 3 = ηp ^ 3 * ηr * T 0 0 := by rw [e03, f01]; field_simp
    have f00 : (ηp ^ 4 + 1) * T 0 0 = 0 := by
      have h1 : T 0 0 = -ηp ^ 4 * T 0 0 := by
        conv_lhs => rw [e00, f03]
        field_simp
      linear_combination h1
    have hp4 : ηp ^ 4 = -1 ∨ T 0 0 = 0 := by
      rcases mul_eq_zero.mp f00 with h | h
      · exact .inl (eq_neg_of_add_eq_zero_left h)
      · exact .inr h
    refine ⟨T 0 0, T 1 0, T 1 1, T 1 2, T 1 3, ?_, fun h ↦ hp4.resolve_left h⟩
    have g1 : T 0 1 = -(ηr * ηu * (ηp ^ 2)⁻¹) * T 0 0 := by
      rcases hp4 with h | h
      · rw [f01]
        field_simp
        linear_combination (T 0 0) * h
      · rw [f01, h]
        simp
    have g2 : T 0 2 = -(ηu * (ηp ^ 3)⁻¹) * T 0 0 := by
      rcases hp4 with h | h
      · rw [f02]
        field_simp
        linear_combination (T 0 0) * h
      · rw [f02, h]
        simp
    have g3 : T 0 3 = -(ηr * ηp⁻¹) * T 0 0 := by
      rcases hp4 with h | h
      · rw [f03]
        field_simp
        linear_combination (T 0 0) * h
      · rw [f03, h]
        simp
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | assumption
  · rintro ⟨t, x, y, z, w, rfl, ht⟩
    have hp4 : ηp ^ 4 = -1 ∨ t = 0 := by
      by_cases h : ηp ^ 4 = -1
      · exact .inl h
      · exact .inr (ht h)
    ext i j
    rcases hp4 with h | rfl <;> fin_cases i <;> fin_cases j <;> simp [rotForm] <;> field_simp
    all_goals first | exact .inl trivial | linear_combination t * h | linear_combination -t * h

/-- **The rotation-invariant fiducial states**: the fiducial state with the matrix `T` is fixed by
the rotation of the modes, `U_p U_R A U_R† U_p† = A`, if and only if `T = T_η`, with the first row
zero unless `η_p⁴ = -1`. Source: arXiv:1507.08837, `rotcond` and `rotinvt` (lines 565–582). -/
theorem rotation_fiducial_iff (s : ℤˣ) {ηp ηl ηr ηu ηd : ℂ} (hp : ηp ≠ 0) (hud : ηu * ηd = 1)
    (hrl : ηr * ηl = -1) (T : Matrix (Fin 5) (Fin 4) ℂ) :
    secondQ (rotation ηp ηl ηr ηu ηd)
        (IsNilpotent.exp (pairingOf (sameModes s) (oppModes s) T) 1) =
        IsNilpotent.exp (pairingOf (sameModes s) (oppModes s) T) 1 ↔
      ∃ t x y z w, T = rotForm ηp ηr ηu t x y z w ∧ (ηp ^ 4 ≠ -1 → t = 0) := by
  rw [secondQ_rotation_fiducial, ← rot_eq_iff hp hud hrl]
  exact ⟨fun h ↦ (exp_pairingOf_one_injective (bijective_modes s).1 h).symm, fun h ↦ by rw [← h]⟩

/-- **The parametrization of Statement `lemma:rot`**, the case `η_u = η_r = 1` of `T_η`. Source:
arXiv:1507.08837, Statement `lemma:rot` (lines 498–510). -/
theorem rotForm_one_one (ηp t x y z w : ℂ) :
    rotForm ηp 1 1 t x y z w =
      !![t, -(ηp ^ 2)⁻¹ * t, -(ηp ^ 3)⁻¹ * t, -ηp⁻¹ * t;
         x, y, z, w;
         -y, x, -w, z;
         -w, z, x, y;
         -z, -w, -y, x] := by
  simp [rotForm]

/-- **The fiducial states of Statement `lemma:rot` are rotation invariant**: for `η_p⁴ = -1`, such
as `η_p = e^{iπ/4}`, and `η_u = η_r = η_d = 1`, `η_l = -1`, the fiducial states fixed by the
rotation are those with the matrix of the Statement. Source: arXiv:1507.08837, Statement `lemma:rot`
(lines 498–510). -/
theorem rotation_one_fiducial_iff (s : ℤˣ) {ηp : ℂ} (hp : ηp ^ 4 = -1)
    (T : Matrix (Fin 5) (Fin 4) ℂ) :
    secondQ (rotation ηp (-1) 1 1 1)
        (IsNilpotent.exp (pairingOf (sameModes s) (oppModes s) T) 1) =
        IsNilpotent.exp (pairingOf (sameModes s) (oppModes s) T) 1 ↔
      ∃ t x y z w : ℂ, T =
        !![t, -(ηp ^ 2)⁻¹ * t, -(ηp ^ 3)⁻¹ * t, -ηp⁻¹ * t;
           x, y, z, w;
           -y, x, -w, z;
           -w, z, x, y;
           -z, -w, -y, x] := by
  have h0 : ηp ≠ 0 := fun h ↦ by simp [h] at hp
  rw [rotation_fiducial_iff s h0 (by norm_num) (by norm_num)]
  simp only [rotForm_one_one, hp, ne_eq, not_true_eq_false, false_implies, and_true]

/-! ### The virtual phases -/

/-- The phases of the virtual symmetry `S = diag(√(η_rη_u), 1/√(η_rη_u), √(η_r/η_u), √(η_u/η_r))`,
with `α² = η_r` and `β² = η_u`. Source: arXiv:1507.08837, lines 586–596. -/
def virtualPhase (α β : ℂ) : Fin 4 → ℂ :=
  ![α * β, (α * β)⁻¹, α * β⁻¹, β * α⁻¹]

/-- **The phases `η_r, η_u` are absorbed by a virtual symmetry**: `(1 ⊕ S) T_η S` is the matrix of
Statement `lemma:rot` with the parameters `√(η_rη_u) t`, `η_rη_u x`, `y`, `η_r z`, `η_u w`. Source:
arXiv:1507.08837, `sqrtphase` (lines 597–608). -/
theorem virtualPhase_mul_rotForm {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) (ηp t x y z w : ℂ) :
    diagonal ![1, α * β, (α * β)⁻¹, α * β⁻¹, β * α⁻¹] *
        rotForm ηp (α ^ 2) (β ^ 2) t x y z w * diagonal (virtualPhase α β) =
      rotForm ηp 1 1 (α * β * t) (α ^ 2 * β ^ 2 * x) y (α ^ 2 * z) (β ^ 2 * w) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [rotForm, virtualPhase] <;> field_simp

/-! ### Translations -/

/-- **The matrix `T(t, y, z)` of the final parametrization.** Source: arXiv:1507.08837, `Tmatrix`
(lines 642–653). -/
def translationForm (ηp t y z : ℂ) : Matrix (Fin 5) (Fin 4) ℂ :=
  !![t, ηp ^ 2 * t, ηp * t, ηp ^ 3 * t;
     0, y, z / (√2 : ℝ), z / (√2 : ℝ);
     -y, 0, -z / (√2 : ℝ), z / (√2 : ℝ);
     -z / (√2 : ℝ), z / (√2 : ℝ), 0, y;
     -z / (√2 : ℝ), -z / (√2 : ℝ), -y, 0]

/-- **The final parametrization**: for `η_p⁴ = -1`, the matrices `T` of Statement `lemma:rot` whose
virtual block `τ` is antisymmetric, the condition `eqtau` for invariance under a translation by one
site combined with the exchange of the positive and negative virtual modes, are the matrices
`T(t, y, z)`. Source: arXiv:1507.08837, `eqtau` and `Tmatrix` (lines 637–654). -/
theorem rotForm_and_antisymm_iff {ηp : ℂ} (hp : ηp ^ 4 = -1) (T : Matrix (Fin 5) (Fin 4) ℂ) :
    ((∃ t x y z w, T = rotForm ηp 1 1 t x y z w) ∧
        ∀ i j : Fin 4, T i.succ j = -T j.succ i) ↔
      ∃ t y z, T = translationForm ηp t y z := by
  have h0 : ηp ≠ 0 := fun h ↦ by simp [h] at hp
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  have i1 : -(ηp ^ 2)⁻¹ = ηp ^ 2 := by
    field_simp
    linear_combination -hp
  have i2 : -(ηp ^ 3)⁻¹ = ηp := by
    field_simp
    linear_combination -hp
  have i3 : -ηp⁻¹ = ηp ^ 3 := by
    field_simp
    linear_combination -hp
  constructor
  · rintro ⟨⟨t, x, y, z, w, rfl⟩, h⟩
    have e1 := h 0 0
    have e2 := h 0 2
    rw [rotForm_one_one] at e1 e2 ⊢
    have hx : x = 0 := self_eq_neg.mp e1
    have hz : w = z := by
      have e3 : z = - -w := e2
      rw [e3, neg_neg]
    refine ⟨t, y, (√2 : ℝ) * z, ?_⟩
    rw [i1, i2, i3, hx, hz, translationForm, neg_div, mul_div_cancel_left₀ _ h2]
  · rintro ⟨t, y, z, rfl⟩
    refine ⟨⟨t, 0, y, z / (√2 : ℝ), z / (√2 : ℝ), ?_⟩, ?_⟩
    · rw [rotForm_one_one, i1, i2, i3, translationForm]
      simp only [neg_div]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [translationForm, neg_div]

end U1

end FermionicPEPS

end LGT
