/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLinkSU2.SymmetricFamily
import LGTLean.Realization.SU2Generators

/-!
# The commutators of the link operators of the symmetric family

Let `U_{mm'}` be the link operators of the symmetric family
(`LGT.QuantumLinkSU2.symmetricCoupling`). This file computes their commutators from the
Clebsch–Gordan intertwiners: with `M` and `M'` explicit traceless `2 × 2` matrices,

`n (n + 3) [U_{mm'}, U_{kk'}] = 2 ε_{m'k'} L(M) - 2 ε_{mk} R(M')`

(`LGT.QuantumLinkSU2.commutator_symmetricCoupling_U`), where `L` and `R` are the left and right
generators on the spins `2j ≤ n`. In the Kogut–Susskind theory the two contributions, through the
spins `j + 1/2` and `j - 1/2`, cancel; here they are weighted with
`1 - 2j(2j+3)/(n(n+3))` and `1 - (2j-1)(2j+2)/(n(n+3))`, whose difference is
`-2 (2j+1) / (n (n+3))`.
-/

open MvPolynomial LGT.SU2Irreps
open scoped Matrix

noncomputable section

namespace LGT.QuantumLinkSU2

/-! ### One block -/

section Block

variable {J : ℕ}

theorem mat_phiMap_up (l : ℕ) (m : Fin 2) :
    mat (l + 1) l (phiMap m) = mat (l + 1) l (LinearMap.mulLeft ℂ (linX eps m)) := by
  rw [phiMap_eq, mat_add, mat_eq_zero_of_mapsDeg (mapsDeg_pderiv m l) (by omega), zero_add]

theorem mat_phiMap_down (l : ℕ) (m : Fin 2) :
    mat l (l + 1) (phiMap m) = mat l (l + 1) (pderiv m).toLinearMap := by
  rw [phiMap_eq, mat_add,
    mat_eq_zero_of_mapsDeg (mapsDeg_mulLeft (isHomogeneous_linX eps m) (l + 1)) (by omega),
    add_zero]

theorem mat_psiMap_up (l : ℕ) (m : Fin 2) :
    mat (l + 1) l (psiMap m) = mat (l + 1) l (LinearMap.mulLeft ℂ (X m)) := by
  rw [psiMap_eq, mat_add, mat_eq_zero_of_mapsDeg (mapsDeg_epsD m l) (by omega), add_zero]

theorem mat_psiMap_down (l : ℕ) (m : Fin 2) :
    mat l (l + 1) (psiMap m) = mat l (l + 1) (epsD m) := by
  rw [psiMap_eq, mat_add,
    mat_eq_zero_of_mapsDeg (mapsDeg_mulLeft (isHomogeneous_X' m) (l + 1)) (by omega), zero_add]

/-- The matrix of the left generator in the commutator of `U_{m·}` and `U_{k·}`. -/
def leftMatrix (k m : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j i ↦ (1 / 2 : ℂ) * (eps k j * (if i = m then 1 else 0) +
    eps m j * (if i = k then 1 else 0))

/-- The matrix of the right generator in the commutator of `U_{·m'}` and `U_{·k'}`. -/
def rightMatrix (m' k' : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j i ↦ (1 / 2 : ℂ) * ((if j = m' then 1 else 0) * eps k' i +
    (if j = k' then 1 else 0) * eps m' i)

/-- Unfolds the maps on polynomials in two variables. -/
local macro "poly" : tactic => `(tactic|
  simp [dsubst_apply, leftMatrix, rightMatrix, epsD_apply, linX, Fin.sum_univ_two,
    eps_apply_zero_zero, eps_apply_zero_one, eps_apply_one_zero, eps_apply_one_one,
    smul_eq_C_mul, pderiv_X, Derivation.leibniz, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff])

private theorem two_halves : (C (2⁻¹ : ℂ) : Poly) + C (2⁻¹ : ℂ) = 1 := by
  rw [← C_add]; norm_num

private theorem C_half_mul (J : ℕ) : (C ((J : ℂ) / 2) : Poly) = C (2⁻¹ : ℂ) * (J : Poly) := by
  rw [div_eq_inv_mul, C_mul, map_natCast]

/-- `(εx)_k ∂_m` is a generator plus a scalar. -/
theorem linX_pderiv_eq {p : Poly} (hp : p.IsHomogeneous J) (k m : Fin 2) :
    linX eps k * pderiv m p =
      dsubst (leftMatrix k m)ᵀ p - (eps m k * ((J : ℂ) / 2)) • p := by
  have h := euler hp
  have hh := two_halves
  fin_cases k <;> fin_cases m <;> poly
  · linear_combination (-(X 1 * pderiv 0 p)) * hh
  · rw [C_half_mul]
    linear_combination C 2⁻¹ * h - X 1 * pderiv 1 p * hh
  · rw [C_half_mul]
    linear_combination -C 2⁻¹ * h + X 0 * pderiv 0 p * hh
  · linear_combination X 0 * pderiv 1 p * hh

/-- `x_{m'} (ε∂)_{k'}` is a generator plus a scalar. -/
theorem X_epsD_eq {p : Poly} (hp : p.IsHomogeneous J) (m' k' : Fin 2) :
    X m' * epsD k' p = dsubst (rightMatrix m' k')ᵀ p - (eps m' k' * ((J : ℂ) / 2)) • p := by
  have h := euler hp
  have hh := two_halves
  fin_cases m' <;> fin_cases k' <;> poly
  · linear_combination (-(X 0 * pderiv 1 p)) * hh
  · rw [C_half_mul]
    linear_combination -C 2⁻¹ * h + X 0 * pderiv 0 p * hh
  · rw [C_half_mul]
    linear_combination C 2⁻¹ * h - X 1 * pderiv 1 p * hh
  · linear_combination X 1 * pderiv 0 p * hh

/-- A map that is a generator plus a scalar on the polynomials of degree `J`. -/
private theorem mat_eq_drep_add {T : Poly →ₗ[ℂ] Poly} {M : Matrix (Fin 2) (Fin 2) ℂ} {c : ℂ}
    (h : ∀ p : Poly, p.IsHomogeneous J → T p = dsubst Mᵀ p + c • p) :
    mat J J T = drep J M + c • 1 := by
  rw [mat_congr (L' := (dsubst Mᵀ).toLinearMap + c • LinearMap.id) fun p hp ↦ by
    simpa using h p hp, mat_add, mat_smul, mat_id, drep]

theorem left_up (k m : Fin 2) : mat J (J + 1) (phiMap k) * mat (J + 1) J (phiMap m) =
    drep J (leftMatrix k m) + (eps m k * ((J : ℂ) / 2 + 1)) • 1 := by
  rw [mat_phiMap_up, mat_phiMap_down, ← mat_comp (mapsDeg_mulLeft (isHomogeneous_linX eps m) J)]
  refine mat_eq_drep_add fun p hp ↦ ?_
  have h1 := pderiv_linX_sub hp m k
  have h2 := linX_pderiv_eq hp k m
  change pderiv k (linX eps m * p) = _
  rw [sub_eq_iff_eq_add.1 h1, h2]
  module

theorem left_down (l : ℕ) (k m : Fin 2) :
    mat (l + 1) l (phiMap k) * mat l (l + 1) (phiMap m) =
      drep (l + 1) (leftMatrix k m) + (-(eps m k * (((l + 1 : ℕ) : ℂ) / 2))) • 1 := by
  rw [mat_phiMap_up, mat_phiMap_down, ← mat_comp (l := l) (mapsDeg_pderiv m (l + 1))]
  refine mat_eq_drep_add fun p hp ↦ ?_
  change linX eps k * pderiv m p = _
  rw [linX_pderiv_eq hp k m]
  module

theorem right_up (m' k' : Fin 2) : mat J (J + 1) (psiMap m') * mat (J + 1) J (psiMap k') =
    drep J (rightMatrix m' k') + (eps m' k' * ((J : ℂ) / 2 + 1)) • 1 := by
  rw [mat_psiMap_up, mat_psiMap_down, ← mat_comp (mapsDeg_mulLeft (isHomogeneous_X' k') J)]
  refine mat_eq_drep_add fun p hp ↦ ?_
  have h1 := epsD_X_sub hp m' k'
  have h2 := X_epsD_eq hp m' k'
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [sub_eq_iff_eq_add.1 h1, h2]
  module

theorem right_down (l : ℕ) (m' k' : Fin 2) :
    mat (l + 1) l (psiMap m') * mat l (l + 1) (psiMap k') =
      drep (l + 1) (rightMatrix m' k') + (-(eps m' k' * (((l + 1 : ℕ) : ℂ) / 2))) • 1 := by
  rw [mat_psiMap_up, mat_psiMap_down, ← mat_comp (l := l) (mapsDeg_epsD k' (l + 1))]
  refine mat_eq_drep_add fun p hp ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [X_epsD_eq hp m' k']
  module

/-- Two steps in the same direction commute. -/
theorem left_up_up (l : ℕ) (k m : Fin 2) :
    mat (l + 2) (l + 1) (phiMap k) * mat (l + 1) l (phiMap m) =
      mat (l + 2) (l + 1) (phiMap m) * mat (l + 1) l (phiMap k) := by
  rw [mat_phiMap_up, mat_phiMap_up, mat_phiMap_up, mat_phiMap_up,
    ← mat_comp (mapsDeg_mulLeft (isHomogeneous_linX eps m) l),
    ← mat_comp (mapsDeg_mulLeft (isHomogeneous_linX eps k) l)]
  refine congrArg (mat _ _) (LinearMap.ext fun p ↦ ?_)
  change linX eps k * (linX eps m * p) = linX eps m * (linX eps k * p)
  ring

theorem right_up_up (l : ℕ) (k m : Fin 2) :
    mat (l + 2) (l + 1) (psiMap k) * mat (l + 1) l (psiMap m) =
      mat (l + 2) (l + 1) (psiMap m) * mat (l + 1) l (psiMap k) := by
  rw [mat_psiMap_up, mat_psiMap_up, mat_psiMap_up, mat_psiMap_up,
    ← mat_comp (mapsDeg_mulLeft (isHomogeneous_X' m) l),
    ← mat_comp (mapsDeg_mulLeft (isHomogeneous_X' k) l)]
  refine congrArg (mat _ _) (LinearMap.ext fun p ↦ ?_)
  change X k * (X m * p) = X m * (X k * p)
  ring

theorem left_down_down (l : ℕ) (k m : Fin 2) :
    mat l (l + 1) (phiMap k) * mat (l + 1) (l + 2) (phiMap m) =
      mat l (l + 1) (phiMap m) * mat (l + 1) (l + 2) (phiMap k) := by
  rw [mat_phiMap_down, mat_phiMap_down, mat_phiMap_down, mat_phiMap_down,
    ← mat_comp (l := l + 1) (mapsDeg_pderiv m (l + 1 + 1)),
    ← mat_comp (l := l + 1) (mapsDeg_pderiv k (l + 1 + 1))]
  refine congrArg (mat _ _) (LinearMap.ext fun p ↦ ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  exact pderiv_comm k m p

theorem right_down_down (l : ℕ) (k m : Fin 2) :
    mat l (l + 1) (psiMap k) * mat (l + 1) (l + 2) (psiMap m) =
      mat l (l + 1) (psiMap m) * mat (l + 1) (l + 2) (psiMap k) := by
  rw [mat_psiMap_down, mat_psiMap_down, mat_psiMap_down, mat_psiMap_down,
    ← mat_comp (l := l + 1) (mapsDeg_epsD m (l + 1 + 1)),
    ← mat_comp (l := l + 1) (mapsDeg_epsD k (l + 1 + 1))]
  refine congrArg (mat _ _) (LinearMap.ext fun p ↦ ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  simp only [epsD_apply, Fin.sum_univ_two, map_add, Derivation.map_smul, smul_smul,
    pderiv_comm 1 0 p]
  module

theorem leftMatrix_comm (k m : Fin 2) : leftMatrix k m = leftMatrix m k := by
  ext i j; simp [leftMatrix, add_comm]

theorem rightMatrix_comm (k m : Fin 2) : rightMatrix k m = rightMatrix m k := by
  ext i j; simp [rightMatrix, add_comm]

theorem eps_swap (k m : Fin 2) : eps k m = -eps m k := by
  fin_cases k <;> fin_cases m <;> simp [eps_apply_zero_zero, eps_apply_zero_one,
    eps_apply_one_zero, eps_apply_one_one]

/-- The antisymmetric part of a product of a left and a right factor. -/
private theorem antisymm_eq {d : ℕ} (A B Y : Matrix (Fin d) (Fin d) ℂ) (a b : ℂ) :
    (A + a • 1)ᵀ * Y * (B + b • 1)ᵀ - (A + (-a) • 1)ᵀ * Y * (B + (-b) • 1)ᵀ =
      (2 * a) • (Y * Bᵀ) + (2 * b) • (Aᵀ * Y) := by
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  module

end Block

/-! ### The operators -/

section Operators

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1)

/-- The left generator of the matrix `M` on the spins `2j ≤ n`. -/
def leftOp (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :=
  RepBasis.leftGen fun J ↦ if J ≤ n then drep J M else 0

/-- The right generator of the matrix `M` on the spins `2j ≤ n`. -/
def rightOp (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :=
  RepBasis.rightGen fun J ↦ if J ≤ n then drep J M else 0

/-- The part of `U_{mm'} U_{kk'}` that leads from the block `J` through `K` to `L`. -/
private def term (n : ℕ) (m m' k k' : Fin 2) (J K L : ℕ)
    (Y : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
  ((linkWeight n (min J K) * linkWeight n (min K L) : ℝ) * (weight J K * weight K L) : ℂ) •
    ((mat J K (phiMap k) * mat K L (phiMap m))ᵀ * Y * (mat L K (psiMap m') * mat K J (psiMap k'))ᵀ)

theorem symmetricCoupling_U_mul_apply (n : ℕ) (m m' k k' : Fin 2) (J L : ℕ)
    (Y : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) :
    ((symmetricCoupling hD n).U m m' * (symmetricCoupling hD n).U k k') (DFinsupp.single J Y) L =
      ∑ K ∈ ({J - 1, J + 1} : Finset ℕ), if L ∈ ({K - 1, K + 1} : Finset ℕ) then
        term n m m' k k' J K L Y else 0 := by
  rw [RepBasis.Coupling.U, RepBasis.Coupling.U, RepBasis.blockOp_mul_blockOp_single_apply]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  refine if_congr Iff.rfl ?_ rfl
  simp only [symmetricCoupling, RepBasis.Coupling.restrict, ite_true, normCoupling_φ,
    normCoupling_ψ, term, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.mul_assoc]
  congr 1
  push_cast; ring

/-- The commutator on one block, up to a factor. -/
private def bracket (m m' k k' : Fin 2) (J : ℕ) (Y : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) :
    Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ :=
  eps m k • (Y * (drep J (rightMatrix m' k'))ᵀ) + eps m' k' • ((drep J (leftMatrix k m))ᵀ * Y)

private theorem smul_antisymm {d : ℕ} (A B Y : Matrix (Fin d) (Fin d) ℂ) {a b e e' t c r : ℂ}
    (ha : 2 * a = e * t) (hb : 2 * b = e' * t) (hr : c * t = r) :
    c • ((A + a • 1)ᵀ * Y * (B + b • 1)ᵀ) - c • ((A + (-a) • 1)ᵀ * Y * (B + (-b) • 1)ᵀ) =
      r • (e • (Y * Bᵀ) + e' • (Aᵀ * Y)) := by
  rw [← smul_sub, antisymm_eq, ha, hb, ← hr]
  module

private theorem term_up (n : ℕ) (m m' k k' : Fin 2) (J : ℕ)
    (Y : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) :
    term n m m' k k' J (J + 1) J Y - term n k k' m m' J (J + 1) J Y =
      ((linkWeight n J ^ 2 / (J + 1) : ℝ) : ℂ) • bracket m m' k k' J Y := by
  have hw := weight_succ_mul J
  have h1 : ((J : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero J
  simp only [term, left_up, right_up, leftMatrix_comm m k, rightMatrix_comm k' m', eps_swap k m,
    eps_swap k' m', neg_mul, min_eq_left (Nat.le_succ J), min_eq_right (Nat.le_succ J)]
  refine smul_antisymm _ _ _ (t := (J : ℂ) + 2) (by ring) (by ring) ?_
  push_cast
  rw [div_eq_mul_inv, ← hw]
  ring

private theorem term_down (n : ℕ) (m m' k k' : Fin 2) (l : ℕ)
    (Y : Matrix (Fin (l + 1 + 1)) (Fin (l + 1 + 1)) ℂ) :
    term n m m' k k' (l + 1) l (l + 1) Y - term n k k' m m' (l + 1) l (l + 1) Y =
      ((-(linkWeight n l ^ 2 / (l + 2)) : ℝ) : ℂ) • bracket m m' k k' (l + 1) Y := by
  have hw := weight_succ_mul l
  have h1 : ((l : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  have h2 : ((l : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l + 1)
  have hw' : weight (l + 1) l * weight l (l + 1) * ((l : ℂ) + 1) = ((l : ℂ) + 2)⁻¹ := by
    field_simp at hw ⊢
    linear_combination hw
  simp only [term, left_down, right_down, leftMatrix_comm m k, rightMatrix_comm k' m',
    eps_swap k m, eps_swap k' m', neg_mul, min_eq_left (Nat.le_succ l),
    min_eq_right (Nat.le_succ l)]
  refine smul_antisymm _ _ _ (t := -((l : ℂ) + 1)) (by push_cast; ring) (by push_cast; ring) ?_
  push_cast
  rw [div_eq_mul_inv, ← hw']
  ring

private theorem term_up_up (n : ℕ) (m m' k k' : Fin 2) (J : ℕ)
    (Y : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) :
    term n m m' k k' J (J + 1) (J + 2) Y = term n k k' m m' J (J + 1) (J + 2) Y := by
  simp only [term]
  rw [left_down_down J k m, right_up_up J m' k']

private theorem term_down_down (n : ℕ) (m m' k k' : Fin 2) (l : ℕ)
    (Y : Matrix (Fin (l + 2 + 1)) (Fin (l + 2 + 1)) ℂ) :
    term n m m' k k' (l + 2) (l + 1) l Y = term n k k' m m' (l + 2) (l + 1) l Y := by
  simp only [term]
  rw [left_up_up l k m, right_down_down l m' k']

private theorem mat_phiMap_zero_zero (m : Fin 2) : mat 0 0 (phiMap m) = 0 :=
  mat_eq_zero_of_mapsDeg (mapsDeg_phiMap_zero m) zero_ne_one

private theorem term_zero_left (n : ℕ) (m m' k k' : Fin 2) (L : ℕ)
    (Y : Matrix (Fin 1) (Fin 1) ℂ) : term n m m' k k' 0 0 L Y = 0 := by
  simp only [term, mat_phiMap_zero_zero, Matrix.zero_mul, Matrix.transpose_zero, smul_zero]

private theorem term_zero_right (n : ℕ) (m m' k k' : Fin 2) (J : ℕ)
    (Y : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) : term n m m' k k' J 0 0 Y = 0 := by
  simp only [term, mat_phiMap_zero_zero, Matrix.mul_zero, Matrix.transpose_zero, Matrix.zero_mul,
    smul_zero]

/-- The generators vanish on the singlet. -/
private theorem bracket_zero (m m' k k' : Fin 2) (Y : Matrix (Fin 1) (Fin 1) ℂ) :
    bracket m m' k k' 0 Y = 0 := by
  have h : ∀ M, drep 0 M = 0 := fun M ↦ by
    rw [drep, mat_congr (L' := 0) fun p hp ↦ ?_, mat_zero]
    simp [dsubst_apply, pderiv_eq_zero_of_isHomogeneous_zero hp]
  simp [bracket, h]

/-- The factor of the commutator on the block `J`. -/
private def factor (n J : ℕ) : ℝ :=
  if J ≤ n then -2 / (n * (n + 3)) else 0

private theorem sq_linkWeight {n l : ℕ} (hn : 0 < n) (h : l ≤ n) :
    linkWeight n l ^ 2 = 1 - (l * (l + 3) : ℝ) / (n * (n + 3)) := by
  refine Real.sq_sqrt (sub_nonneg.2 ?_)
  rw [div_le_one (by positivity)]
  gcongr

private theorem factor_eq {n : ℕ} (hn : 0 < n) (l : ℕ) :
    linkWeight n (l + 1) ^ 2 / ((l + 1 : ℕ) + 1) + -(linkWeight n l ^ 2 / (l + 2)) =
      factor n (l + 1) := by
  rw [factor]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  split_ifs with h
  · rw [sq_linkWeight hn h, sq_linkWeight hn (by omega)]
    push_cast
    field_simp
    ring
  · rw [linkWeight_eq_zero hn (by omega), linkWeight_eq_zero hn (by omega)]
    simp

/-- **The commutator of two link operators on one block.** -/
private theorem commutator_single {n : ℕ} (hn : 0 < n) (m m' k k' : Fin 2) (J : ℕ)
    (Y : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) :
    ((symmetricCoupling hD n).U m m' * (symmetricCoupling hD n).U k k' -
      (symmetricCoupling hD n).U k k' * (symmetricCoupling hD n).U m m') (DFinsupp.single J Y) =
      DFinsupp.single J ((factor n J : ℂ) • bracket m m' k k' J Y) := by
  refine DFinsupp.ext fun L ↦ ?_
  rw [LinearMap.sub_apply, DFinsupp.sub_apply, symmetricCoupling_U_mul_apply,
    symmetricCoupling_U_mul_apply]
  rcases J with _ | l
  · rw [bracket_zero, smul_zero, DFinsupp.single_zero, DFinsupp.zero_apply]
    simp only [Nat.zero_sub, zero_add, Finset.sum_pair zero_ne_one, term_zero_left, ite_self,
      tsub_self]
    split_ifs with h
    · rw [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · have := term_up n m m' k k' 0 Y
        rw [bracket_zero, smul_zero] at this
        exact this
      · exact sub_eq_zero.2 (term_up_up n m m' k k' 0 Y)
    · simp
  · have hne : l + 1 - 1 ≠ l + 1 + 1 := by omega
    rw [Finset.sum_pair hne, Finset.sum_pair hne, add_sub_add_comm]
    simp only [Nat.add_sub_cancel]
    rcases eq_or_ne L (l + 1) with rfl | hL
    · have h1 : l + 1 ∈ ({l - 1, l + 1} : Finset ℕ) := by simp
      have h2 : l + 1 ∈ ({l + 1, l + 1 + 1 + 1} : Finset ℕ) := by simp
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h2, ite_eq_left h2, term_down, term_up,
        ← add_smul, DFinsupp.single_eq_same, ← factor_eq hn l]
      congr 1
      push_cast; ring
    · rw [DFinsupp.single_eq_of_ne hL]
      have h3 : (if L ∈ ({l - 1, l + 1} : Finset ℕ) then term n m m' k k' (l + 1) l L Y else 0) =
          if L ∈ ({l - 1, l + 1} : Finset ℕ) then term n k k' m m' (l + 1) l L Y else 0 := by
        split_ifs with h
        · rw [Finset.mem_insert, Finset.mem_singleton] at h
          obtain rfl := h.resolve_right hL
          rcases l with _ | l
          · rw [term_zero_right, term_zero_right]
          · exact term_down_down n m m' k k' l Y
        · rfl
      have h4 : (if L ∈ ({l + 1, l + 1 + 1 + 1} : Finset ℕ) then
            term n m m' k k' (l + 1) (l + 1 + 1) L Y else 0) =
          if L ∈ ({l + 1, l + 1 + 1 + 1} : Finset ℕ) then
            term n k k' m m' (l + 1) (l + 1 + 1) L Y else 0 := by
        split_ifs with h
        · rw [Finset.mem_insert, Finset.mem_singleton] at h
          obtain rfl := h.resolve_left hL
          exact term_up_up n m m' k k' (l + 1) Y
        · rfl
      rw [h3, h4, sub_self, sub_self, add_zero]

/-- **The commutators of the link operators of the symmetric family**:
`n (n + 3) [U_{mm'}, U_{kk'}] = 2 ε_{m'k'} L(M) - 2 ε_{mk} R(M')`. -/
theorem commutator_symmetricCoupling_U {n : ℕ} (hn : 0 < n) (m m' k k' : Fin 2) :
    ((n * (n + 3) : ℝ) : ℂ) • ((symmetricCoupling hD n).U m m' * (symmetricCoupling hD n).U k k' -
      (symmetricCoupling hD n).U k k' * (symmetricCoupling hD n).U m m') =
      (2 * eps m' k') • leftOp n (leftMatrix k m) -
        (2 * eps m k) • rightOp n (rightMatrix m' k') := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn3 : (n : ℂ) + 3 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 2))
  refine RepBasis.ext_single fun J Y K ↦ ?_
  rw [LinearMap.smul_apply, commutator_single hD hn, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, leftOp, rightOp, RepBasis.leftGen_single, RepBasis.rightGen_single,
    ← DFinsupp.single_smul, ← DFinsupp.single_smul, ← DFinsupp.single_smul, ← DFinsupp.single_sub]
  congr 2
  rw [factor, bracket]
  split_ifs with h
  · push_cast
    rw [smul_smul, mul_div_cancel₀ _ (mul_ne_zero hn' hn3)]
    simp only [Matrix.neg_mul]
    module
  · simp

end Operators

end LGT.QuantumLinkSU2
