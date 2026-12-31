/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Link
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Example: the `SU(2)` link truncated at `J_max = ½`

In the representation basis the link space of an `SU(2)` gauge theory has the states
`|j m n⟩`; keeping only `j = 0` and `j = ½` leaves five states: `|0⟩` and the four `|½ m n⟩`,
written here as a pair `(z, Ψ)` of a number and a `2 × 2` matrix. The left translation by `g`
acts on the first index of `Ψ` by the transpose of `D(g⁻¹)` and the right translation on the
second index by `D(g)`, with `D` the defining representation. The truncated link variable
`U^{½}_{ab}`, from the Clebsch–Gordan series, sends `|0⟩` to `|½ a b⟩ / √2` and `|½ m n⟩` to
`ε_{ma} ε_{nb} |0⟩ / √2`, with `ε` the antisymmetric matrix.

The truncated link variable is not invertible, but it keeps the transformation laws of the
untruncated one, so the truncated link is a gauge link. The construction uses only that `D`
takes values in matrices of determinant one, through `Aᵀ ε A = det A · ε`; it applies to
`SU(2)` in its defining representation and to every subgroup of `SL(2)`.

Source: Zohar and Burrello, arXiv:1409.3085v2, lines 680–748: the `SU(2)` example, the
Clebsch–Gordan coefficients (lines 714–715), the `J_max = ½` truncation with its five states and
the matrix `U^{½}` (lines 725–739), and `Tr(U^{j†} U^j) = 2j + 1 - f_j(J_max) P_{J_max}` with
`f_{½}(½) = 3/2` (`trace`, lines 720–723).

**Scope restriction (truncation):** these are statements about the truncated link, as in the
source's example. Recorded in
`docs/paper-gaps/zb14_link_truncation.tex`.

## Main definitions

* `LGT.SU2Half.U`, `LGT.SU2Half.Urev` — the truncated link variable and its adjoint.
* `LGT.SU2Half.gaugeLink` — the truncated link as a gauge link, for any `D` with values of
  determinant one; `LGT.SU2Half.su2Link` for `SU(2)`.

## Main results

* `LGT.SU2Half.trace_Urev_mul_U` — `Tr(U† U) = 2` on `|0⟩` and `½` on the states `|½ m n⟩`,
  that is `2 - (3/2) P_{½}`.
* `LGT.SU2Half.not_isInvertible` — the truncated link variable is not invertible.
* `LGT.SU2Half.finrank_space`, `LGT.SU2Half.six_mul_sum_sq` — the five states, and the number
  of states for a general cutoff.
-/

open Matrix

noncomputable section

namespace LGT

namespace SU2Half

/-- The antisymmetric matrix `ε`. -/
def ε : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- The antisymmetric tensor is unitary. -/
theorem ε_conjTranspose_mul : εᴴ * ε = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ε, Matrix.mul_apply, Fin.sum_univ_two]


theorem transpose_mul_ε_mul (A : Matrix (Fin 2) (Fin 2) ℂ) : Aᵀ * ε * A = A.det • ε := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ε, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

theorem mul_ε_mul_transpose (A : Matrix (Fin 2) (Fin 2) ℂ) : A * ε * Aᵀ = A.det • ε := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ε, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

theorem ε_mul_transpose : ε * εᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ε, Matrix.mul_apply, Fin.sum_univ_two]

/-- The five-state link space: `ℂ` for `j = 0` and `2 × 2` matrices for `j = ½`. -/
abbrev Space := ℂ × Matrix (Fin 2) (Fin 2) ℂ

/-- The truncated link space has five states. Source: arXiv:1409.3085v2, line 717, at
`J_max = ½`. -/
theorem finrank_space : Module.finrank ℂ Space = 5 := by
  simp [Module.finrank_prod, Module.finrank_matrix]

/-- The number of states of the link truncated at `J_max = n/2`: `Σ_{j ≤ J_max} (2j + 1)²`
equals `(J_max + 1)(2J_max + 1)(4J_max + 3)/3`, here multiplied by `6`. Source:
arXiv:1409.3085v2, line 717. -/
theorem six_mul_sum_sq (n : ℕ) :
    6 * ∑ k ∈ Finset.range (n + 1), (k + 1) ^ 2 = (n + 2) * (n + 1) * (2 * n + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- The normalization `1/√2` of the Clebsch–Gordan coefficients. -/
def c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem c_mul_c : c * c = 1 / 2 := by
  rw [c, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

/-- The truncated link variable `U^{½}_{ab}`: `|0⟩ ↦ |½ a b⟩/√2`, `|½ m n⟩ ↦ ε_{ma} ε_{nb} |0⟩/√2`.
Source: arXiv:1409.3085v2, lines 725–739. -/
def U (a b : Fin 2) : Module.End ℂ Space where
  toFun p := (c * (εᵀ * p.2 * ε) a b, single a b (c * p.1))
  map_add' p q := by
    refine Prod.ext ?_ ?_
    · simp [Matrix.add_mul, mul_add]
    · simp [mul_add, Matrix.single_add]
  map_smul' r p := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_snd, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
        RingHom.id_apply, Prod.smul_fst]
      ring
    · simp only [Prod.smul_fst, smul_eq_mul, RingHom.id_apply, Prod.smul_snd, Matrix.smul_single]
      ring_nf

/-- The adjoint of the truncated link variable, `(U^{½}_{ba})†`: `|½ m n⟩ ↦ δ_{mb} δ_{na} |0⟩/√2`
and `|0⟩ ↦ Σ ε_{mb} ε_{na} |½ m n⟩/√2`. -/
def Urev (a b : Fin 2) : Module.End ℂ Space where
  toFun p := (c * p.2 b a, (c * p.1) • (ε * single b a 1 * εᵀ))
  map_add' p q := by
    refine Prod.ext ?_ ?_
    · simp [mul_add]
    · simp [mul_add, add_smul]
  map_smul' r p := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_smul]
      ring_nf

@[simp]
theorem U_apply (a b : Fin 2) (p : Space) :
    U a b p = (c * (εᵀ * p.2 * ε) a b, single a b (c * p.1)) :=
  rfl

@[simp]
theorem Urev_apply (a b : Fin 2) (p : Space) :
    Urev a b p = (c * p.2 b a, (c * p.1) • (ε * single b a 1 * εᵀ)) :=
  rfl

/-- **`Tr(U† U) = 2 - (3/2) P_{½}`**: on the truncated link space, `Σ_{ab} (U†)_{ab} U_{ba}`
multiplies `|0⟩` by `2` and the states `|½ m n⟩` by `½`. Source: arXiv:1409.3085v2, `trace`,
lines 720–723, with `f_{½}(½) = 3/2`. -/
theorem trace_Urev_mul_U (p : Space) :
    (∑ a, ∑ b, Urev a b * U b a) p = ((2 : ℂ) * p.1, (1 / 2 : ℂ) • p.2) := by
  have hsum : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      ∑ a, ∑ b, M b a • single b a (1 : ℂ) = M := fun M ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
  simp only [LinearMap.sum_apply, mul_apply_eq_comp, U_apply, Urev_apply]
  refine Prod.ext ?_ ?_
  · simp only [single_apply_same, Fin.sum_univ_two, Fin.isValue, Prod.mk_add_mk]
    rw [← mul_assoc, c_mul_c]
    ring
  · simp only [Prod.snd_sum]
    have : ∑ a, ∑ b, (c * (c * (εᵀ * p.2 * ε) b a)) • (ε * single b a (1 : ℂ) * εᵀ) =
        (c * c) • (ε * (εᵀ * p.2 * ε) * εᵀ) := by
      conv_rhs => rw [← hsum (εᵀ * p.2 * ε)]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, mul_assoc]
    rw [this, c_mul_c]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ε_mul_transpose, Matrix.one_mul,
      Matrix.mul_assoc, ε_mul_transpose, Matrix.mul_one]

section Gauge

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ)

/-- Multiplication of the `j = ½` component on the left by a matrix. -/
def mulLeft (M : Matrix (Fin 2) (Fin 2) ℂ) : Module.End ℂ Space where
  toFun p := (p.1, M * p.2)
  map_add' p q := by simp [Matrix.mul_add]
  map_smul' r p := by simp

/-- Multiplication of the `j = ½` component on the right by a matrix. -/
def mulRight (M : Matrix (Fin 2) (Fin 2) ℂ) : Module.End ℂ Space where
  toFun p := (p.1, p.2 * M)
  map_add' p q := by simp [Matrix.add_mul]
  map_smul' r p := by simp

@[simp]
theorem mulLeft_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (p : Space) : mulLeft M p = (p.1, M * p.2) :=
  rfl

@[simp]
theorem mulRight_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (p : Space) :
    mulRight M p = (p.1, p.2 * M) :=
  rfl

/-- The left translations: `Ψ ↦ D(g⁻¹)ᵀ Ψ` on the `j = ½` states. -/
def leftHom : G →* Module.End ℂ Space where
  toFun g := mulLeft (D g⁻¹)ᵀ
  map_one' := by ext p <;> simp
  map_mul' g h := by
    ext p <;> simp [_root_.mul_inv_rev, Matrix.transpose_mul, Matrix.mul_assoc]

/-- The right translations: `Ψ ↦ Ψ D(g)ᵀ` on the `j = ½` states. -/
def rightHom : G →* Module.End ℂ Space where
  toFun g := mulRight (D g)ᵀ
  map_one' := by ext p <;> simp
  map_mul' g h := by
    ext p <;> simp [Matrix.transpose_mul, Matrix.mul_assoc]

@[simp]
theorem leftHom_apply (g : G) (p : Space) : leftHom D g p = (p.1, (D g⁻¹)ᵀ * p.2) :=
  rfl

@[simp]
theorem rightHom_apply (g : G) (p : Space) : rightHom D g p = (p.1, p.2 * (D g)ᵀ) :=
  rfl

omit [Group G] in
theorem sum_smul_single_left (N : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) (w : ℂ) :
    ∑ k, N a k • single k b w = Nᵀ * single a b w := by
  ext i j
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Matrix.single_apply]

omit [Group G] in
theorem sum_smul_single_right (N : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) (w : ℂ) :
    ∑ k, N k b • single a k w = single a b w * Nᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Matrix.single_apply, mul_comm]

omit [Group G] in
theorem liftMatrix_mul_apply_apply (N : Matrix (Fin 2) (Fin 2) ℂ)
    (M : Matrix (Fin 2) (Fin 2) (Module.End ℂ Space)) (a b : Fin 2) (v : Space) :
    (liftMatrix (Module.End ℂ Space) N * M) a b v = ∑ k, N a k • M k b v := by
  simp [Matrix.mul_apply, liftMatrix_apply, Module.algebraMap_end_apply]

omit [Group G] in
theorem mul_liftMatrix_apply_apply (N : Matrix (Fin 2) (Fin 2) ℂ)
    (M : Matrix (Fin 2) (Fin 2) (Module.End ℂ Space)) (a b : Fin 2) (v : Space) :
    (M * liftMatrix (Module.End ℂ Space) N) a b v = ∑ k, N k b • M a k v := by
  simp [Matrix.mul_apply, liftMatrix_apply, Module.algebraMap_end_apply]

omit [Group G] in
theorem sum_mul_mul_left (N X : Matrix (Fin 2) (Fin 2) ℂ) (r : ℂ) (a b : Fin 2) :
    ∑ k, N a k * (r * X k b) = r * (N * X) a b := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

omit [Group G] in
theorem sum_mul_mul_right (N X : Matrix (Fin 2) (Fin 2) ℂ) (r : ℂ) (a b : Fin 2) :
    ∑ k, N k b * (r * X a k) = r * (X * N) a b := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem mul_εT_mul_transpose (A : Matrix (Fin 2) (Fin 2) ℂ) : A * εᵀ * Aᵀ = A.det • εᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ε, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

variable (hD : ∀ g, (D g).det = 1)

include hD in
theorem inv_mul_εT_mul_transpose (g : G) : D g⁻¹ * εᵀ * (D g⁻¹)ᵀ = εᵀ := by
  rw [mul_εT_mul_transpose, hD, one_smul]

include hD in
theorem transpose_mul_ε_mul_self (g : G) : (D g)ᵀ * ε * D g = ε := by
  rw [transpose_mul_ε_mul, hD, one_smul]

theorem self_mul_inv (g : G) : D g * D g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

include hD in
theorem inv_transpose_mul_ε (g : G) : (D g⁻¹)ᵀ * ε = ε * D g := by
  have h := transpose_mul_ε_mul_self D hD g⁻¹
  calc (D g⁻¹)ᵀ * ε = (D g⁻¹)ᵀ * ε * (D g⁻¹ * D g) := by rw [map_mul_eq_one D (inv_mul_cancel _),
    Matrix.mul_one]
    _ = ε * D g := by rw [← Matrix.mul_assoc, h]

include hD in
theorem inv_mul_εT (g : G) : D g⁻¹ * εᵀ = εᵀ * (D g)ᵀ := by
  have h := inv_mul_εT_mul_transpose D hD g
  calc D g⁻¹ * εᵀ = D g⁻¹ * εᵀ * ((D g⁻¹)ᵀ * (D g)ᵀ) := by
        rw [← Matrix.transpose_mul, self_mul_inv, Matrix.transpose_one, Matrix.mul_one]
    _ = εᵀ * (D g)ᵀ := by rw [← Matrix.mul_assoc, h]

include hD in
/-- **The truncated link is a gauge link**: the truncated link variable keeps the four
transformation laws of the untruncated one. Source: arXiv:1409.3085v2, lines 569–571, and lines
725–739 for the example. -/
def gaugeLink : GaugeLink D (Module.End ℂ Space) where
  left := (leftHom D).toHomUnits
  right := (rightHom D).toHomUnits
  left_right_commute g h := by
    refine Units.ext (LinearMap.ext fun p ↦ ?_)
    simp [Matrix.mul_assoc]
  U := Matrix.of U
  Urev := Matrix.of Urev
  left_U g := by
    ext a b : 1
    rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply]
    refine conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) (LinearMap.ext fun p ↦ ?_)
    simp only [mul_apply_eq_comp, liftMatrix_mul_apply_apply, MonoidHom.coe_toHomUnits,
      Matrix.of_apply, U_apply, leftHom_apply]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, sum_mul_mul_left]
      simp only [← Matrix.mul_assoc, inv_mul_εT_mul_transpose D hD]
    · simp only [Prod.snd_sum, Prod.smul_snd, Matrix.smul_single, smul_eq_mul]
      rw [← sum_smul_single_left]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.smul_single, smul_eq_mul]
  right_U g := by
    ext a b : 1
    rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply]
    refine conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) (LinearMap.ext fun p ↦ ?_)
    simp only [mul_apply_eq_comp, mul_liftMatrix_apply_apply, MonoidHom.coe_toHomUnits,
      Matrix.of_apply, U_apply, rightHom_apply]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, sum_mul_mul_right]
      have h : (D g)ᵀ * (ε * D g) = ε := by
        rw [← Matrix.mul_assoc, transpose_mul_ε_mul_self D hD]
      simp only [Matrix.mul_assoc, h]
    · simp only [Prod.snd_sum, Prod.smul_snd]
      rw [← sum_smul_single_right]
  left_Urev g := by
    ext a b : 1
    rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply]
    refine conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) (LinearMap.ext fun p ↦ ?_)
    simp only [mul_apply_eq_comp, mul_liftMatrix_apply_apply, MonoidHom.coe_toHomUnits,
      Matrix.of_apply, Urev_apply, leftHom_apply]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul]
      have h := sum_mul_mul_left (D g)ᵀ ((D g⁻¹)ᵀ * p.2) c b a
      simp only [Matrix.transpose_apply] at h
      rw [h, ← Matrix.mul_assoc, ← Matrix.transpose_mul, map_mul_eq_one D (inv_mul_cancel _),
        Matrix.transpose_one,
        Matrix.one_mul]
    · simp only [Prod.snd_sum, Prod.smul_snd, smul_smul]
      have hs : ∑ x, (D g x b * (c * p.1)) • (ε * single x a (1 : ℂ) * εᵀ) =
          (c * p.1) • (ε * (∑ x, (D g)ᵀ b x • single x a (1 : ℂ)) * εᵀ) := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, Matrix.mul_smul,
          Matrix.smul_mul, smul_smul, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
      rw [hs, sum_smul_single_left, Matrix.transpose_transpose, Matrix.mul_smul]
      simp only [← Matrix.mul_assoc, inv_transpose_mul_ε D hD]
  right_Urev g := by
    ext a b : 1
    rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply]
    refine conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) (LinearMap.ext fun p ↦ ?_)
    simp only [mul_apply_eq_comp, liftMatrix_mul_apply_apply, MonoidHom.coe_toHomUnits,
      Matrix.of_apply, Urev_apply, rightHom_apply]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul]
      have h := sum_mul_mul_right (D g⁻¹)ᵀ (p.2 * (D g)ᵀ) c b a
      simp only [Matrix.transpose_apply] at h
      rw [h, Matrix.mul_assoc, ← Matrix.transpose_mul, map_mul_eq_one D (inv_mul_cancel _),
        Matrix.transpose_one,
        Matrix.mul_one]
    · simp only [Prod.snd_sum, Prod.smul_snd, smul_smul]
      have hs : ∑ x, (D g⁻¹ a x * (c * p.1)) • (ε * single b x (1 : ℂ) * εᵀ) =
          (c * p.1) • (ε * (∑ x, (D g⁻¹)ᵀ x a • single b x (1 : ℂ)) * εᵀ) := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, Matrix.mul_smul,
          Matrix.smul_mul, smul_smul, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
      rw [hs, sum_smul_single_right, Matrix.transpose_transpose, Matrix.smul_mul]
      simp only [Matrix.mul_assoc, ← inv_mul_εT D hD]

include hD in
/-- **The truncated link variable is not invertible**: if it were, `Tr(U† U)` would be `2` on
every state, while it is `½` on the states `|½ m n⟩` (`trace_Urev_mul_U`). -/
theorem not_isInvertible : ¬ (gaugeLink D hD).IsInvertible := by
  rintro ⟨-, h⟩
  have htr := congrArg Matrix.trace h
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply] at htr
  have hp := LinearMap.congr_fun htr ((0 : ℂ), single 0 0 1)
  change (∑ a, ∑ b, Urev a b * U b a) _ = _ at hp
  rw [trace_Urev_mul_U] at hp
  have h00 := congrFun (congrFun (congrArg Prod.snd hp) 0) 0
  norm_num at h00

/-- The defining representation of `SU(2)`. -/
def su2Rep : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype

theorem det_su2Rep (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) : (su2Rep g).det = 1 :=
  (Matrix.mem_specialUnitaryGroup_iff.mp g.property).2

/-- The `SU(2)` link truncated at `J_max = ½`, the example of arXiv:1409.3085v2, lines 725–739. -/
def su2Link : GaugeLink su2Rep (Module.End ℂ Space) :=
  gaugeLink su2Rep det_su2Rep

theorem not_isInvertible_su2Link : ¬ su2Link.IsInvertible :=
  not_isInvertible su2Rep det_su2Rep

end Gauge

end SU2Half

end LGT

end
