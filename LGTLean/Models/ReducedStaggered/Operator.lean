/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.MirrorFermion.Pfaffian
import LGTLean.Net.Elementary
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import QICLean.Algebra.SpinCover.Basic

/-!
# Reduced staggered fermions in the bifundamental representation of `SU(2) × SU(2)`

N. Butt, S. Catterall and G. C. Toga, arXiv:2111.01001v1, `su2.tex`, study staggered fermions
`ψ(x)` with values in the complex matrices of size two, on which two gauge groups `SU(2)` act by
`ψ ↦ G ψ H†`. The definitions used here are the following.

* Phases (line 127): `η_μ(x) = (-1)^{x_1 + … + x_{μ-1}}`.
* Reality condition (line 141): `ψ† = σ₂ ψ^T σ₂`. It holds for `ψ = ∑_A σ_A χ_A` with real `χ_A`,
  `σ_A = (1, i σ_i)` (lines 152–153). This is the real basis: the four Grassmann variables of a
  site are the `χ_A`, and `ψ†` stands for `∑_A σ_A† χ_A`.
* Action (lines 203–207), `covdif`: `S_F = ∑_{x,μ} ½ η_μ(x) Tr [ψ†(x) U_μ(x) ψ(x+μ) V_μ†(x) -
  ψ†(x) U_μ†(x-μ) ψ(x-μ) V_μ(x-μ)]`.
* Yukawa term (line 178): the coupling of a scalar field `φ` in the adjoint representation of the
  first group, here in the form `Tr (ψ† φ ψ)` of the fermion operator of lines 248–251. Line 178
  has `Tr (φ ψ ψ†)`, which for Grassmann fields is minus this; the two forms are exchanged by
  `φ ↦ -φ`.

`LGT.ReducedStaggered.fermionMatrix` is the matrix `M` with `S = ∑ χ_A(x) M_{(x,A),(y,B)} χ_B(y)`.
The source does not state the boundary condition; a sign for each direction is a parameter here.

The file proves that `M` is antisymmetric for links in `SU(2)` and `φ = 0`. For `φ ≠ 0` this needs
`Tr φ(x) = 0`, which is the condition `φ^T = -σ₂ φ σ₂` of the source (line 258).

Two slips of the source have no effect here. The factor `½` in the action for `χ_A` (line 157) does
not agree with the action for `ψ`, since `Tr (σ_A† σ_B) = 2 δ_{AB}`. The transformation printed for
`V_μ` (line 219) is that of `V_μ†`: `covdif` is invariant under `V_μ(x) ↦ H(x) V_μ(x) H†(x+μ)`.
-/

open Matrix ComplexConjugate

noncomputable section

namespace LGT

namespace ReducedStaggered

/-! ### Quaternions as matrices -/

/-- The matrices `σ_A = (1, i σ₁, i σ₂, i σ₃)`. Source: line 153. -/
def quatBasis : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, !![0, Complex.I; Complex.I, 0], !![0, 1; -1, 0], !![Complex.I, 0; 0, -Complex.I]]

/-- The real span of the matrices `σ_A`: `conj X = σ₂ X σ₂`. Every element of `SU(2)` has this
property. -/
def IsQuaternion (X : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  X.map conj = SpinCover.pauli 1 * X * SpinCover.pauli 1

theorem pauli_one_mul_self : SpinCover.pauli 1 * SpinCover.pauli 1 = 1 :=
  SpinCover.pauli_mul_eq 1 1

theorem isQuaternion_iff (X : Matrix (Fin 2) (Fin 2) ℂ) :
    IsQuaternion X ↔ conj (X 0 0) = X 1 1 ∧ conj (X 0 1) = -X 1 0 := by
  have h : ∀ a b, (SpinCover.pauli 1 * X * SpinCover.pauli 1) a b =
      (!![X 1 1, -X 1 0; -X 0 1, X 0 0] : Matrix (Fin 2) (Fin 2) ℂ) a b := fun a b ↦ by
    fin_cases a <;> fin_cases b <;>
      simp [SpinCover.pauli_one, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
    · linear_combination (-X 1 1) * Complex.I_sq
    · linear_combination X 1 0 * Complex.I_sq
    · linear_combination X 0 1 * Complex.I_sq
    · linear_combination (-X 0 0) * Complex.I_sq
  constructor
  · intro hX
    have h1 := congrFun (congrFun hX 0) 0
    have h2 := congrFun (congrFun hX 0) 1
    rw [h] at h1 h2
    exact ⟨by simpa using h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    have h1' := congrArg conj h1
    have h2' := congrArg conj h2
    rw [Complex.conj_conj] at h1' h2'
    ext a b
    rw [h]
    fin_cases a <;> fin_cases b
    · simpa using h1
    · simpa using h2
    · simp only [map_neg] at h2'
      simp [h2']
    · simp [h1']

theorem IsQuaternion.mul {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsQuaternion X)
    (hY : IsQuaternion Y) : IsQuaternion (X * Y) := by
  rw [IsQuaternion, Matrix.map_mul, hX, hY]
  calc _ = SpinCover.pauli 1 * X * (SpinCover.pauli 1 * SpinCover.pauli 1) * Y * SpinCover.pauli 1
      := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [pauli_one_mul_self, Matrix.mul_one, Matrix.mul_assoc (SpinCover.pauli 1)]

theorem IsQuaternion.conjTranspose {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsQuaternion X) :
    IsQuaternion Xᴴ := by
  rw [isQuaternion_iff] at hX ⊢
  obtain ⟨h1, h2⟩ := hX
  simp only [conjTranspose_apply, RCLike.star_def, Complex.conj_conj]
  exact ⟨by rw [← h1, Complex.conj_conj], by rw [h2, neg_neg]⟩

theorem isQuaternion_quatBasis (A : Fin 4) : IsQuaternion (quatBasis A) := by
  rw [isQuaternion_iff]
  fin_cases A <;> simp [quatBasis]

/-- The trace of a quaternion is real. -/
theorem IsQuaternion.conj_trace {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsQuaternion X) :
    conj X.trace = X.trace := by
  obtain ⟨h1, -⟩ := (isQuaternion_iff X).1 hX
  rw [Matrix.trace_fin_two, map_add, ← h1, Complex.conj_conj, add_comm]

/-- The elements of `SU(2)` are quaternions. -/
theorem isQuaternion_of_mem {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ specialUnitaryGroup (Fin 2) ℂ) : IsQuaternion X := by
  obtain ⟨hU, hd⟩ := mem_specialUnitaryGroup_iff.1 hX
  have h1 : Xᴴ * X = 1 := (mem_unitaryGroup_iff'.1 hU)
  have h2 : Xᴴ = X.adjugate := by
    have h3 : X * X.adjugate = 1 := by rw [mul_adjugate, hd, one_smul]
    calc Xᴴ = Xᴴ * (X * X.adjugate) := by rw [h3, Matrix.mul_one]
      _ = X.adjugate := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [adjugate_fin_two] at h2
  rw [isQuaternion_iff]
  have e1 := congrFun (congrFun h2 0) 0
  have e2 := congrFun (congrFun h2 1) 0
  simp only [conjTranspose_apply, RCLike.star_def] at e1 e2
  exact ⟨by simpa using e1, by simpa using e2⟩

/-! ### The fermion matrix -/

variable {d L : ℕ}

/-- The neighbour `x + μ`. -/
def shift (x : TorusSite d L) (μ : Fin d) : TorusSite d L :=
  x + Pi.single μ 1

/-- The staggered phase `η_μ(x) = (-1)^{x_1 + … + x_{μ-1}}`. Source: line 127. -/
def phase (μ : Fin d) (x : TorusSite d L) : ℤ :=
  (-1) ^ ∑ i ∈ Finset.univ.filter (· < μ), (x i).val

/-- The sign of the boundary condition: `τ_μ` on the links from `x_μ = L - 1` to `x_μ = 0`. -/
def boundarySign (τ : Fin d → ℤ) (x : TorusSite d L) (μ : Fin d) : ℤ :=
  if x μ = -1 then τ μ else 1

/-- **The fermion matrix** of the action `S = ∑ χ_A(x) M_{(x,A),(y,B)} χ_B(y)`, in the link fields
`U` and `V` of the two groups and the scalar field `φ`. Source: arXiv:2111.01001v1, `covdif`, with
`ψ = ∑_A σ_A χ_A`. -/
def fermionMatrix (τ : Fin d → ℤ) (U V : TorusSite d L → Fin d → Matrix (Fin 2) (Fin 2) ℂ)
    (φ : TorusSite d L → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (TorusSite d L × Fin 4) (TorusSite d L × Fin 4) ℂ :=
  of fun p q ↦ ∑ μ, (1 / 2 : ℂ) * phase μ p.1 *
      ((if q.1 = shift p.1 μ then boundarySign τ p.1 μ *
          ((quatBasis p.2)ᴴ * U p.1 μ * quatBasis q.2 * (V p.1 μ)ᴴ).trace else 0) -
        if p.1 = shift q.1 μ then boundarySign τ q.1 μ *
          ((quatBasis p.2)ᴴ * (U q.1 μ)ᴴ * quatBasis q.2 * V q.1 μ).trace else 0) +
    if p.1 = q.1 then ((quatBasis p.2)ᴴ * φ p.1 * quatBasis q.2).trace else 0

/-- The phase does not change along its own direction. -/
theorem phase_shift (μ : Fin d) (x : TorusSite d L) : phase μ (shift x μ) = phase μ x := by
  rw [phase, phase]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h : i ≠ μ := (Finset.mem_filter.1 hi).2.ne
  rw [shift, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

/-- The two terms of the action are transposes of each other. -/
theorem trace_quat_swap {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsQuaternion X)
    (hY : IsQuaternion Y) (A B : Fin 4) :
    ((quatBasis A)ᴴ * Xᴴ * quatBasis B * Y).trace =
      ((quatBasis B)ᴴ * X * quatBasis A * Yᴴ).trace := by
  have h1 := ((((isQuaternion_quatBasis B).conjTranspose.mul hX).mul
    (isQuaternion_quatBasis A)).mul hY.conjTranspose).conj_trace
  rw [← h1, starRingEnd_apply, ← trace_conjTranspose]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **The fermion matrix is antisymmetric** for links in `SU(2)` and vanishing `φ`. -/
theorem fermionMatrix_transpose (τ : Fin d → ℤ)
    {U V : TorusSite d L → Fin d → Matrix (Fin 2) (Fin 2) ℂ} (hU : ∀ x μ, IsQuaternion (U x μ))
    (hV : ∀ x μ, IsQuaternion (V x μ)) :
    (fermionMatrix τ U V 0)ᵀ = -fermionMatrix τ U V 0 := by
  ext ⟨x, A⟩ ⟨y, B⟩
  simp only [transpose_apply, Matrix.neg_apply, fermionMatrix, of_apply, Pi.zero_apply,
    Matrix.mul_zero, Matrix.zero_mul, trace_zero, ite_self, add_zero]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have h1 : (if x = shift y μ then ((phase μ y : ℤ) : ℂ) else 0) =
      if x = shift y μ then ((phase μ x : ℤ) : ℂ) else 0 := by
    split_ifs with h
    · rw [h, phase_shift]
    · rfl
  have h2 : (if y = shift x μ then ((phase μ y : ℤ) : ℂ) else 0) =
      if y = shift x μ then ((phase μ x : ℤ) : ℂ) else 0 := by
    split_ifs with h
    · rw [h, phase_shift]
    · rfl
  rw [trace_quat_swap (hU x μ) (hV x μ) B A, trace_quat_swap (hU y μ) (hV y μ) A B]
  by_cases h3 : x = shift y μ <;> by_cases h4 : y = shift x μ
  · simp only [h3.symm, h4.symm, ite_true] at h1 h2 ⊢
    rw [h1]
    ring
  · simp only [h3.symm, h4, ite_true, ite_false] at h1 ⊢
    rw [h1]
    ring
  · simp only [h3, h4.symm, ite_true, ite_false] at h2 ⊢
    rw [h2]
    ring
  · simp [h3, h4]

theorem fermionMatrix_self (τ : Fin d → ℤ)
    {U V : TorusSite d L → Fin d → Matrix (Fin 2) (Fin 2) ℂ} (hU : ∀ x μ, IsQuaternion (U x μ))
    (hV : ∀ x μ, IsQuaternion (V x μ)) (p : TorusSite d L × Fin 4) :
    fermionMatrix τ U V 0 p p = 0 := by
  have h := congrFun (congrFun (fermionMatrix_transpose τ hU hV) p) p
  rw [transpose_apply, Matrix.neg_apply] at h
  exact self_eq_neg.1 h

/-- **The entries of the fermion matrix are real** in the basis `χ_A`. -/
theorem conj_fermionMatrix (τ : Fin d → ℤ)
    {U V : TorusSite d L → Fin d → Matrix (Fin 2) (Fin 2) ℂ} (hU : ∀ x μ, IsQuaternion (U x μ))
    (hV : ∀ x μ, IsQuaternion (V x μ)) (p q : TorusSite d L × Fin 4) :
    conj (fermionMatrix τ U V 0 p q) = fermionMatrix τ U V 0 p q := by
  have h1 : ∀ x μ A B, conj ((quatBasis A)ᴴ * U x μ * quatBasis B * (V x μ)ᴴ).trace =
      ((quatBasis A)ᴴ * U x μ * quatBasis B * (V x μ)ᴴ).trace := fun x μ A B ↦
    ((((isQuaternion_quatBasis A).conjTranspose.mul (hU x μ)).mul
      (isQuaternion_quatBasis B)).mul (hV x μ).conjTranspose).conj_trace
  have h2 : ∀ x μ A B, conj ((quatBasis A)ᴴ * (U x μ)ᴴ * quatBasis B * V x μ).trace =
      ((quatBasis A)ᴴ * (U x μ)ᴴ * quatBasis B * V x μ).trace := fun x μ A B ↦
    ((((isQuaternion_quatBasis A).conjTranspose.mul (hU x μ).conjTranspose).mul
      (isQuaternion_quatBasis B)).mul (hV x μ)).conj_trace
  have h3 : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, Complex.conj_ofNat]
  simp only [fermionMatrix, of_apply, Pi.zero_apply, Matrix.mul_zero, Matrix.zero_mul, trace_zero,
    ite_self, add_zero, map_sum, map_mul, map_sub, apply_ite conj, map_zero, map_intCast, h1, h2,
    h3]

end ReducedStaggered

end LGT

end
