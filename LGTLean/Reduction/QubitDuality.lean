/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.QubitFieldGap

/-!
# Exchange of the flips and the signs

The Hamiltonian `LGT.QubitField.fieldMatrix` of qubits in a field,

`H(a, h, b, J) = -a Σ_e X_e - h Σ_e Z_e - b Σ_p ∏_{e ∈ P p} Z_e - J Σ_v ∏_{e ∈ Q v} X_e`.

Let `σ` be a permutation of the sites that maps the sets `P p` to the sets `Q v` and the sets `Q v`
to the sets `P p`. The matrix `LGT.QubitField.dualMatrix σ` is the Hadamard matrix at every site,
followed by `σ`. It is orthogonal (`LGT.QubitField.dualMatrix_transpose_mul`,
`LGT.QubitField.dualMatrix_mul_transpose`), and

* `LGT.QubitField.dualMatrix_mul_fieldMatrix` — `D H(a, h, b, J) = H(h, a, J, b) D`.

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset Matrix

noncomputable section

namespace LGT.QubitField

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The Hadamard matrix. -/
def hadamard : Matrix ℤˣ ℤˣ ℝ := .of fun x y ↦ if x = -1 ∧ y = -1 then -(√2)⁻¹ else (√2)⁻¹

theorem hadamard_transpose : hadamardᵀ = hadamard := by
  ext x y
  simp only [hadamard, transpose_apply, of_apply, and_comm]

theorem hadamard_mul_self : hadamard * hadamard = 1 := by
  have h11 : (1 : ℤˣ) ≠ -1 := by decide
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  ext x x'
  rw [Matrix.mul_apply, sum_units]
  rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or x' with rfl | rfl <;>
    simp [hadamard, h11, h11.symm] <;> linarith

theorem hadamard_mul_flipX : hadamard * flipX = signZ * hadamard := by
  have h11 : (1 : ℤˣ) ≠ -1 := by decide
  ext x x'
  rw [Matrix.mul_apply, sum_units, signZ, Matrix.diagonal_mul]
  rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or x' with rfl | rfl <;>
    simp [hadamard, flipX, h11, h11.symm]

theorem hadamard_mul_signZ : hadamard * signZ = flipX * hadamard := by
  have h1 := congrArg transpose hadamard_mul_flipX
  have hX : flipXᵀ = flipX := by
    ext x y
    simp only [flipX, transpose_apply, of_apply]
    exact if_congr ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [h, neg_neg]⟩ rfl rfl
  rw [transpose_mul, transpose_mul, hadamard_transpose, hX, signZ, diagonal_transpose] at h1
  exact h1.symm

theorem tens_hadamard_mul (S : Finset E) {M N : Matrix ℤˣ ℤˣ ℝ}
    (h : hadamard * M = N * hadamard) :
    tens (fun _ ↦ hadamard) * tens (onSites S M) =
      tens (onSites S N) * tens (fun _ ↦ hadamard) := by
  rw [tens_mul_tens, tens_mul_tens]
  refine congrArg tens (funext fun e ↦ ?_)
  unfold onSites
  split_ifs
  · exact h
  · rw [Matrix.mul_one, Matrix.one_mul]

/-- A permutation of the sites moves the set of a product. -/
theorem tens_onSites_comp (σ : E ≃ E) (S : Finset E) (M : Matrix ℤˣ ℤˣ ℝ) (g g' : E → ℤˣ) :
    tens (onSites S M) (g ∘ σ) (g' ∘ σ) = tens (onSites (S.image σ) M) g g' := by
  rw [tens_apply, tens_apply,
    ← Equiv.prod_comp σ fun e ↦ onSites (S.image σ) M e (g e) (g' e)]
  refine prod_congr rfl fun e _ ↦ ?_
  simp only [onSites, Function.comp_apply, mem_image, EmbeddingLike.apply_eq_iff_eq,
    exists_eq_right]

/-- The Hadamard matrix at every site, followed by the permutation `σ` of the sites. -/
def dualMatrix (σ : E ≃ E) : Matrix (E → ℤˣ) (E → ℤˣ) ℝ :=
  (tens fun _ ↦ hadamard).submatrix (fun g ↦ g ∘ σ) id

theorem tens_hadamard_mul_self :
    tens (fun _ : E ↦ hadamard) * tens (fun _ ↦ hadamard) = 1 := by
  rw [tens_mul_tens, ← tens_one]
  exact congrArg tens (funext fun _ ↦ hadamard_mul_self)

theorem dualMatrix_mul_transpose (σ : E ≃ E) : dualMatrix σ * (dualMatrix σ)ᵀ = 1 := by
  rw [dualMatrix, transpose_submatrix, tens_transpose, ← submatrix_mul _ _ _ _ _
    Function.bijective_id]
  simp only [hadamard_transpose, tens_hadamard_mul_self]
  exact submatrix_one _ fun g g' h ↦ funext fun e ↦ by
    simpa using congrFun h (σ.symm e)

theorem dualMatrix_transpose_mul (σ : E ≃ E) : (dualMatrix σ)ᵀ * dualMatrix σ = 1 :=
  mul_eq_one_comm.1 (dualMatrix_mul_transpose σ)

variable {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]

/-- **The exchange of the flips and the signs** maps `H(a, h, b, J)` to `H(h, a, J, b)`. -/
theorem dualMatrix_mul_fieldMatrix {P : I₁ → Finset E} {Q : I₂ → Finset E} (σ : E ≃ E)
    (τ : I₁ ≃ I₂) (τ' : I₂ ≃ I₁) (hP : ∀ p, (P p).image σ = Q (τ p))
    (hQ : ∀ v, (Q v).image σ = P (τ' v)) (a h b J : ℝ) :
    dualMatrix σ * fieldMatrix P Q a h b J = fieldMatrix P Q h a J b * dualMatrix σ := by
  have h1 : tens (fun _ ↦ hadamard) * fieldMatrix P Q a h b J =
      fieldMatrix Q P h a J b * tens (fun _ ↦ hadamard) := by
    simp only [fieldMatrix, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
      tens_hadamard_mul _ hadamard_mul_flipX, tens_hadamard_mul _ hadamard_mul_signZ]
    abel
  have h2 : (fieldMatrix Q P h a J b).submatrix (fun g : E → ℤˣ ↦ g ∘ σ) (fun g ↦ g ∘ σ) =
      fieldMatrix P Q h a J b := by
    ext g g'
    simp only [fieldMatrix, submatrix_apply, Matrix.neg_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sum_apply, tens_onSites_comp, image_singleton, hP, hQ]
    rw [Equiv.sum_comp σ fun e ↦ tens (onSites {e} flipX) g g',
      Equiv.sum_comp σ fun e ↦ tens (onSites {e} signZ) g g',
      Equiv.sum_comp τ' fun p ↦ tens (onSites (P p) signZ) g g',
      Equiv.sum_comp τ fun v ↦ tens (onSites (Q v) flipX) g g']
  have hbij : Function.Bijective fun g : E → ℤˣ ↦ g ∘ σ := (σ.symm.arrowCongr (.refl ℤˣ)).bijective
  have h3 := submatrix_mul (fieldMatrix Q P h a J b) (tens fun _ ↦ hadamard)
    (fun g : E → ℤˣ ↦ g ∘ σ) (fun g ↦ g ∘ σ) id hbij
  rw [← h1, submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id, h2] at h3
  exact h3

end LGT.QubitField

end
