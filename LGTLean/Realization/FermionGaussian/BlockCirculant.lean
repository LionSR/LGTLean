/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Block-circulant matrices and their symbols

Let `K` be a finite abelian group, the translations of a lattice with periodic boundary conditions,
and let `M` be a matrix whose rows are indexed by `K × p` and whose columns by `K × q`. It is
*block-circulant* if its entries depend on the difference of the sites only. Its *symbol* at a
character `χ` of `K`, a momentum, is the `p × q` matrix

`M̂(χ) = Σ_x χ(-x) M_{x,0}`,

the block at `χ` of `F M F†` for the unitary discrete Fourier transform `F`. The symbol of a
product, of an inverse, of a transpose and of an adjoint are

`(M N)^(χ) = M̂(χ) N̂(χ)`, `(M⁻¹)^(χ) = M̂(χ)⁻¹`, `(Mᵀ)^(χ) = M̂(-χ)ᵀ`, `(M†)^(χ) = M̂(χ)†`,

a block-circulant matrix is determined by its symbols (`Matrix.IsBlockCirculant.ext_symbol`), it is
invertible exactly if all symbols are (`Matrix.IsBlockCirculant.isUnit_det_iff`), and its
determinant is the product of theirs (`Matrix.IsBlockCirculant.det_eq_prod`). A plane wave with
values in `ℂ^q` is mapped to a plane wave by the symbol
(`Matrix.IsBlockCirculant.mulVec_planeWave`).

Characters are written additively, as in Mathlib: `-χ` is the momentum opposite to `χ`.

Nothing in this file mentions gauge theory or fermions. It belongs in QICLean, next to the
discrete Fourier transform, and is here until its interface is settled.

Source: the discrete Fourier transform that block-diagonalizes the covariance matrices of
translation-invariant states in Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`,
lines 670–690 and 2239–2271. The statements hold for any finite abelian group.

## Main definitions

* `Matrix.IsBlockCirculant` — block-circulant matrices.
* `Matrix.symbol` — the symbol at a character.
-/

open scoped Kronecker

namespace Matrix

variable {K p q r : Type*} [AddCommGroup K]

/-- **A block-circulant matrix**: the entries depend on the difference of the sites only. -/
def IsBlockCirculant {R : Type*} (M : Matrix (K × p) (K × q) R) : Prop :=
  ∀ z x y i j, M (z + x, i) (z + y, j) = M (x, i) (y, j)

/-- **The symbol of a block-circulant matrix at a momentum**, `M̂(χ) = Σ_x χ(-x) M_{x,0}`. Source:
arXiv:1507.08837, `Gamma_k`, lines 683–688. -/
noncomputable def symbol [Fintype K] (M : Matrix (K × p) (K × q) ℂ) (χ : AddChar K ℂ) :
    Matrix p q ℂ :=
  of fun i j ↦ ∑ x, χ (-x) * M (x, i) (0, j)

/-- **The plane wave** `x ↦ χ(x) w` of momentum `χ` with amplitude `w`. -/
def planeWave (χ : AddChar K ℂ) (w : p → ℂ) : K × p → ℂ :=
  fun x ↦ χ x.1 * w x.2

theorem symbol_apply [Fintype K] (M : Matrix (K × p) (K × q) ℂ) (χ : AddChar K ℂ) (i : p) (j : q) :
    symbol M χ i j = ∑ x, χ (-x) * M (x, i) (0, j) :=
  rfl

theorem _root_.AddChar.star_apply_eq [Finite K] (χ : AddChar K ℂ) (x : K) :
    star (χ x) = χ (-x) :=
  (AddChar.map_neg_eq_conj χ x).symm

namespace IsBlockCirculant

section Closure

variable {R : Type*} {M N : Matrix (K × p) (K × q) R}

/-- The entries of a block-circulant matrix in the column of the origin. -/
theorem apply_eq (hM : M.IsBlockCirculant) (x y : K) (i : p) (j : q) :
    M (x, i) (y, j) = M (x - y, i) (0, j) := by
  rw [← hM y (x - y) 0, add_sub_cancel, add_zero]

/-- A block-circulant matrix is invariant under the translations. -/
theorem submatrix_shift (hM : M.IsBlockCirculant) (z : K) :
    M.submatrix ((Equiv.addLeft z).prodCongr (Equiv.refl p))
      ((Equiv.addLeft z).prodCongr (Equiv.refl q)) = M := by
  ext ⟨x, i⟩ ⟨y, j⟩
  exact hM z x y i j

theorem of_submatrix_shift (h : ∀ z : K, M.submatrix ((Equiv.addLeft z).prodCongr (Equiv.refl p))
      ((Equiv.addLeft z).prodCongr (Equiv.refl q)) = M) : M.IsBlockCirculant :=
  fun z x y i j ↦ congrFun₂ (h z) (x, i) (y, j)

theorem add [Add R] (hM : M.IsBlockCirculant) (hN : N.IsBlockCirculant) :
    (M + N).IsBlockCirculant := fun z x y i j ↦ by
  rw [Matrix.add_apply, Matrix.add_apply, hM, hN]

theorem neg [Neg R] (hM : M.IsBlockCirculant) : (-M).IsBlockCirculant := fun z x y i j ↦ by
  rw [Matrix.neg_apply, Matrix.neg_apply, hM]

theorem sub [Sub R] (hM : M.IsBlockCirculant) (hN : N.IsBlockCirculant) :
    (M - N).IsBlockCirculant := fun z x y i j ↦ by
  rw [Matrix.sub_apply, Matrix.sub_apply, hM, hN]

theorem smul {S : Type*} [SMul S R] (hM : M.IsBlockCirculant) (a : S) :
    (a • M).IsBlockCirculant := fun z x y i j ↦ by
  rw [Matrix.smul_apply, Matrix.smul_apply, hM]

theorem transpose (hM : M.IsBlockCirculant) : Mᵀ.IsBlockCirculant :=
  fun z x y i j ↦ hM z y x j i

theorem map {S : Type*} (hM : M.IsBlockCirculant) (f : R → S) : (M.map f).IsBlockCirculant :=
  fun z x y i j ↦ congrArg f (hM z x y i j)

theorem conjTranspose [Star R] (hM : M.IsBlockCirculant) : Mᴴ.IsBlockCirculant :=
  hM.transpose.map star

theorem mul [Fintype K] [Fintype q] [NonUnitalNonAssocSemiring R] {N : Matrix (K × q) (K × r) R}
    (hM : M.IsBlockCirculant) (hN : N.IsBlockCirculant) : (M * N).IsBlockCirculant :=
  of_submatrix_shift fun z ↦ by
    rw [← submatrix_mul_equiv M N _ ((Equiv.addLeft z).prodCongr (Equiv.refl q)),
      hM.submatrix_shift, hN.submatrix_shift]

end Closure

/-- A matrix that is the same at every site is block-circulant. -/
theorem one_kronecker [DecidableEq K] (A : Matrix p q ℂ) :
    ((1 : Matrix K K ℂ) ⊗ₖ A).IsBlockCirculant := fun z x y i j ↦ by
  simp only [kronecker_apply, Matrix.one_apply, add_right_inj]

theorem one [DecidableEq K] [DecidableEq p] :
    (1 : Matrix (K × p) (K × p) ℂ).IsBlockCirculant := by
  rw [← one_kronecker_one]
  exact one_kronecker 1

theorem inv [Fintype K] [DecidableEq K] [Fintype p] [DecidableEq p]
    {M : Matrix (K × p) (K × p) ℂ} (hM : M.IsBlockCirculant) : M⁻¹.IsBlockCirculant :=
  of_submatrix_shift fun z ↦ by rw [← inv_submatrix_equiv, hM.submatrix_shift]

end IsBlockCirculant

section Symbol

variable [Fintype K]

theorem symbol_add (M N : Matrix (K × p) (K × q) ℂ) (χ : AddChar K ℂ) :
    symbol (M + N) χ = symbol M χ + symbol N χ := by
  ext i j
  simp only [symbol_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem symbol_neg (M : Matrix (K × p) (K × q) ℂ) (χ : AddChar K ℂ) :
    symbol (-M) χ = -symbol M χ := by
  ext i j
  simp only [symbol_apply, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem symbol_sub (M N : Matrix (K × p) (K × q) ℂ) (χ : AddChar K ℂ) :
    symbol (M - N) χ = symbol M χ - symbol N χ := by
  rw [sub_eq_add_neg, symbol_add, symbol_neg, sub_eq_add_neg]

theorem symbol_smul (a : ℂ) (M : Matrix (K × p) (K × q) ℂ) (χ : AddChar K ℂ) :
    symbol (a • M) χ = a • symbol M χ := by
  ext i j
  simp only [symbol_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

/-- **The symbol of a matrix that is the same at every site** is this matrix, at every momentum. -/
theorem symbol_one_kronecker [DecidableEq K] (A : Matrix p q ℂ) (χ : AddChar K ℂ) :
    symbol ((1 : Matrix K K ℂ) ⊗ₖ A) χ = A := by
  ext i j
  rw [symbol_apply, Finset.sum_eq_single 0]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

theorem symbol_one [DecidableEq K] [DecidableEq p] (χ : AddChar K ℂ) :
    symbol (1 : Matrix (K × p) (K × p) ℂ) χ = 1 := by
  rw [← one_kronecker_one, symbol_one_kronecker]

/-- The symbol from any column. -/
theorem IsBlockCirculant.sum_apply {M : Matrix (K × p) (K × q) ℂ} (hM : M.IsBlockCirculant)
    (χ : AddChar K ℂ) (y : K) (i : p) (j : q) :
    ∑ x, χ (-x) * M (x, i) (y, j) = χ (-y) * symbol M χ i j := by
  rw [symbol_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x ↦ ?_
  rw [hM.apply_eq, Equiv.subRight_apply, ← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 3
  abel

/-- **The symbol of a product is the product of the symbols.** -/
theorem IsBlockCirculant.symbol_mul [Fintype q] {M : Matrix (K × p) (K × q) ℂ}
    (hM : M.IsBlockCirculant) (N : Matrix (K × q) (K × r) ℂ) (χ : AddChar K ℂ) :
    symbol (M * N) χ = symbol M χ * symbol N χ := by
  ext i j
  simp only [symbol_apply, Matrix.mul_apply, Finset.mul_sum, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset q))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [← mul_assoc, ← Finset.sum_mul]
  rw [hM.sum_apply, symbol_apply]
  ring

/-- **The symbol of the transpose** is the transpose of the symbol at the opposite momentum. -/
theorem IsBlockCirculant.symbol_transpose {M : Matrix (K × p) (K × q) ℂ}
    (hM : M.IsBlockCirculant) (χ : AddChar K ℂ) : symbol Mᵀ χ = (symbol M (-χ))ᵀ := by
  ext i j
  rw [transpose_apply, symbol_apply, symbol_apply]
  refine Fintype.sum_equiv (Equiv.neg K) _ _ fun x ↦ ?_
  rw [transpose_apply, hM.apply_eq, Equiv.neg_apply, AddChar.neg_apply, neg_neg, zero_sub]

/-- **The symbol of the complex conjugate** is the complex conjugate of the symbol at the opposite
momentum. Source: arXiv:1507.08837, `Psym`, lines 693–700. -/
theorem symbol_map_star (M : Matrix (K × p) (K × q) ℂ) (χ : AddChar K ℂ) :
    symbol (M.map star) χ = (symbol M (-χ)).map star := by
  ext i j
  simp only [symbol_apply, map_apply, star_sum, star_mul', AddChar.neg_apply, neg_neg,
    AddChar.star_apply_eq]

/-- The symbol of a real matrix at the opposite momentum is the complex conjugate. Source:
arXiv:1507.08837, `Psym`, lines 693–700. -/
theorem symbol_neg_of_star_eq {M : Matrix (K × p) (K × q) ℂ} (hM : ∀ x y, star (M x y) = M x y)
    (χ : AddChar K ℂ) : symbol M (-χ) = (symbol M χ).map star := by
  have h : M.map star = M := Matrix.ext hM
  conv_lhs => rw [← h]
  rw [symbol_map_star, neg_neg]

/-- **The symbol of the adjoint is the adjoint of the symbol.** -/
theorem IsBlockCirculant.symbol_conjTranspose {M : Matrix (K × p) (K × q) ℂ}
    (hM : M.IsBlockCirculant) (χ : AddChar K ℂ) : symbol Mᴴ χ = (symbol M χ)ᴴ := by
  rw [Matrix.conjTranspose, symbol_map_star, hM.symbol_transpose, neg_neg]
  rfl

/-- **Plane waves are mapped to plane waves by the symbol.** -/
theorem IsBlockCirculant.mulVec_planeWave [Fintype q] {M : Matrix (K × p) (K × q) ℂ}
    (hM : M.IsBlockCirculant) (χ : AddChar K ℂ) (w : q → ℂ) :
    M *ᵥ planeWave χ w = planeWave χ (symbol M χ *ᵥ w) := by
  ext ⟨x, i⟩
  simp only [mulVec, dotProduct, planeWave, Fintype.sum_prod_type, symbol_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ ?_
  rw [hM.apply_eq, Equiv.subLeft_apply, neg_sub, AddChar.map_sub_eq_div, div_eq_mul_inv]
  have h := (AddChar.val_isUnit χ x).ne_zero
  field_simp

/-- **Fourier inversion**: the entries of a block-circulant matrix are the averages of the
symbols. -/
theorem IsBlockCirculant.apply_eq_sum {M : Matrix (K × p) (K × q) ℂ} (hM : M.IsBlockCirculant)
    (x y : K) (i : p) (j : q) :
    M (x, i) (y, j) =
      (Fintype.card K : ℂ)⁻¹ * ∑ χ : AddChar K ℂ, χ (x - y) * symbol M χ i j := by
  classical
  simp only [symbol_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← mul_assoc, ← AddChar.map_add_eq_mul, ← Finset.sum_mul]
  simp only [mul_assoc, AddChar.sum_apply_eq_ite]
  rw [Finset.sum_eq_single (x - y)]
  · rw [add_neg_cancel, ite_eq_left rfl, ← hM.apply_eq, inv_mul_cancel_left₀]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  · intro z _ hz
    rw [ite_eq_right fun h ↦ hz (add_neg_eq_zero.mp h).symm, zero_mul, mul_zero]
  · simp

/-- **A block-circulant matrix is determined by its symbols.** -/
theorem IsBlockCirculant.ext_symbol {M N : Matrix (K × p) (K × q) ℂ} (hM : M.IsBlockCirculant)
    (hN : N.IsBlockCirculant) (h : ∀ χ, symbol M χ = symbol N χ) : M = N := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [hM.apply_eq_sum, hN.apply_eq_sum, h]

variable [DecidableEq K] [Fintype p] [DecidableEq p]

/-- **The determinant of a block-circulant matrix is the product of those of its symbols.** Source:
arXiv:1507.08837, `ddef`, lines 2293–2297, for the determinant at one momentum. -/
theorem IsBlockCirculant.det_eq_prod {M : Matrix (K × p) (K × p) ℂ} (hM : M.IsBlockCirculant) :
    M.det = ∏ χ : AddChar K ℂ, (symbol M χ).det := by
  classical
  let e : K ≃ AddChar K ℂ := Fintype.equivOfCardEq AddChar.card_eq.symm
  let F₀ : Matrix K K ℂ := of fun k x ↦ e k (-x)
  let F : Matrix (K × p) (K × p) ℂ := F₀ ⊗ₖ 1
  let D : Matrix (K × p) (K × p) ℂ :=
    (blockDiagonal fun k ↦ symbol M (e k)).submatrix (Equiv.prodComm K p) (Equiv.prodComm K p)
  have hF₀ : IsUnit F₀ := by
    refine linearIndependent_row_iff_isUnit.mp ?_
    exact (AddChar.linearIndependent K ℂ).comp (fun k ↦ -e k) (neg_injective.comp e.injective)
  have hF : F.det ≠ 0 := by
    rw [det_kronecker, det_one, one_pow, mul_one]
    exact pow_ne_zero _ ((isUnit_iff_isUnit_det _).mp hF₀).ne_zero
  have h : F * M = D * F := by
    ext ⟨k, i⟩ ⟨y, j⟩
    have h1 : (F * M) (k, i) (y, j) = ∑ x, e k (-x) * M (x, i) (y, j) := by
      simp [F, F₀, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    have h2 : (D * F) (k, i) (y, j) = symbol M (e k) i j * e k (-y) := by
      simp [F, F₀, D, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
        blockDiagonal_apply]
    rw [h1, h2, hM.sum_apply, mul_comm]
  have hd := congrArg det h
  rw [det_mul, det_mul, mul_comm] at hd
  rw [mul_right_cancel₀ hF hd, det_submatrix_equiv_self, det_blockDiagonal]
  exact Fintype.prod_equiv e _ _ fun _ ↦ rfl

/-- **A block-circulant matrix is invertible exactly if all its symbols are.** -/
theorem IsBlockCirculant.isUnit_det_iff {M : Matrix (K × p) (K × p) ℂ} (hM : M.IsBlockCirculant) :
    IsUnit M.det ↔ ∀ χ, IsUnit (symbol M χ).det := by
  rw [hM.det_eq_prod, IsUnit.prod_univ_iff]

/-- **The symbol of the inverse is the inverse of the symbol**, for an invertible matrix. -/
theorem IsBlockCirculant.symbol_inv {M : Matrix (K × p) (K × p) ℂ} (hM : M.IsBlockCirculant)
    (h : IsUnit M.det) (χ : AddChar K ℂ) : symbol M⁻¹ χ = (symbol M χ)⁻¹ :=
  (inv_eq_right_inv (by rw [← hM.symbol_mul, mul_nonsing_inv _ h, symbol_one])).symm

end Symbol

end Matrix
