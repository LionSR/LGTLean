/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Algebra.Matrix.MatrixSingleSpan
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Example: the Clebsch–Gordan tensor

For representations `D^j` and `D^l` of a group, the source takes the matrices
`A^{J,M} = Σ_{m,n} ⟨J, M | j̄, m; l, n⟩ |m⟩⟨n|`, one for every irreducible component `D^J` of
`D̄^j ⊗ D^l` and every `M`, and states that this tensor carries `⊕_J D^J(g)` on its physical leg
into `D^j(g)⁻¹ · D^l(g)` on its virtual legs, and that it is injective because the
Clebsch–Gordan coefficients are the entries of a unitary matrix.

The argument uses the Clebsch–Gordan coefficients only through the matrix `C` they form, which
changes the basis `|m⟩⟨n|` of the matrices into the coupled basis, and through the
transformation `C (D^j(g⁻¹)ᵀ ⊗ D^l(g)) C⁻¹` of the physical leg, which is `⊕_J D^J(g)` when `C`
is the Clebsch–Gordan matrix (`D^j(g⁻¹)ᵀ = D̄^j(g)` for a unitary representation). This file
proves the statements for an arbitrary invertible `C`:

* `ClebschGordan.physical` — the symmetry of the tensor;
* `ClebschGordan.span_eq_top` — injectivity: its matrices span all matrices;
* `ClebschGordan.trace_conjTranspose_mul` — for unitary `C` they are orthonormal for the
  trace inner product, as in the source.

Source: Kull, Molnar, Zohar and Cirac, arXiv:1708.00362, `ex:Aconstr1`, lines 2339–2378.

## Main definitions

* `LGT.ClebschGordan.tensor` — the matrices `A^α = Σ_{m,n} C_{α,(m,n)} |m⟩⟨n|`.
-/

open Matrix Kronecker

namespace LGT

namespace ClebschGordan

variable {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι] [DecidableEq m] [DecidableEq n]

/-- The tensor of a coupling matrix `C`: `A^α = Σ_{m,n} C_{α,(m,n)} |m⟩⟨n|`. For `C` the
Clebsch–Gordan matrix this is the tensor of arXiv:1708.00362, `ex:Aconstr1`. -/
def tensor (C : Matrix ι (m × n) ℂ) (α : ι) : Matrix m n ℂ :=
  ∑ p, C α p • single p.1 p.2 1

omit [Fintype ι] in
@[simp]
theorem tensor_apply (C : Matrix ι (m × n) ℂ) (α : ι) (i : m) (k : n) :
    tensor C α i k = C α (i, k) := by
  simp only [tensor, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  simp [ite_and]

omit [Fintype ι] in
/-- The tensor of the identity matrix is the tensor of matrix units, `|m⟩⟨n|`. -/
theorem tensor_one (p : m × n) :
    tensor (1 : Matrix (m × n) (m × n) ℂ) p = single p.1 p.2 1 := by
  simp only [tensor, Matrix.one_apply, ite_smul, one_smul, zero_smul]
  simp

/-- A linear combination of the matrices of a tensor is the tensor of the product matrix. -/
theorem sum_smul_tensor {κ : Type*} (M : Matrix κ ι ℂ) (C : Matrix ι (m × n) ℂ)
    (α : κ) : ∑ β, M α β • tensor C β = tensor (M * C) α := by
  simp only [tensor, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

/-- The uncoupled tensor `|m⟩⟨n|` carries `Xᵀ ⊗ Y` on its physical leg into `X · Y` on its
virtual legs. -/
theorem tensor_kronecker (X : Matrix m m ℂ) (Y : Matrix n n ℂ) (p : m × n) :
    tensor (Xᵀ ⊗ₖ Y) p = X * single p.1 p.2 (1 : ℂ) * Y := by
  ext i k
  simp only [tensor, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, smul_eq_mul, Matrix.single_apply, Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  simp [ite_and, mul_comm]

variable {G : Type*} [Group G] (Dj : G →* Matrix m m ℂ) (Dl : G →* Matrix n n ℂ)
  (C : Matrix ι (m × n) ℂ) (Cinv : Matrix (m × n) ι ℂ)

/-- The representation on the physical leg: `C (D^j(g⁻¹)ᵀ ⊗ D^l(g)) C⁻¹`, which is
`⊕_J D^J(g)` for the Clebsch–Gordan matrix `C`. -/
def physicalRep (g : G) : Matrix ι ι ℂ :=
  C * ((Dj g⁻¹)ᵀ ⊗ₖ Dl g) * Cinv

/-- **The Clebsch–Gordan tensor is symmetric**: `Σ_β π(g)_{αβ} A^β = D^j(g)⁻¹ A^α D^l(g)`
with `π(g) = C (D^j(g⁻¹)ᵀ ⊗ D^l(g)) C⁻¹`. Source: arXiv:1708.00362, `ex:Aconstr1`,
lines 2346–2372. -/
theorem physical (hC : Cinv * C = 1) (g : G) (α : ι) :
    ∑ β, physicalRep Dj Dl C Cinv g α β • tensor C β = Dj g⁻¹ * tensor C α * Dl g := by
  rw [sum_smul_tensor, physicalRep, Matrix.mul_assoc, Matrix.mul_assoc, hC, Matrix.mul_one,
    ← sum_smul_tensor]
  simp only [tensor_kronecker]
  simp only [tensor, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **The Clebsch–Gordan tensor is injective**: when `C` has a left inverse, its matrices span
all matrices. Source: arXiv:1708.00362, `ex:Aconstr1`, lines 2374–2377. -/
theorem span_eq_top (hC : Cinv * C = 1) :
    Submodule.span ℂ (Set.range (tensor C)) = ⊤ := by
  refine Submodule.eq_top_of_forall_single_mem _ fun i k ↦ ?_
  have h : tensor (Cinv * C) (i, k) = single i k 1 := by
    rw [hC]
    simp only [tensor, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    simp [ite_smul, Prod.ext_iff, ite_and]
  rw [← h, ← sum_smul_tensor]
  exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)

omit [Fintype ι] in
/-- For unitary `C` the matrices of the tensor are orthonormal for the trace inner product:
`tr(A^{α†} A^β) = (C Cᴴ)_{βα}`. Source: arXiv:1708.00362, `ex:Aconstr1`, line 2376. -/
theorem trace_conjTranspose_mul (α β : ι) :
    ((tensor C α)ᴴ * tensor C β).trace = (C * Cᴴ) β α := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    tensor_apply]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _

end ClebschGordan

end LGT
