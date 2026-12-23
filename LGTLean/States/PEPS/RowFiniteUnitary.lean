/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BasisInner
import LGTLean.States.PEPS.FinsumMatrix
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Unitary matrices with infinite index sets and finite rows

A matrix `M` on an index set of any size with finitely many nonzero entries in every row and in
every column, and with `M Mᴴ = 1 = Mᴴ M`, acts on the Hilbert space `ℓ²(X, ℂ)` of square-summable
functions by `(M ψ)(x) = Σ_y M_{xy} ψ(y)`, each value a finite sum, and this is a linear isometry
of `ℓ²(X, ℂ)` onto itself (`LGT.RowFiniteUnitary.l2`). The matrices of a compact group in the
representation basis are of this form: they are block diagonal with finite unitary blocks.

The proof has no convergence argument: the rows of `M`, conjugated, are finitely supported
functions that form an orthonormal family by `M Mᴴ = 1`, and every coordinate function is a finite
combination of them by `Mᴴ M = 1`. So they are a Hilbert basis, and `M ψ` is the function of the
coefficients of `ψ` in it.

Such matrices form a group, the products being finite sums, and the action on `ℓ²(X, ℂ)` is a
homomorphism to the group of linear isometry equivalences. The construction is compatible with
finite products of index sets.

A vector space with a basis `b` indexed by `X`, of any size, maps to `ℓ²(X, ℂ)` by the coefficients
(`LGT.toL2`): injectively, with dense range, and isometrically for the inner product in which `b`
is orthonormal.

Nothing here mentions gauge theory. The file belongs in QICLean, together with
`LGTLean/States/PEPS/FinsumMatrix.lean`, and stays here until the interface of that file is used by
a second consumer.

## Main definitions

* `LGT.RowFiniteUnitary` — the group of unitary matrices with finite rows and columns.
* `LGT.RowFiniteUnitary.ofHom` — a representation of a group by such matrices.
* `LGT.RowFiniteUnitary.pi`, `LGT.RowFiniteUnitary.prod` — tensor products.
* `LGT.RowFiniteUnitary.l2` — the action on `ℓ²(X, ℂ)`.
* `LGT.toL2` — the vector of `ℓ²(X, ℂ)` with the coefficients of a vector in a basis.

## Main results

* `LGT.RowFiniteUnitary.l2_apply` — the values of `M ψ` are the finite sums `Σ_y M_{xy} ψ(y)`.
* `LGT.inner_toL2`, `LGT.toL2_injective`, `LGT.denseRange_toL2`.
-/

open Function Matrix
open scoped lp InnerProductSpace Kronecker

noncomputable section

namespace LGT

/-! ### Products of matrices with finite rows -/

section FinMul

variable {l m n k R : Type*} [CommSemiring R]

theorem finMul_assoc [NoZeroDivisors R] {M : Matrix l m R} {N : Matrix m n R} (hM : RowFinite M)
    (hN : RowFinite N) (K : Matrix n k R) :
    finMul (finMul M N) K = finMul M (finMul N K) := by
  ext i j
  exact finsum_finMul_mul hM hN i fun x ↦ K x j

theorem one_finMul [DecidableEq m] (M : Matrix m n R) : finMul 1 M = M := by
  ext i j
  rw [finMul, finsum_eq_single _ i fun x hx ↦ by rw [one_apply_ne' hx, zero_mul], one_apply_eq,
    one_mul]

theorem finMul_one [DecidableEq n] (M : Matrix m n R) : finMul M 1 = M := by
  ext i j
  rw [finMul, finsum_eq_single _ j fun x hx ↦ by rw [one_apply_ne hx, mul_zero], one_apply_eq,
    mul_one]

theorem transpose_finMul (M : Matrix l m R) (N : Matrix m n R) :
    (finMul M N)ᵀ = finMul Nᵀ Mᵀ := by
  ext i j
  exact finsum_congr fun x ↦ mul_comm _ _

/-- The product of two matrices restricted to indices in the range of an injective map `p`, when the
rows of the first matrix at these indices are supported on the range. -/
theorem finMul_submatrix {K : Type*} {p : K → m} (hp : Injective p) {M : Matrix m m R}
    (hM : ∀ x y, M (p x) y ≠ 0 → y ∈ Set.range p) (N : Matrix m m R) :
    finMul (M.submatrix p p) (N.submatrix p p) = (finMul M N).submatrix p p := by
  ext x y
  exact finsum_comp_injective hp (fun z ↦ M (p x) z * N z (p y)) fun z hz ↦
    hM x z (left_ne_zero_of_mul hz)

theorem conjTranspose_finMul [StarRing R] (M : Matrix l m R) (N : Matrix m n R) :
    (finMul M N)ᴴ = finMul Nᴴ Mᴴ := by
  ext i j
  rw [conjTranspose_apply, finMul, finMul]
  refine ((starAddEquiv : R ≃+ R).toAddMonoidHom.map_finsum_of_injective
    (starAddEquiv : R ≃+ R).injective _).trans ?_
  exact finsum_congr fun x ↦ star_mul' _ _ |>.trans (mul_comm _ _)

end FinMul

/-! ### The group of unitary matrices with finite rows and columns -/

/-- A unitary matrix on an index set of any size with finitely many nonzero entries in every row
and in every column. -/
@[ext]
structure RowFiniteUnitary (X : Type*) [DecidableEq X] where
  /-- The matrix. -/
  matrix : Matrix X X ℂ
  /-- Every row has finitely many nonzero entries. -/
  rowFinite : RowFinite matrix
  /-- Every column has finitely many nonzero entries. -/
  rowFinite_conjTranspose : RowFinite matrixᴴ
  /-- The rows are orthonormal. -/
  mul_conjTranspose : finMul matrix matrixᴴ = 1
  /-- The columns are orthonormal. -/
  conjTranspose_mul : finMul matrixᴴ matrix = 1

namespace RowFiniteUnitary

variable {X : Type*} [DecidableEq X]

instance : Group (RowFiniteUnitary X) where
  mul M N :=
    { matrix := finMul M.matrix N.matrix
      rowFinite := M.rowFinite.finMul N.rowFinite
      rowFinite_conjTranspose := by
        rw [conjTranspose_finMul]
        exact N.rowFinite_conjTranspose.finMul M.rowFinite_conjTranspose
      mul_conjTranspose := by
        rw [conjTranspose_finMul, finMul_assoc M.rowFinite N.rowFinite,
          ← finMul_assoc N.rowFinite N.rowFinite_conjTranspose, N.mul_conjTranspose, one_finMul,
          M.mul_conjTranspose]
      conjTranspose_mul := by
        rw [conjTranspose_finMul, finMul_assoc N.rowFinite_conjTranspose M.rowFinite_conjTranspose,
          ← finMul_assoc M.rowFinite_conjTranspose M.rowFinite, M.conjTranspose_mul, one_finMul,
          N.conjTranspose_mul] }
  one :=
    { matrix := 1
      rowFinite := .one
      rowFinite_conjTranspose := by rw [conjTranspose_one]; exact .one
      mul_conjTranspose := by rw [conjTranspose_one, one_finMul]
      conjTranspose_mul := by rw [conjTranspose_one, one_finMul] }
  inv M :=
    { matrix := M.matrixᴴ
      rowFinite := M.rowFinite_conjTranspose
      rowFinite_conjTranspose := by rw [conjTranspose_conjTranspose]; exact M.rowFinite
      mul_conjTranspose := by rw [conjTranspose_conjTranspose]; exact M.conjTranspose_mul
      conjTranspose_mul := by rw [conjTranspose_conjTranspose]; exact M.mul_conjTranspose }
  mul_assoc M N K := RowFiniteUnitary.ext (finMul_assoc M.rowFinite N.rowFinite K.matrix)
  one_mul M := RowFiniteUnitary.ext (one_finMul M.matrix)
  mul_one M := RowFiniteUnitary.ext (finMul_one M.matrix)
  inv_mul_cancel M := RowFiniteUnitary.ext M.conjTranspose_mul

@[simp]
theorem matrix_mul (M N : RowFiniteUnitary X) :
    (M * N).matrix = finMul M.matrix N.matrix :=
  rfl

@[simp]
theorem matrix_one : (1 : RowFiniteUnitary X).matrix = 1 :=
  rfl

@[simp]
theorem matrix_inv (M : RowFiniteUnitary X) : M⁻¹.matrix = M.matrixᴴ :=
  rfl

/-- **A unitary representation of a group by matrices with finite rows**: matrices `D g` with
`D g D h = D (g h)`, `D 1 = 1` and `(D g)ᴴ = D g⁻¹`. -/
def ofHom {G : Type*} [Group G] (D : G → Matrix X X ℂ) (hD : ∀ g, RowFinite (D g))
    (hone : D 1 = 1) (hmul : ∀ g h, finMul (D g) (D h) = D (g * h))
    (hstar : ∀ g, (D g)ᴴ = D g⁻¹) : G →* RowFiniteUnitary X where
  toFun g :=
    { matrix := D g
      rowFinite := hD g
      rowFinite_conjTranspose := by rw [hstar]; exact hD _
      mul_conjTranspose := by rw [hstar, hmul, mul_inv_cancel, hone]
      conjTranspose_mul := by rw [hstar, hmul, inv_mul_cancel, hone] }
  map_one' := RowFiniteUnitary.ext hone
  map_mul' g h := RowFiniteUnitary.ext (hmul g h).symm

@[simp]
theorem matrix_ofHom {G : Type*} [Group G] (D : G → Matrix X X ℂ) (hD : ∀ g, RowFinite (D g))
    (hone : D 1 = 1) (hmul : ∀ g h, finMul (D g) (D h) = D (g * h))
    (hstar : ∀ g, (D g)ᴴ = D g⁻¹) (g : G) : (ofHom D hD hone hmul hstar g).matrix = D g :=
  rfl

/-! ### Tensor products -/

/-- The matrix `⊗_i M_i` on a finite product of index sets. -/
private def piMatrix {ι : Type*} [Fintype ι] {X : ι → Type*} (M : ∀ i, Matrix (X i) (X i) ℂ) :
    Matrix (∀ i, X i) (∀ i, X i) ℂ :=
  fun x y ↦ ∏ i, M i (x i) (y i)

section Pi

variable {ι : Type*} [Fintype ι] {X : ι → Type*}

private theorem rowFinite_piMatrix {M : ∀ i, Matrix (X i) (X i) ℂ} (hM : ∀ i, RowFinite (M i)) :
    RowFinite (piMatrix M) := fun x ↦
  finite_support_prod fun i ↦ hM i (x i)

private theorem finMul_piMatrix {M N : ∀ i, Matrix (X i) (X i) ℂ} (hM : ∀ i, RowFinite (M i)) :
    finMul (piMatrix M) (piMatrix N) = piMatrix fun i ↦ finMul (M i) (N i) := by
  ext x y
  simp only [finMul, piMatrix, ← Finset.prod_mul_distrib]
  exact (prod_finsum (f := fun i z ↦ M i (x i) z * N i z (y i)) fun i ↦
    (hM i (x i)).subset fun z hz ↦ left_ne_zero_of_mul hz).symm

private theorem conjTranspose_piMatrix (M : ∀ i, Matrix (X i) (X i) ℂ) :
    (piMatrix M)ᴴ = piMatrix fun i ↦ (M i)ᴴ := by
  ext x y
  simp only [conjTranspose_apply, piMatrix]
  exact map_prod (starRingEnd ℂ) _ _

variable [∀ i, DecidableEq (X i)]

private theorem piMatrix_one : piMatrix (fun i ↦ (1 : Matrix (X i) (X i) ℂ)) = 1 := by
  classical
  ext x y
  by_cases h : x = y
  · subst h
    simp [piMatrix]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (one_apply_ne hi)

/-- **The tensor product of finitely many unitary matrices with finite rows**, with the entries
`Π_i M_i(x_i, y_i)`. -/
def pi : (∀ i, RowFiniteUnitary (X i)) →* RowFiniteUnitary (∀ i, X i) where
  toFun M :=
    { matrix := fun x y ↦ ∏ i, (M i).matrix (x i) (y i)
      rowFinite := rowFinite_piMatrix fun i ↦ (M i).rowFinite
      rowFinite_conjTranspose := by
        change RowFinite (piMatrix fun i ↦ (M i).matrix)ᴴ
        rw [conjTranspose_piMatrix]
        exact rowFinite_piMatrix fun i ↦ (M i).rowFinite_conjTranspose
      mul_conjTranspose := by
        change finMul (piMatrix fun i ↦ (M i).matrix) (piMatrix fun i ↦ (M i).matrix)ᴴ = 1
        rw [conjTranspose_piMatrix, finMul_piMatrix fun i ↦ (M i).rowFinite]
        simp only [mul_conjTranspose, piMatrix_one]
      conjTranspose_mul := by
        change finMul (piMatrix fun i ↦ (M i).matrix)ᴴ (piMatrix fun i ↦ (M i).matrix) = 1
        rw [conjTranspose_piMatrix, finMul_piMatrix fun i ↦ (M i).rowFinite_conjTranspose]
        simp only [conjTranspose_mul, piMatrix_one] }
  map_one' := RowFiniteUnitary.ext piMatrix_one
  map_mul' M _ := RowFiniteUnitary.ext (finMul_piMatrix fun i ↦ (M i).rowFinite).symm

@[simp]
theorem matrix_pi_apply (M : ∀ i, RowFiniteUnitary (X i)) (x y : ∀ i, X i) :
    (pi M).matrix x y = ∏ i, (M i).matrix (x i) (y i) :=
  rfl

end Pi

section Prod

variable {Y : Type*}

/-- The product of Kronecker products of matrices with finite rows. -/
theorem _root_.LGT.finMul_kronecker {X : Type*} {M M' : Matrix X X ℂ} {N N' : Matrix Y Y ℂ}
    (hM : RowFinite M) (hN : RowFinite N) :
    finMul (M ⊗ₖ N) (M' ⊗ₖ N') = finMul M M' ⊗ₖ finMul N N' := by
  ext p q
  rw [kroneckerMap_apply, finMul, finMul, finMul,
    finsum_mul_finsum ((hM p.1).subset fun z hz ↦ left_ne_zero_of_mul hz)
      ((hN p.2).subset fun z hz ↦ left_ne_zero_of_mul hz)]
  exact finsum_congr fun z ↦ by
    simp only [kroneckerMap_apply]
    ring

theorem _root_.LGT.RowFinite.kronecker {X : Type*} {M : Matrix X X ℂ} {N : Matrix Y Y ℂ}
    (hM : RowFinite M) (hN : RowFinite N) : RowFinite (M ⊗ₖ N) := fun p ↦
  ((hM p.1).prod (hN p.2)).subset fun _ hq ↦ ⟨left_ne_zero_of_mul hq, right_ne_zero_of_mul hq⟩

variable [DecidableEq Y]

/-- **The tensor product of two unitary matrices with finite rows**, with the entries
`M(x, x') N(y, y')`. -/
def prod : RowFiniteUnitary X × RowFiniteUnitary Y →* RowFiniteUnitary (X × Y) where
  toFun M :=
    { matrix := M.1.matrix ⊗ₖ M.2.matrix
      rowFinite := M.1.rowFinite.kronecker M.2.rowFinite
      rowFinite_conjTranspose := by
        rw [conjTranspose_kronecker]
        exact M.1.rowFinite_conjTranspose.kronecker M.2.rowFinite_conjTranspose
      mul_conjTranspose := by
        rw [conjTranspose_kronecker, finMul_kronecker M.1.rowFinite M.2.rowFinite,
          M.1.mul_conjTranspose, M.2.mul_conjTranspose, one_kronecker_one]
      conjTranspose_mul := by
        rw [conjTranspose_kronecker,
          finMul_kronecker M.1.rowFinite_conjTranspose M.2.rowFinite_conjTranspose,
          M.1.conjTranspose_mul, M.2.conjTranspose_mul, one_kronecker_one] }
  map_one' := RowFiniteUnitary.ext one_kronecker_one
  map_mul' M _ :=
    RowFiniteUnitary.ext (finMul_kronecker M.1.rowFinite M.2.rowFinite).symm

@[simp]
theorem matrix_prod (M : RowFiniteUnitary X × RowFiniteUnitary Y) :
    (prod M).matrix = M.1.matrix ⊗ₖ M.2.matrix :=
  rfl

end Prod

/-! ### The action on square-summable functions -/

/-- A finitely supported function is square summable. -/
theorem _root_.LGT.memℓp_two_of_finite {X : Type*} {f : X → ℂ} (h : (support f).Finite) :
    Memℓp f 2 :=
  (memℓp_zero h).of_exponent_ge (by simp)

/-- The conjugated row `x` of a matrix with finite rows, as a vector of `ℓ²(X, ℂ)`. -/
private def conjRow (M : RowFiniteUnitary X) (x : X) : ℓ²(X, ℂ) :=
  ⟨fun y ↦ star (M.matrix x y), memℓp_two_of_finite ((M.rowFinite x).subset fun _ hy h ↦
    hy (by simp only [h, star_zero]))⟩

private theorem conjRow_apply (M : RowFiniteUnitary X) (x y : X) :
    M.conjRow x y = star (M.matrix x y) :=
  rfl

private theorem inner_conjRow (M : RowFiniteUnitary X) (x : X) (ψ : ℓ²(X, ℂ)) :
    ⟪M.conjRow x, ψ⟫_ℂ = ∑ᶠ y, M.matrix x y * ψ y := by
  rw [lp.inner_eq_tsum, ← tsum_eq_finsum (L := .unconditional X) ((M.rowFinite x).subset
    fun y hy ↦ left_ne_zero_of_mul hy)]
  exact tsum_congr fun y ↦ by simp [conjRow_apply, mul_comm]

/-- The conjugated rows of a unitary matrix with finite rows and columns form a Hilbert basis. -/
private def rowBasis (M : RowFiniteUnitary X) : HilbertBasis X ℂ ℓ²(X, ℂ) :=
  HilbertBasis.mk (v := M.conjRow)
    (orthonormal_iff_ite.mpr fun x x' ↦ by
      rw [inner_conjRow, ← Matrix.one_apply (α := ℂ), ← M.mul_conjTranspose]
      rfl)
    (by
      rw [← (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ ℓ²(X, ℂ))).dense_span]
      refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
      rintro _ ⟨y, rfl⟩
      have hy : (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ ℓ²(X, ℂ))) y =
          ∑ x ∈ (M.rowFinite_conjTranspose y).toFinset, M.matrix x y • M.conjRow x := by
        refine lp.ext (funext fun z ↦ ?_)
        have h1 : (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ ℓ²(X, ℂ))) y =
            lp.single 2 y (1 : ℂ) := by
          rw [← HilbertBasis.repr_symm_single]
          rfl
        rw [h1, lp.single_apply, lp.coeFn_sum, Finset.sum_apply]
        have h2 : finMul M.matrixᴴ M.matrix z y = _ := congrFun (congrFun M.conjTranspose_mul z) y
        rw [finMul, finsum_eq_sum_of_support_subset _
          (s := (M.rowFinite_conjTranspose y).toFinset)] at h2
        · refine Eq.trans ?_ (h2.symm.trans (Finset.sum_congr rfl fun x _ ↦ ?_))
          · rw [Matrix.one_apply, Pi.single_apply]
          · rw [lp.coeFn_smul, Pi.smul_apply, conjRow_apply, smul_eq_mul, mul_comm]
            rfl
        · intro x hx
          rw [Set.Finite.coe_toFinset]
          exact fun h ↦ right_ne_zero_of_mul hx (star_eq_zero.mp h)
      rw [hy]
      exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨x, rfl⟩))

private theorem rowBasis_repr_apply (M : RowFiniteUnitary X) (ψ : ℓ²(X, ℂ)) (x : X) :
    M.rowBasis.repr ψ x = ∑ᶠ y, M.matrix x y * ψ y := by
  rw [HilbertBasis.repr_apply_apply, rowBasis, HilbertBasis.coe_mk, inner_conjRow]

/-- **The action of the unitary matrices with finite rows and columns on `ℓ²(X, ℂ)`**, by linear
isometries onto: `(M ψ)(x) = Σ_y M_{xy} ψ(y)` (`LGT.RowFiniteUnitary.l2_apply`). -/
def l2 : RowFiniteUnitary X →* (ℓ²(X, ℂ) ≃ₗᵢ[ℂ] ℓ²(X, ℂ)) where
  toFun M := M.rowBasis.repr
  map_one' := LinearIsometryEquiv.ext fun ψ ↦ lp.ext (funext fun x ↦ by
    rw [rowBasis_repr_apply, matrix_one, finsum_eq_single _ x fun y hy ↦ by
      rw [one_apply_ne' hy, zero_mul], one_apply_eq, one_mul]
    rfl)
  map_mul' M N := LinearIsometryEquiv.ext fun ψ ↦ lp.ext (funext fun x ↦ by
    rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, rowBasis_repr_apply,
      rowBasis_repr_apply, matrix_mul,
      finsum_finMul_mul M.rowFinite N.rowFinite]
    simp only [rowBasis_repr_apply])

/-- **The values of `M ψ`** are the finite sums `Σ_y M_{xy} ψ(y)`. -/
theorem l2_apply (M : RowFiniteUnitary X) (ψ : ℓ²(X, ℂ)) (x : X) :
    l2 M ψ x = ∑ᶠ y, M.matrix x y * ψ y :=
  M.rowBasis_repr_apply ψ x

end RowFiniteUnitary

/-! ### Vectors given by finitely many coefficients -/

section ToL2

variable {X M : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis X ℂ M)

/-- **The square-summable function of the coefficients** of a vector in a basis `b` of any size. -/
def toL2 : M →ₗ[ℂ] ℓ²(X, ℂ) where
  toFun u := ⟨fun x ↦ b.repr u x, memℓp_two_of_finite (by
    rw [Finsupp.fun_support_eq]
    exact Finset.finite_toSet _)⟩
  map_add' u v := lp.ext (funext fun x ↦ by
    simp only [map_add, Finsupp.add_apply, lp.coeFn_add]
    rfl)
  map_smul' c u := lp.ext (funext fun x ↦ by simp)

@[simp]
theorem toL2_apply (u : M) (x : X) : toL2 b u x = b.repr u x :=
  rfl

theorem toL2_injective : Injective (toL2 b) := fun _ _ h ↦
  b.repr.injective (Finsupp.ext fun x ↦ congrFun (congrArg (fun ψ : ℓ²(X, ℂ) ↦ ⇑ψ) h) x)

/-- **The coefficients preserve the inner product** in which the basis is orthonormal. -/
theorem inner_toL2 (u v : M) : ⟪toL2 b u, toL2 b v⟫_ℂ = ManyBody.basisInner b u v := by
  rw [lp.inner_eq_tsum, ManyBody.basisInner_eq_sum b subset_rfl, tsum_eq_sum]
  · exact Finset.sum_congr rfl fun x _ ↦ by simp [mul_comm]
  · intro x hx
    rw [Finsupp.notMem_support_iff] at hx
    simp [hx]

/-- **The vectors with finitely many coefficients are dense** in `ℓ²(X, ℂ)`: the Hilbert space is
the completion of the space with the basis `b`. -/
theorem denseRange_toL2 : DenseRange (toL2 b) := by
  classical
  have h : (⊤ : Submodule ℂ ℓ²(X, ℂ)) ≤ (LinearMap.range (toL2 b)).topologicalClosure := by
    rw [← (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ ℓ²(X, ℂ))).dense_span]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨x, rfl⟩
    refine ⟨b x, ?_⟩
    rw [← HilbertBasis.repr_symm_single]
    refine lp.ext (funext fun y ↦ ?_)
    rw [toL2_apply, b.repr_self, Finsupp.single_apply]
    exact (if_congr eq_comm rfl rfl).trans (Pi.single_apply x (1 : ℂ) y).symm
  exact fun ψ ↦ h (Submodule.mem_top (x := ψ))

end ToL2

end LGT

end
