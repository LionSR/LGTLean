/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import QICLean.Algebra.Unitary.SingletMatrix

/-!
# The irreducible representations of `SU(2)` on homogeneous polynomials

The representation of spin `j = k/2` is realized on the homogeneous polynomials of degree `k` in
two variables, with the basis of monomials `x₀^{k-i} x₁^i`, `i = 0, …, k`. A `2 × 2` matrix `M`
acts by the linear substitution `p(x) ↦ p(Mᵀ x)`; on degree one this is `M` itself.

This file provides the matrices of linear maps between spaces of homogeneous polynomials in the
monomial bases, the substitution action and the representation matrices `rep k M`, which form a
homomorphism in `M`, and the Clebsch–Gordan maps between consecutive degrees with their
equivariance.

Nothing here mentions gauge theory, so by the layering rule of this library the file belongs in
QICLean (under `QICLean/Representation/`); it stays here while its interface is used only by
`LGT.SU2Irreps.coupling`, and moves to QICLean with the normalized Clebsch–Gordan coefficients
(`docs/paper-gaps/su2_monomial_coupling.tex`), in a QICLean release followed by the TNLean pin.

## Main definitions

* `LGT.SU2Irreps.mono` — the monomial `x₀^{k-i} x₁^i`.
* `LGT.SU2Irreps.mat` — the matrix of a linear map from degree `k` to degree `l`.
* `LGT.SU2Irreps.subst` — the substitution `p(x) ↦ p(A x)`.
* `LGT.SU2Irreps.rep` — the matrix of `p ↦ p(Mᵀ x)` on degree `k`.

## Main results

* `LGT.SU2Irreps.eq_sum_mono` — a homogeneous polynomial in the monomial basis.
* `LGT.SU2Irreps.mat_comp` — matrices of composed maps multiply.
* `LGT.SU2Irreps.rep_mul`, `LGT.SU2Irreps.rep_one` — `rep k` is multiplicative.
* `LGT.SU2Irreps.rep_zero` — the representation of spin `0` is trivial.
-/

open MvPolynomial
open scoped Matrix

noncomputable section

namespace LGT

namespace SU2Irreps

/-- The polynomials in two variables. -/
abbrev Poly := MvPolynomial (Fin 2) ℂ

/-- The exponent of the monomial `x₀^{k-i} x₁^i`. -/
def expo (k : ℕ) (i : Fin (k + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) (k - (i : ℕ)) + Finsupp.single (1 : Fin 2) (i : ℕ)

/-- The monomial `x₀^{k-i} x₁^i`. -/
def mono (k : ℕ) (i : Fin (k + 1)) : Poly :=
  monomial (expo k i) 1

theorem expo_apply_zero (k : ℕ) (i : Fin (k + 1)) : expo k i 0 = k - i := by
  simp [expo]

theorem expo_apply_one (k : ℕ) (i : Fin (k + 1)) : expo k i 1 = i := by
  simp [expo]

theorem degree_eq (s : Fin 2 →₀ ℕ) : s.degree = s 0 + s 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem degree_expo (k : ℕ) (i : Fin (k + 1)) : (expo k i).degree = k := by
  rw [degree_eq, expo_apply_zero, expo_apply_one]
  omega

theorem expo_injective (k : ℕ) : Function.Injective (expo k) := fun i j h ↦ by
  have := congrArg (fun s ↦ s 1) h
  simp only [expo_apply_one] at this
  exact Fin.ext this

/-- The exponent of degree `k` with second entry `s 1`. -/
theorem expo_of_degree {k : ℕ} {s : Fin 2 →₀ ℕ} (hs : s.degree = k) :
    expo k ⟨s 1, by rw [degree_eq] at hs; omega⟩ = s := by
  rw [degree_eq] at hs
  ext a
  fin_cases a
  · simp only [Fin.zero_eta, expo_apply_zero]
    omega
  · simp [expo_apply_one]

theorem isHomogeneous_mono (k : ℕ) (i : Fin (k + 1)) : (mono k i).IsHomogeneous k :=
  isHomogeneous_monomial _ (degree_expo k i)

theorem coeff_mono (k l : ℕ) (i : Fin (k + 1)) (i' : Fin (l + 1)) :
    (mono k i).coeff (expo l i') = if expo k i = expo l i' then 1 else 0 := by
  simp [mono, coeff_monomial]

/-- **A homogeneous polynomial in the monomial basis.** -/
theorem eq_sum_mono {k : ℕ} {p : Poly} (hp : p.IsHomogeneous k) :
    p = ∑ i, p.coeff (expo k i) • mono k i := by
  ext t
  simp only [coeff_sum, AddMonoidAlgebra.coeff_smul_apply, mono, coeff_monomial, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  by_cases ht : t.degree = k
  · rw [Finset.sum_eq_single ⟨t 1, by rw [degree_eq] at ht; omega⟩, expo_of_degree ht]
    · simp
    · intro i _ hi
      refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ hi
      rw [← expo_of_degree ht] at h
      exact expo_injective k h
    · simp
  · rw [hp.coeff_eq_zero ht]
    refine (Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_).symm
    exact absurd (h ▸ degree_expo k i) ht

/-- The matrix of a linear map from degree `k` to degree `l` in the monomial bases. -/
def mat (l k : ℕ) (L : Poly →ₗ[ℂ] Poly) : Matrix (Fin (l + 1)) (Fin (k + 1)) ℂ :=
  Matrix.of fun i' i ↦ (L (mono k i)).coeff (expo l i')

theorem mat_apply (l k : ℕ) (L : Poly →ₗ[ℂ] Poly) (i' : Fin (l + 1)) (i : Fin (k + 1)) :
    mat l k L i' i = (L (mono k i)).coeff (expo l i') :=
  rfl

/-- A linear map sending degree `k` to degree `l`. -/
def MapsDeg (k l : ℕ) (L : Poly →ₗ[ℂ] Poly) : Prop :=
  ∀ p : Poly, p.IsHomogeneous k → (L p).IsHomogeneous l

/-- **Matrices of composed maps multiply.** -/
theorem mat_comp {k l r : ℕ} {L L' : Poly →ₗ[ℂ] Poly} (hL : MapsDeg k l L) :
    mat r k (L' ∘ₗ L) = mat r l L' * mat l k L := by
  ext i'' i
  rw [mat_apply, LinearMap.comp_apply, eq_sum_mono (hL _ (isHomogeneous_mono k i)), map_sum,
    coeff_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mat_apply, mat_apply, mul_comm]

theorem mat_add (l k : ℕ) (L L' : Poly →ₗ[ℂ] Poly) :
    mat l k (L + L') = mat l k L + mat l k L' := by
  ext i' i
  simp [mat_apply]

theorem mat_smul (l k : ℕ) (c : ℂ) (L : Poly →ₗ[ℂ] Poly) : mat l k (c • L) = c • mat l k L := by
  ext i' i
  simp [mat_apply]

theorem mat_sum {ι : Type*} (s : Finset ι) (l k : ℕ) (L : ι → Poly →ₗ[ℂ] Poly) :
    mat l k (∑ a ∈ s, L a) = ∑ a ∈ s, mat l k (L a) := by
  ext i' i
  simp [mat_apply, Matrix.sum_apply]

theorem mat_id (k : ℕ) : mat k k LinearMap.id = 1 := by
  ext i' i
  rw [mat_apply, LinearMap.id_apply, coeff_mono, Matrix.one_apply]
  exact if_congr ⟨fun h ↦ (expo_injective k h).symm, fun h ↦ h ▸ rfl⟩ rfl rfl

/-! ### The substitution action -/

/-- The substitution `p(x) ↦ p(A x)`: `x_i ↦ Σ_j A_{ij} x_j`. -/
def subst (A : Matrix (Fin 2) (Fin 2) ℂ) : Poly →ₐ[ℂ] Poly :=
  aeval fun i ↦ ∑ j, A i j • X j

theorem subst_X (A : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    subst A (X i) = ∑ j, A i j • X j := by
  simp [subst]

theorem subst_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (subst A).comp (subst B) = subst (B * A) := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  simp only [AlgHom.comp_apply, subst_X, map_sum, map_smul, Matrix.mul_apply, Finset.sum_smul,
    smul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

theorem subst_one : subst 1 = AlgHom.id ℂ Poly := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  simp [subst_X, Matrix.one_apply]

theorem isHomogeneous_subst (A : Matrix (Fin 2) (Fin 2) ℂ) {p : Poly} {k : ℕ}
    (hp : p.IsHomogeneous k) : (subst A p).IsHomogeneous k := by
  have h := hp.aeval (g := fun i ↦ ∑ j, A i j • X j) (n := 1) fun i ↦
    IsHomogeneous.sum _ _ _ fun j _ ↦ by
      rw [smul_eq_C_mul]
      exact isHomogeneous_C_mul_X _ _
  rwa [one_mul] at h

/-- The representation matrix of `M` on degree `k`: the substitution `p(x) ↦ p(Mᵀ x)`. -/
def rep (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  mat k k (subst Mᵀ).toLinearMap

theorem rep_mul (k : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    rep k (M * N) = rep k M * rep k N := by
  rw [rep, rep, rep, ← mat_comp (L := (subst Nᵀ).toLinearMap)
    fun p hp ↦ isHomogeneous_subst _ hp]
  congr 1
  rw [← AlgHom.comp_toLinearMap, subst_mul, Matrix.transpose_mul]

theorem rep_one (k : ℕ) : rep k 1 = 1 := by
  rw [rep, Matrix.transpose_one, subst_one]
  exact mat_id k

/-- The representation of spin `0` is trivial. -/
theorem rep_zero (M : Matrix (Fin 2) (Fin 2) ℂ) : rep 0 M = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [rep, mat_apply, mono, expo]

/-! ### Maps preserving every degree -/

/-- For a map preserving every degree, the coefficients of degree `r` of `L' q` depend only on the
component of degree `r` of `q`. -/
theorem coeff_eq_coeff_homogeneousComponent {L' : Poly →ₗ[ℂ] Poly} (hL' : ∀ s, MapsDeg s s L')
    (q : Poly) {r : ℕ} {t : Fin 2 →₀ ℕ} (ht : t.degree = r) :
    (L' q).coeff t = (L' (homogeneousComponent r q)).coeff t := by
  conv_lhs => rw [← sum_homogeneousComponent q]
  rw [map_sum, coeff_sum, Finset.sum_eq_single r]
  · intro s _ hs
    exact (hL' s _ (homogeneousComponent_isHomogeneous s q)).coeff_eq_zero (ht ▸ Ne.symm hs)
  · intro hr
    rw [homogeneousComponent_eq_zero (h := by simpa using hr), map_zero]
    simp

/-- **Matrices of composed maps multiply**, when the outer map preserves every degree. -/
theorem mat_comp_left {k r : ℕ} {L L' : Poly →ₗ[ℂ] Poly} (hL' : ∀ s, MapsDeg s s L') :
    mat r k (L' ∘ₗ L) = mat r r L' * mat r k L := by
  ext i'' i
  rw [mat_apply, LinearMap.comp_apply,
    coeff_eq_coeff_homogeneousComponent hL' _ (degree_expo r i''),
    eq_sum_mono (homogeneousComponent_isHomogeneous r (L (mono k i))), map_sum, coeff_sum,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  simp only [map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_homogeneousComponent,
    degree_expo, ↓reduceIte, mat_apply, mul_comm]

theorem mapsDeg_subst (A : Matrix (Fin 2) (Fin 2) ℂ) (s : ℕ) :
    MapsDeg s s (subst A).toLinearMap :=
  fun _ hp ↦ isHomogeneous_subst A hp

theorem mat_mul_rep {l k : ℕ} (L : Poly →ₗ[ℂ] Poly) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    mat l k L * rep k M = mat l k (L ∘ₗ (subst Mᵀ).toLinearMap) :=
  (mat_comp (mapsDeg_subst _ k)).symm

theorem rep_mul_mat {l k : ℕ} (L : Poly →ₗ[ℂ] Poly) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    rep l M * mat l k L = mat l k ((subst Mᵀ).toLinearMap ∘ₗ L) :=
  (mat_comp_left (mapsDeg_subst _)).symm

/-! ### Linear forms and the chain rule -/

/-- The linear form `Σ_j B_{mj} x_j`. -/
def linX (B : Matrix (Fin 2) (Fin 2) ℂ) (m : Fin 2) : Poly :=
  ∑ j, B m j • X j

/-- Two matrix-weighted sums compose to the sum weighted by the product matrix. -/
theorem sum_smul_sum_smul {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (B C : Matrix (Fin 2) (Fin 2) ℂ) (F : Fin 2 → M) (m : Fin 2) :
    ∑ j, B m j • ∑ i, C j i • F i = ∑ i, (B * C) m i • F i := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem subst_linX (A B : Matrix (Fin 2) (Fin 2) ℂ) (m : Fin 2) :
    subst A (linX B m) = linX (B * A) m := by
  simp only [linX, map_sum, map_smul, subst_X]
  exact sum_smul_sum_smul B A X m

theorem pderiv_linX (B : Matrix (Fin 2) (Fin 2) ℂ) (m n : Fin 2) :
    pderiv m (linX B n) = C (B n m) := by
  fin_cases m <;> simp [linX, pderiv_X, smul_eq_C_mul]

/-- **The chain rule**: `∂_m p(A x) = Σ_i A_{im} (∂_i p)(A x)`. -/
theorem pderiv_subst (A : Matrix (Fin 2) (Fin 2) ℂ) (m : Fin 2) (p : Poly) :
    pderiv m (subst A p) = ∑ i, Aᵀ m i • subst A (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [map_add, hp, hq, smul_add, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have hX : subst A (X n) = linX A n := subst_X A n
    simp only [map_mul, pderiv_mul, hp, hX, pderiv_linX, pderiv_X, map_add, smul_add,
      Finset.sum_add_distrib, Finset.sum_mul, smul_mul_assoc]
    congr 1
    fin_cases n <;> simp [Pi.single_apply, smul_eq_C_mul, mul_comm]

/-! ### The Clebsch–Gordan maps of `V_k ⊗ ℂ² → V_{k ± 1}` -/

/-- The antisymmetric form `ε = [[0, 1], [-1, 0]]`, the transpose of the singlet matrix
`Matrix.singletY` of QICLean. -/
def eps : Matrix (Fin 2) (Fin 2) ℂ := Matrix.singletYᵀ

/-- `Aᵀ ε A = det A • ε`. -/
theorem transpose_mul_eps_mul (A : Matrix (Fin 2) (Fin 2) ℂ) : Aᵀ * eps * A = A.det • eps := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eps, Matrix.singletY, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

/-- `A ε Aᵀ = det A • ε`. -/
theorem mul_eps_mul_transpose (A : Matrix (Fin 2) (Fin 2) ℂ) : A * eps * Aᵀ = A.det • eps := by
  simpa using transpose_mul_eps_mul Aᵀ

/-- The map `p ↦ ∂_m p + (ε x)_m p`, from degree `k` to degrees `k - 1` and `k + 1`; its blocks
are the intertwiners of the left factor of the link variable. -/
def phiMap (m : Fin 2) : Poly →ₗ[ℂ] Poly :=
  (pderiv m).toLinearMap + LinearMap.mulLeft ℂ (linX eps m)

/-- The map `p ↦ x_m p + Σ_j ε_{mj} ∂_j p`, from degree `k` to degrees `k + 1` and `k - 1`; its
blocks are the intertwiners of the right factor of the link variable. -/
def psiMap (m : Fin 2) : Poly →ₗ[ℂ] Poly :=
  LinearMap.mulLeft ℂ (X m) + ∑ j, eps m j • (pderiv j).toLinearMap

theorem phiMap_apply (m : Fin 2) (p : Poly) : phiMap m p = pderiv m p + linX eps m * p :=
  rfl

theorem psiMap_apply (m : Fin 2) (p : Poly) :
    psiMap m p = X m * p + ∑ j, eps m j • pderiv j p := by
  simp [psiMap]

/-- **Equivariance of `phiMap`**: `Φ_m(p(Ax)) = Σ_i A_{im} (Φ_i p)(Ax)` for `det A = 1`. -/
theorem phiMap_subst {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det = 1) (m : Fin 2) (p : Poly) :
    phiMap m (subst A p) = ∑ i, Aᵀ m i • subst A (phiMap i p) := by
  have hlin : ∑ i, Aᵀ m i • linX (eps * A) i = linX eps m := by
    simp only [linX]
    rw [sum_smul_sum_smul, ← Matrix.mul_assoc, transpose_mul_eps_mul, hA, one_smul]
  simp only [phiMap_apply, map_add, map_mul, subst_linX, pderiv_subst, smul_add,
    Finset.sum_add_distrib, ← smul_mul_assoc, ← Finset.sum_mul, hlin]

/-- **Equivariance of `psiMap`**: `(Ψ_m p)(Ax) = Σ_i A_{mi} Ψ_i(p(Ax))` for `det A = 1`. -/
theorem psiMap_subst {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det = 1) (m : Fin 2) (p : Poly) :
    subst A (psiMap m p) = ∑ i, A m i • psiMap i (subst A p) := by
  simp only [psiMap_apply, map_add, map_mul, map_sum, map_smul, subst_X, pderiv_subst, smul_add,
    Finset.sum_add_distrib, sum_smul_sum_smul (F := fun l ↦ subst A (pderiv l p))]
  rw [← Matrix.mul_assoc, mul_eps_mul_transpose, hA, one_smul, ← linX]
  congr 1
  simp only [← smul_mul_assoc, ← Finset.sum_mul, linX]

end SU2Irreps

end LGT
