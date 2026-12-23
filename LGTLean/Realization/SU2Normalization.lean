/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.SU2Coupling
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import QICLean.Analysis.Real.ComplexSqrt

/-!
# The normalized untruncated `SU(2)` link is invertible

The link variable of the fundamental representation of `SU(2)` in the representation basis is,
on functions on the group, the operator of multiplication by the matrix element `U_{mm'}(g)`
(arXiv:1409.3085v2, Proposition 3 and lines 460–493). The relations of `SU(2)` that make the
untruncated link invertible are `Σ_{ab} ε_{ab} U_{am'} U_{bm''} = ε_{m'm''}` and
`Σ_{ab} ε_{ab} U_{m'a} U_{m''b} = ε_{m'm''}`, that is `Uᵀ ε U = U ε Uᵀ = ε`, the statement
`det U = 1` read both ways. With the reverse link variable `U' = ε U εᵀ` they give `U U' = 1` and
`U' U = 1`.

For the coupling of `LGT.SU2Irreps.coupling` these relations hold after one rescaling: the left
factors of the blocks between `k` and `k + 1` are multiplied by `1 / √((k + 1)(k + 2))`
(`LGT.SU2Irreps.weight`); only the product of the two weights matters here, and their symmetry makes
the reverse link the adjoint (`LGTLean/Realization/SU2Unitarity.lean`). The proof reduces each
relation to the antisymmetrized composites of the intertwiners `Φ_m` and `Ψ_m` on homogeneous
polynomials: by Euler's identity, `Σ_{ab} ε_{ab} Φ_b Φ_a` and `Σ_{ab} ε_{ab} Ψ_a Ψ_b` are the
scalars `-k` and `k + 2` on the two sides of the block `k`, and the difference of the two orders of
`∂` and multiplication by a linear form is the scalar `(k + 1) ε_{m'm''}`.

**Scope restriction (normalization and basis):** the coupling is that of
`LGT.SU2Irreps.coupling`, in the monomial bases of the spaces of homogeneous polynomials, which
are not orthonormal; the reverse link variable is therefore the inverse of the link variable, not
its adjoint, and the rescaling is not the Clebsch–Gordan normalization of the source. See
`docs/paper-gaps/su2_monomial_coupling.tex`.

The lemmas on maps between spaces of homogeneous polynomials mention no gauge theory and belong
in QICLean; they move there together with `LGT.SU2Irreps`.

## Main definitions

* `LGT.SU2Irreps.weight` — the rescaling of the blocks.
* `LGT.SU2Irreps.normCoupling` — the rescaled coupling over all spins.

## Main results

* `LGT.SU2Irreps.sum_eps_U_mul_U` — `Σ_{ab} ε_{ab} U_{am'} U_{bm''} = ε_{m'm''}`.
* `LGT.SU2Irreps.sum_eps_U_mul_U'` — `Σ_{ab} ε_{ab} U_{m'a} U_{m''b} = ε_{m'm''}`.
* `LGT.SU2Irreps.normCoupling_Urev` — the reverse link variable is `ε U εᵀ`.
* `LGT.SU2Irreps.normCoupling_isInvertible` — `U U' = U' U = 1`.
* `LGT.SU2Irreps.normCoupling_transpose_isInvertible` — the same for the transposed matrices.
* `LGT.SU2Irreps.normCoupling_φ_zero_zero` — the link variable sends the singlet block into the
  block of spin `½`.
-/

open MvPolynomial
open scoped Matrix

noncomputable section

namespace LGT

namespace SU2Irreps

/-! ### Maps between degrees -/

theorem mapsDeg_add {k n : ℕ} {L L' : Poly →ₗ[ℂ] Poly} (hL : MapsDeg k n L)
    (hL' : MapsDeg k n L') : MapsDeg k n (L + L') :=
  fun p hp ↦ (hL p hp).add (hL' p hp)

theorem mapsDeg_smul {k n : ℕ} (c : ℂ) {L : Poly →ₗ[ℂ] Poly} (hL : MapsDeg k n L) :
    MapsDeg k n (c • L) := fun p hp ↦ by
  rw [LinearMap.smul_apply, smul_eq_C_mul]
  simpa using (isHomogeneous_C (Fin 2) c).mul (hL p hp)

theorem mapsDeg_sum {k n : ℕ} {L : Fin 2 → Poly →ₗ[ℂ] Poly} (hL : ∀ j, MapsDeg k n (L j)) :
    MapsDeg k n (∑ j, L j) := fun p hp ↦ by
  rw [LinearMap.sum_apply]
  exact IsHomogeneous.sum _ _ _ fun j _ ↦ hL j p hp

theorem mapsDeg_comp {k n r : ℕ} {L L' : Poly →ₗ[ℂ] Poly} (hL : MapsDeg k n L)
    (hL' : MapsDeg n r L') : MapsDeg k r (L' ∘ₗ L) :=
  fun p hp ↦ hL' _ (hL p hp)

theorem isHomogeneous_linX (B : Matrix (Fin 2) (Fin 2) ℂ) (m : Fin 2) :
    (linX B m).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun j _ ↦ by
    rw [smul_eq_C_mul]
    exact isHomogeneous_C_mul_X _ _

/-- Multiplication by a polynomial homogeneous of degree one raises the degree by one. -/
theorem mapsDeg_mulLeft {q : Poly} (hq : q.IsHomogeneous 1) (k : ℕ) :
    MapsDeg k (k + 1) (LinearMap.mulLeft ℂ q) := fun p hp ↦ by
  simpa [add_comm] using hq.mul hp

theorem mapsDeg_pderiv (i : Fin 2) (k : ℕ) : MapsDeg k (k - 1) (pderiv i).toLinearMap :=
  fun _ hp ↦ hp.pderiv

/-- The `ε`-contracted gradient `Σ_j ε_{mj} ∂_j`. -/
def epsD (m : Fin 2) : Poly →ₗ[ℂ] Poly :=
  ∑ j, eps m j • (pderiv j).toLinearMap

theorem epsD_apply (m : Fin 2) (p : Poly) : epsD m p = ∑ j, eps m j • pderiv j p := by
  simp [epsD]

theorem mapsDeg_epsD (m : Fin 2) (k : ℕ) : MapsDeg k (k - 1) (epsD m) :=
  mapsDeg_sum fun j ↦ mapsDeg_smul _ (mapsDeg_pderiv j k)

theorem phiMap_eq (m : Fin 2) :
    phiMap m = (pderiv m).toLinearMap + LinearMap.mulLeft ℂ (linX eps m) :=
  rfl

theorem psiMap_eq (m : Fin 2) : psiMap m = LinearMap.mulLeft ℂ (X m) + epsD m :=
  rfl

/-- A map into degree `n` has no matrix elements into another degree. -/
theorem mat_eq_zero_of_mapsDeg {k n l : ℕ} {L : Poly →ₗ[ℂ] Poly} (hL : MapsDeg k n L)
    (hl : l ≠ n) : mat l k L = 0 := by
  ext i' i
  rw [mat_apply, Matrix.zero_apply]
  exact (hL _ (isHomogeneous_mono k i)).coeff_eq_zero (by rw [degree_expo]; exact hl)

/-- The product of matrices through the degree `K`, for an inner map into degree `n`. -/
theorem mat_mul_mat_of_mapsDeg {l K k n : ℕ} {L L' : Poly →ₗ[ℂ] Poly} (hL : MapsDeg k n L) :
    mat l K L' * mat K k L = if K = n then mat l k (L' ∘ₗ L) else 0 := by
  split_ifs with h
  · subst h
    exact (mat_comp hL).symm
  · rw [mat_eq_zero_of_mapsDeg hL h, Matrix.mul_zero]

theorem mat_congr {l k : ℕ} {L L' : Poly →ₗ[ℂ] Poly}
    (h : ∀ p : Poly, p.IsHomogeneous k → L p = L' p) : mat l k L = mat l k L' := by
  ext i' i
  rw [mat_apply, mat_apply, h _ (isHomogeneous_mono k i)]

theorem mat_id_of_ne {l k : ℕ} (h : l ≠ k) : mat l k LinearMap.id = 0 :=
  mat_eq_zero_of_mapsDeg (fun _ hp ↦ hp) h

/-! ### Pointwise identities on homogeneous polynomials -/

/-- Euler's identity in two variables. -/
theorem euler {p : Poly} {k : ℕ} (hp : p.IsHomogeneous k) :
    X 0 * pderiv 0 p + X 1 * pderiv 1 p = (k : Poly) * p := by
  have h := hp.sum_X_mul_pderiv
  rw [Fin.sum_univ_two, nsmul_eq_mul] at h
  exact h

theorem pderiv_eq_zero_of_isHomogeneous_zero {p : Poly} (hp : p.IsHomogeneous 0) (i : Fin 2) :
    pderiv i p = 0 := by
  rw [eq_sum_mono hp]
  simp [mono, expo]

theorem eps_apply_zero_zero : eps 0 0 = 0 := by simp [eps, Matrix.singletY]
theorem eps_apply_zero_one : eps 0 1 = 1 := by simp [eps, Matrix.singletY]
theorem eps_apply_one_zero : eps 1 0 = -1 := by simp [eps, Matrix.singletY]
theorem eps_apply_one_one : eps 1 1 = 0 := by simp [eps, Matrix.singletY]

theorem linX_eps_zero : linX eps 0 = X 1 := by
  simp [linX, eps_apply_zero_zero, eps_apply_zero_one]

theorem linX_eps_one : linX eps 1 = -X 0 := by
  simp [linX, eps_apply_one_zero, eps_apply_one_one]

/-- `Σ_{ab} ε_{ab} Φ_b ∂_a = -E`, the Euler operator with a sign. -/
theorem sum_eps_phiMap_pderiv {p : Poly} {k : ℕ} (hp : p.IsHomogeneous k) :
    ∑ a, ∑ b, eps a b • phiMap b (pderiv a p) = -(k : ℂ) • p := by
  have h := euler hp
  simp [Fin.sum_univ_two, eps_apply_zero_one, eps_apply_one_zero, eps_apply_zero_zero,
    eps_apply_one_one, phiMap_apply, linX_eps_zero, linX_eps_one, smul_eq_C_mul,
    pderiv_comm 1 0 p, map_natCast]
  linear_combination (-1 : Poly) * h

/-- `Σ_{ab} ε_{ab} Φ_b (εx)_a = 2 + E`. -/
theorem sum_eps_phiMap_linX {p : Poly} {k : ℕ} (hp : p.IsHomogeneous k) :
    ∑ a, ∑ b, eps a b • phiMap b (linX eps a * p) = ((k : ℂ) + 2) • p := by
  have h := euler hp
  simp [Fin.sum_univ_two, eps_apply_zero_one, eps_apply_one_zero, eps_apply_zero_zero,
    eps_apply_one_one, phiMap_apply, linX_eps_zero, linX_eps_one, smul_eq_C_mul,
    pderiv_X, map_natCast, map_ofNat]
  linear_combination h

/-- `Σ_{ab} ε_{ab} Ψ_a x_b = 2 + E`. -/
theorem sum_eps_psiMap_X {p : Poly} {k : ℕ} (hp : p.IsHomogeneous k) :
    ∑ a, ∑ b, eps a b • psiMap a (X b * p) = ((k : ℂ) + 2) • p := by
  have h := euler hp
  simp [Fin.sum_univ_two, eps_apply_zero_one, eps_apply_one_zero, eps_apply_zero_zero,
    eps_apply_one_one, psiMap_apply, smul_eq_C_mul, pderiv_X, map_natCast,
    map_ofNat]
  linear_combination h

/-- `Σ_{ab} ε_{ab} Ψ_a (ε∂)_b = -E`. -/
theorem sum_eps_psiMap_epsD {p : Poly} {k : ℕ} (hp : p.IsHomogeneous k) :
    ∑ a, ∑ b, eps a b • psiMap a (epsD b p) = -(k : ℂ) • p := by
  have h := euler hp
  simp [Fin.sum_univ_two, eps_apply_zero_one, eps_apply_one_zero, eps_apply_zero_zero,
    eps_apply_one_one, psiMap_apply, epsD_apply, smul_eq_C_mul, pderiv_comm 1 0 p,
    map_natCast]
  linear_combination (-1 : Poly) * h

/-- `(ε∂)_{m'} x_{m''} - x_{m'} (ε∂)_{m''} = ε_{m'm''} (1 + E)`. -/
theorem epsD_X_sub {p : Poly} {k : ℕ} (hp : p.IsHomogeneous k) (m' m'' : Fin 2) :
    epsD m' (X m'' * p) - X m' * epsD m'' p = (eps m' m'' * ((k : ℂ) + 1)) • p := by
  have h := euler hp
  fin_cases m' <;> fin_cases m'' <;>
    simp only [Fin.zero_eta, Fin.isValue, epsD_apply, Derivation.leibniz, smul_eq_mul, pderiv_X,
      smul_add, smul_eq_C_mul, Fin.sum_univ_two, eps_apply_zero_zero, C_0, zero_mul,
      Pi.single_eq_same, mul_one, add_zero, eps_apply_zero_one, C_1, one_mul, ne_eq, zero_ne_one,
      not_false_eq_true, Pi.single_eq_of_ne, mul_zero, zero_add, sub_self, zero_smul, Fin.mk_one,
      one_ne_zero, eps_apply_one_zero, map_neg, neg_mul, eps_apply_one_one, mul_neg,
      sub_neg_eq_add, C_add, map_natCast, neg_add_rev] <;>
    first | linear_combination h | linear_combination -h

/-- `∂_{m''} (εx)_{m'} - (εx)_{m''} ∂_{m'} = ε_{m'm''} (1 + E)`. -/
theorem pderiv_linX_sub {p : Poly} {k : ℕ} (hp : p.IsHomogeneous k) (m' m'' : Fin 2) :
    pderiv m'' (linX eps m' * p) - linX eps m'' * pderiv m' p =
      (eps m' m'' * ((k : ℂ) + 1)) • p := by
  have h := euler hp
  fin_cases m' <;> fin_cases m'' <;>
    simp only [Fin.zero_eta, Fin.isValue, linX_eps_zero, Derivation.leibniz, smul_eq_mul,
      pderiv_X, ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, mul_zero, add_zero,
      sub_self, eps_apply_zero_zero, zero_mul, zero_smul, Fin.mk_one, Pi.single_eq_same, mul_one,
      linX_eps_one, neg_mul, sub_neg_eq_add, eps_apply_zero_one, one_mul, smul_eq_C_mul, C_add,
      map_natCast, C_1, map_neg, neg_add_rev, eps_apply_one_zero, zero_ne_one,
      eps_apply_one_one] <;>
    first | linear_combination h | linear_combination -h

/-! ### Matrices of composites through an intermediate degree -/

theorem mat_sub (l k : ℕ) (L L' : Poly →ₗ[ℂ] Poly) :
    mat l k (L - L') = mat l k L - mat l k L' := by
  ext i' i
  simp [mat_apply]

theorem mat_zero (l k : ℕ) : mat l k 0 = 0 := by
  ext i' i
  simp [mat_apply]

theorem mat_comp_pderiv_zero {l : ℕ} (L : Poly →ₗ[ℂ] Poly) (i : Fin 2) :
    mat l 0 (L ∘ₗ (pderiv i).toLinearMap) = 0 := by
  rw [mat_congr (L' := 0) fun p hp ↦ by simp [pderiv_eq_zero_of_isHomogeneous_zero hp],
    mat_zero]

theorem mat_comp_epsD_zero {l : ℕ} (L : Poly →ₗ[ℂ] Poly) (i : Fin 2) :
    mat l 0 (L ∘ₗ epsD i) = 0 := by
  rw [mat_congr (L' := 0) fun p hp ↦ by
      simp [epsD_apply, pderiv_eq_zero_of_isHomogeneous_zero hp],
    mat_zero]

/-- Two lowering maps leave no diagonal matrix elements. -/
theorem mat_lower_lower {J : ℕ} {L L' : Poly →ₗ[ℂ] Poly} (hL : ∀ k, MapsDeg k (k - 1) L)
    (hL' : ∀ k, MapsDeg k (k - 1) L') (h0 : mat J 0 (L' ∘ₗ L) = 0 ∨ J ≠ 0) :
    mat J J (L' ∘ₗ L) = 0 := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · rcases h0 with h0 | h0
    · exact h0
    · exact absurd rfl h0
  · exact mat_eq_zero_of_mapsDeg (mapsDeg_comp (hL J) (hL' (J - 1))) (by omega)

/-- Two raising maps leave no diagonal matrix elements. -/
theorem mat_raise_raise {J : ℕ} {q q' : Poly} (hq : q.IsHomogeneous 1)
    (hq' : q'.IsHomogeneous 1) :
    mat J J (LinearMap.mulLeft ℂ q' ∘ₗ LinearMap.mulLeft ℂ q) = 0 :=
  mat_eq_zero_of_mapsDeg (mapsDeg_comp (mapsDeg_mulLeft hq J) (mapsDeg_mulLeft hq' (J + 1)))
    (by omega)

theorem isHomogeneous_X' (i : Fin 2) : (X i : Poly).IsHomogeneous 1 :=
  isHomogeneous_X ℂ i

/-- **The antisymmetrized left factors** through the degree `K`: on degree `L` they are the
scalar `-L` through `L - 1` and `L + 2` through `L + 1`. -/
theorem sum_eps_mat_phiMap (J K L : ℕ) :
    ∑ a, ∑ b, eps a b • (mat J K (phiMap b) * mat K L (phiMap a)) =
      ((if K = L - 1 then -(L : ℂ) else 0) + (if K = L + 1 then (L : ℂ) + 2 else 0)) •
        mat J L LinearMap.id := by
  have hd : ∀ a b, mat J K (phiMap b) * mat K L (pderiv a).toLinearMap =
      if K = L - 1 then mat J L (phiMap b ∘ₗ (pderiv a).toLinearMap) else 0 :=
    fun a b ↦ mat_mul_mat_of_mapsDeg (mapsDeg_pderiv a L)
  have hm : ∀ a b, mat J K (phiMap b) * mat K L (LinearMap.mulLeft ℂ (linX eps a)) =
      if K = L + 1 then mat J L (phiMap b ∘ₗ LinearMap.mulLeft ℂ (linX eps a)) else 0 :=
    fun a b ↦ mat_mul_mat_of_mapsDeg (mapsDeg_mulLeft (isHomogeneous_linX eps a) L)
  have e1 : ∑ a, ∑ b, eps a b • mat J L (phiMap b ∘ₗ (pderiv a).toLinearMap) =
      -(L : ℂ) • mat J L LinearMap.id := by
    simp only [← mat_smul, ← mat_sum]
    exact mat_congr fun p hp ↦ by
      simpa [LinearMap.sum_apply] using sum_eps_phiMap_pderiv hp
  have e2 : ∑ a, ∑ b, eps a b • mat J L (phiMap b ∘ₗ LinearMap.mulLeft ℂ (linX eps a)) =
      ((L : ℂ) + 2) • mat J L LinearMap.id := by
    simp only [← mat_smul, ← mat_sum]
    exact mat_congr fun p hp ↦ by
      simpa [LinearMap.sum_apply] using sum_eps_phiMap_linX hp
  conv_lhs => enter [2, a, 2, b]; rw [phiMap_eq a, mat_add, Matrix.mul_add, hd, hm]
  by_cases h1 : K = L - 1 <;> by_cases h2 : K = L + 1
  · omega
  · simp only [h2, ite_false, add_zero]
    simp only [h1, ite_true, e1]
  · simp only [h1, ite_false, zero_add]
    simp only [h2, ite_true, e2]
  · simp [h1, h2]

/-- **The antisymmetrized right factors** through the degree `K`: on degree `J` they are the
scalar `J + 2` through `J + 1` and `-J` through `J - 1`. -/
theorem sum_eps_mat_psiMap (J K L : ℕ) :
    ∑ a, ∑ b, eps a b • (mat L K (psiMap a) * mat K J (psiMap b)) =
      ((if K = J - 1 then -(J : ℂ) else 0) + (if K = J + 1 then (J : ℂ) + 2 else 0)) •
        mat L J LinearMap.id := by
  have hx : ∀ a b, mat L K (psiMap a) * mat K J (LinearMap.mulLeft ℂ (X b)) =
      if K = J + 1 then mat L J (psiMap a ∘ₗ LinearMap.mulLeft ℂ (X b)) else 0 :=
    fun a b ↦ mat_mul_mat_of_mapsDeg (mapsDeg_mulLeft (isHomogeneous_X' b) J)
  have he : ∀ a b, mat L K (psiMap a) * mat K J (epsD b) =
      if K = J - 1 then mat L J (psiMap a ∘ₗ epsD b) else 0 :=
    fun a b ↦ mat_mul_mat_of_mapsDeg (mapsDeg_epsD b J)
  have e1 : ∑ a, ∑ b, eps a b • mat L J (psiMap a ∘ₗ epsD b) =
      -(J : ℂ) • mat L J LinearMap.id := by
    simp only [← mat_smul, ← mat_sum]
    exact mat_congr fun p hp ↦ by
      simpa [LinearMap.sum_apply] using sum_eps_psiMap_epsD hp
  have e2 : ∑ a, ∑ b, eps a b • mat L J (psiMap a ∘ₗ LinearMap.mulLeft ℂ (X b)) =
      ((J : ℂ) + 2) • mat L J LinearMap.id := by
    simp only [← mat_smul, ← mat_sum]
    exact mat_congr fun p hp ↦ by
      simpa [LinearMap.sum_apply] using sum_eps_psiMap_X hp
  conv_lhs => enter [2, a, 2, b]; rw [psiMap_eq b, mat_add, Matrix.mul_add, hx, he]
  by_cases h1 : K = J - 1 <;> by_cases h2 : K = J + 1
  · omega
  · simp only [h2, ite_false, zero_add, add_zero]
    simp only [h1, ite_true, e1]
  · simp only [h1, ite_false, zero_add, add_zero]
    simp only [h2, ite_true, e2]
  · simp [h1, h2]

/-! ### The diagonal composites -/

/-- The right factors of the link variable through `J ± 1`, back on the block `J`. -/
theorem mat_psiMap_mul_psiMap (J K : ℕ) (m' m'' : Fin 2) :
    mat J K (psiMap m') * mat K J (psiMap m'') =
      (if K = J + 1 then mat J J (epsD m' ∘ₗ LinearMap.mulLeft ℂ (X m'')) else 0) +
        (if K = J - 1 then mat J J (LinearMap.mulLeft ℂ (X m') ∘ₗ epsD m'') else 0) := by
  rw [psiMap_eq m'', mat_add, Matrix.mul_add,
    mat_mul_mat_of_mapsDeg (mapsDeg_mulLeft (isHomogeneous_X' m'') J),
    mat_mul_mat_of_mapsDeg (mapsDeg_epsD m'' J), psiMap_eq m', LinearMap.add_comp,
    LinearMap.add_comp, mat_add, mat_add,
    mat_raise_raise (isHomogeneous_X' m'') (isHomogeneous_X' m'),
    mat_lower_lower (mapsDeg_epsD m'') (mapsDeg_epsD m') (.inl (mat_comp_epsD_zero _ _)),
    zero_add, add_zero]

/-- The left factors of the link variable through `J ± 1`, back on the block `J`. -/
theorem mat_phiMap_mul_phiMap (J K : ℕ) (m' m'' : Fin 2) :
    mat J K (phiMap m'') * mat K J (phiMap m') =
      (if K = J - 1 then mat J J (LinearMap.mulLeft ℂ (linX eps m'') ∘ₗ
          (pderiv m').toLinearMap) else 0) +
        (if K = J + 1 then mat J J ((pderiv m'').toLinearMap ∘ₗ
          LinearMap.mulLeft ℂ (linX eps m')) else 0) := by
  rw [phiMap_eq m', mat_add, Matrix.mul_add, mat_mul_mat_of_mapsDeg (mapsDeg_pderiv m' J),
    mat_mul_mat_of_mapsDeg (mapsDeg_mulLeft (isHomogeneous_linX eps m') J), phiMap_eq m'',
    LinearMap.add_comp, LinearMap.add_comp, mat_add, mat_add,
    mat_lower_lower (mapsDeg_pderiv m') (mapsDeg_pderiv m'') (.inl (mat_comp_pderiv_zero _ _)),
    mat_raise_raise (isHomogeneous_linX eps m') (isHomogeneous_linX eps m''), zero_add, add_zero]

theorem mat_epsD_X_sub (J : ℕ) (m' m'' : Fin 2) :
    mat J J (epsD m' ∘ₗ LinearMap.mulLeft ℂ (X m'')) -
        mat J J (LinearMap.mulLeft ℂ (X m') ∘ₗ epsD m'') =
      (eps m' m'' * ((J : ℂ) + 1)) • 1 := by
  rw [← mat_sub, ← mat_id J, ← mat_smul]
  exact mat_congr fun p hp ↦ by simpa using epsD_X_sub hp m' m''

theorem mat_pderiv_linX_sub (J : ℕ) (m' m'' : Fin 2) :
    mat J J ((pderiv m'').toLinearMap ∘ₗ LinearMap.mulLeft ℂ (linX eps m')) -
        mat J J (LinearMap.mulLeft ℂ (linX eps m'') ∘ₗ (pderiv m').toLinearMap) =
      (eps m' m'' * ((J : ℂ) + 1)) • 1 := by
  rw [← mat_sub, ← mat_id J, ← mat_smul]
  exact mat_congr fun p hp ↦ by simpa using pderiv_linX_sub hp m' m''

/-! ### The normalized coupling -/

/-- The weight `1 / √((J + 1)(J + 2))` of the pair of blocks `J`, `J + 1`. -/
def pairWeight (J : ℕ) : ℂ :=
  Complex.invSqrt (((J : ℝ) + 1) * ((J : ℝ) + 2))

theorem pairWeight_mul_self (J : ℕ) :
    pairWeight J * pairWeight J = (((J : ℂ) + 1) * ((J : ℂ) + 2))⁻¹ := by
  rw [pairWeight, Complex.invSqrt_mul_self (by positivity)]
  push_cast; rfl

/-- The weights of the pairs of blocks: `1 / √((J + 1)(J + 2))` on both factors between `J` and
`J + 1`, and `1` otherwise. The weights are symmetric (`LGT.SU2Irreps.weight_comm`), which makes
the reverse link variable the adjoint of the link variable (`LGT.SU2Irreps.normCoupling_Urev_eq`);
invertibility needs only their products. -/
def weight (J K : ℕ) : ℂ :=
  if K = J + 1 then pairWeight J else if J = K + 1 then pairWeight K else 1

theorem weight_comm (J K : ℕ) : weight J K = weight K J := by
  unfold weight
  split_ifs <;> first | rfl | omega

theorem weight_succ_mul (J : ℕ) : weight (J + 1) J * weight J (J + 1) * ((J : ℂ) + 2) =
    ((J : ℂ) + 1)⁻¹ := by
  have h2 : ((J : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (J + 1)
  simp only [weight, show J ≠ J + 1 + 1 by omega, ite_true, ite_false, pairWeight_mul_self]
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ h2, mul_one]

theorem weight_pred_mul {J : ℕ} (hJ : J ≠ 0) :
    weight (J - 1) J * weight J (J - 1) * (J : ℂ) = ((J : ℂ) + 1)⁻¹ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ
  have h1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [Nat.succ_sub_one, weight, ite_true, show n ≠ n + 1 + 1 by omega, ite_false,
    pairWeight_mul_self, Nat.cast_succ]
  rw [show (n : ℂ) + 1 + 1 = (n : ℂ) + 2 by ring, mul_inv, mul_comm ((n : ℂ) + 1)⁻¹,
    mul_assoc, inv_mul_cancel₀ h1, mul_one]

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1)

variable (D) in
/-- **The normalized coupling of the untruncated `SU(2)` link**: the Clebsch–Gordan coupling
with the weight `1 / √((J + 1)(J + 2))` on the left factors between `J` and `J ± 1`. -/
def normCoupling : RepBasis.Coupling (d := fun k ↦ Fin (k + 1)) (irrep D) D :=
  (coupling D hD).restrict (fun _ _ ↦ True) weight

theorem normCoupling_nbr (J : ℕ) : (normCoupling D hD).nbr J = {J - 1, J + 1} :=
  rfl

theorem normCoupling_φ (m : Fin 2) (J K : ℕ) :
    (normCoupling D hD).φ m J K = weight J K • (mat J K (phiMap m))ᵀ := by
  simp [normCoupling, RepBasis.Coupling.restrict, coupling]

theorem normCoupling_ψ (m : Fin 2) (J K : ℕ) :
    (normCoupling D hD).ψ m J K = (mat K J (psiMap m))ᵀ := by
  simp [normCoupling, RepBasis.Coupling.restrict, coupling]

theorem normCoupling_φ' (m : Fin 2) (J K : ℕ) :
    (normCoupling D hD).φ' m J K = ∑ j, eps m j • (normCoupling D hD).φ j J K := by
  simp only [normCoupling, RepBasis.Coupling.restrict, ite_true]
  rw [coupling_φ', Finset.smul_sum]
  simp only [smul_comm (weight J K)]

theorem normCoupling_ψ' (m : Fin 2) (J K : ℕ) :
    (normCoupling D hD).ψ' m J K = ∑ j, eps m j • (normCoupling D hD).ψ j J K := by
  simp only [normCoupling, RepBasis.Coupling.restrict, ite_true]
  exact coupling_ψ' hD m J K

/-- On constants `Φ_m = ∂_m + (εx)_m` is multiplication by a linear form. -/
theorem mapsDeg_phiMap_zero (m : Fin 2) : MapsDeg 0 1 (phiMap m) := fun p hp ↦ by
  rw [phiMap_apply, pderiv_eq_zero_of_isHomogeneous_zero hp, zero_add]
  simpa using (isHomogeneous_linX eps m).mul hp

/-- **The link variable does not couple the singlet block to itself**: the left factor from the
block `0` to the block `0` vanishes, so `U_{mm'}` sends the singlet block into the block `1` of
spin `½`. -/
theorem normCoupling_φ_zero_zero (m : Fin 2) : (normCoupling D hD).φ m 0 0 = 0 := by
  rw [normCoupling_φ, mat_eq_zero_of_mapsDeg (mapsDeg_phiMap_zero m) zero_ne_one,
    Matrix.transpose_zero, smul_zero]

/-- The reverse link variable does not couple the singlet block to itself either. -/
theorem normCoupling_φ'_zero_zero (m : Fin 2) : (normCoupling D hD).φ' m 0 0 = 0 := by
  simp [normCoupling_φ', normCoupling_φ_zero_zero]

/-! ### `det U = 1` as an identity of operators -/

/-- Moving an antisymmetrized double sum through the sum over intermediate blocks. -/
theorem sum_sum_smul_sum_ite {M : Type*} [AddCommMonoid M] [Module ℂ M] (s : Finset ℕ)
    (P : ℕ → Prop) [DecidablePred P] (f : Fin 2 → Fin 2 → ℕ → M) :
    ∑ a, ∑ b, eps a b • ∑ K ∈ s, (if P K then f a b K else 0) =
      ∑ K ∈ s, if P K then ∑ a, ∑ b, eps a b • f a b K else 0 := by
  have h : ∀ a b, eps a b • ∑ K ∈ s, (if P K then f a b K else 0) =
      ∑ K ∈ s, if P K then eps a b • f a b K else 0 := fun a b ↦ by
    rw [Finset.smul_sum]
    simp only [smul_ite, smul_zero]
  simp only [h]
  calc _ = ∑ a, ∑ K ∈ s, ∑ b, (if P K then eps a b • f a b K else 0) :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ K ∈ s, ∑ a, ∑ b, (if P K then eps a b • f a b K else 0) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun K _ ↦ by split_ifs <;> simp

theorem mem_nbr_pred (J : ℕ) : J ∈ ({J - 1 - 1, J - 1 + 1} : Finset ℕ) := by
  rcases J with _ | J <;> simp

theorem mem_nbr_succ (J : ℕ) : J ∈ ({J + 1 - 1, J + 1 + 1} : Finset ℕ) := by
  simp

/-- The antisymmetrized left factors of the normalized coupling. -/
theorem sum_eps_normCoupling_φ (J K L : ℕ) :
    ∑ a, ∑ b, eps a b • ((normCoupling D hD).φ a K L * (normCoupling D hD).φ b J K) =
      (weight K L * weight J K *
        ((if K = L - 1 then -(L : ℂ) else 0) + (if K = L + 1 then (L : ℂ) + 2 else 0))) •
        (mat J L LinearMap.id)ᵀ := by
  rw [mul_smul, ← Matrix.transpose_smul, ← sum_eps_mat_phiMap, Matrix.transpose_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.transpose_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [normCoupling_φ, normCoupling_φ, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_comm (eps a b), smul_comm (eps a b), smul_smul]

/-- The antisymmetrized right factors of the normalized coupling. -/
theorem sum_eps_normCoupling_ψ (J K L : ℕ) :
    ∑ a, ∑ b, eps a b • ((normCoupling D hD).ψ b J K * (normCoupling D hD).ψ a K L) =
      ((if K = J - 1 then -(J : ℂ) else 0) + (if K = J + 1 then (J : ℂ) + 2 else 0)) •
        (mat L J LinearMap.id)ᵀ := by
  rw [← Matrix.transpose_smul, ← sum_eps_mat_psiMap, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [normCoupling_ψ, normCoupling_ψ, Matrix.transpose_smul, Matrix.transpose_mul]

/-- **`Σ_{ab} ε_{ab} U_{am'} U_{bm''} = ε_{m'm''}`**, the identity `Uᵀ ε U = ε` of `SU(2)` for the
normalized link variable on the untruncated representation basis. -/
theorem sum_eps_U_mul_U (m' m'' : Fin 2) :
    ∑ a, ∑ b, eps a b • ((normCoupling D hD).U a m' * (normCoupling D hD).U b m'') =
      eps m' m'' • (1 : Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) := by
  refine RepBasis.ext_single fun J X L ↦ ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, DFinsupp.finsetSum_apply,
    DFinsupp.smul_apply, RepBasis.Coupling.U, RepBasis.blockOp_mul_blockOp_single_apply,
    one_apply_eq_self]
  rw [sum_sum_smul_sum_ite]
  have hre : ∀ K, ∑ a, ∑ b, eps a b • ((normCoupling D hD).φ a K L *
      ((normCoupling D hD).φ b J K * X * (normCoupling D hD).ψ m'' J K) *
        (normCoupling D hD).ψ m' K L) =
      (∑ a, ∑ b, eps a b • ((normCoupling D hD).φ a K L * (normCoupling D hD).φ b J K)) * X *
        ((normCoupling D hD).ψ m'' J K * (normCoupling D hD).ψ m' K L) := fun K ↦ by
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_assoc]
  simp only [hre, sum_eps_normCoupling_φ]
  by_cases hL : L = J
  · subst L
    have hne : J - 1 ≠ J + 1 := by omega
    rw [normCoupling_nbr, Finset.sum_pair hne, DFinsupp.single_eq_same, mat_id]
    simp only [normCoupling_nbr, mem_nbr_pred, mem_nbr_succ, ite_true, hne, hne.symm, ite_false,
      add_zero, zero_add, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul, normCoupling_ψ,
      ← Matrix.transpose_mul, mat_psiMap_mul_psiMap]
    have hAB := mat_epsD_X_sub J m' m''
    rw [sub_eq_iff_eq_add'] at hAB
    rw [hAB, weight_succ_mul]
    have h1 : ((J : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero J
    rcases eq_or_ne J 0 with rfl | hJ
    · simp [mat_comp_epsD_zero]
    · rw [mul_neg, weight_pred_mul hJ, Matrix.transpose_add, Matrix.mul_add, smul_add,
        Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one, neg_smul,
        neg_add_cancel_left, smul_smul, mul_comm, mul_assoc, mul_inv_cancel₀ h1, mul_one]
  · rw [mat_id_of_ne (Ne.symm hL), DFinsupp.single_eq_of_ne hL]
    simp

/-- **`Σ_{ab} ε_{ab} U_{m'a} U_{m''b} = ε_{m'm''}`**, the identity `U ε Uᵀ = ε` of `SU(2)` for the
normalized link variable on the untruncated representation basis. -/
theorem sum_eps_U_mul_U' (m' m'' : Fin 2) :
    ∑ a, ∑ b, eps a b • ((normCoupling D hD).U m' a * (normCoupling D hD).U m'' b) =
      eps m' m'' • (1 : Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) := by
  refine RepBasis.ext_single fun J X L ↦ ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, DFinsupp.finsetSum_apply,
    DFinsupp.smul_apply, RepBasis.Coupling.U, RepBasis.blockOp_mul_blockOp_single_apply,
    one_apply_eq_self]
  rw [sum_sum_smul_sum_ite]
  have hre : ∀ K, ∑ a, ∑ b, eps a b • ((normCoupling D hD).φ m' K L *
      ((normCoupling D hD).φ m'' J K * X * (normCoupling D hD).ψ b J K) *
        (normCoupling D hD).ψ a K L) =
      ((normCoupling D hD).φ m' K L * (normCoupling D hD).φ m'' J K) * X *
        ∑ a, ∑ b, eps a b • ((normCoupling D hD).ψ b J K * (normCoupling D hD).ψ a K L) :=
    fun K ↦ by simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.mul_assoc]
  simp only [hre, sum_eps_normCoupling_ψ]
  by_cases hL : L = J
  · subst L
    have hne : J - 1 ≠ J + 1 := by omega
    rw [normCoupling_nbr, Finset.sum_pair hne, DFinsupp.single_eq_same, mat_id]
    simp only [normCoupling_nbr, mem_nbr_pred, mem_nbr_succ, ite_true, hne, hne.symm, ite_false,
      add_zero, zero_add, Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one, normCoupling_φ,
      Matrix.smul_mul, smul_smul, ← Matrix.transpose_mul, mat_phiMap_mul_phiMap]
    have hAB := mat_pderiv_linX_sub J m' m''
    rw [sub_eq_iff_eq_add'] at hAB
    rw [hAB]
    have e2 : ((J : ℂ) + 2) * (weight J (J + 1) * weight (J + 1) J) = ((J : ℂ) + 1)⁻¹ := by
      rw [← weight_succ_mul]; ring
    have h1 : ((J : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero J
    rw [e2]
    rcases eq_or_ne J 0 with rfl | hJ
    · simp [mat_comp_pderiv_zero]
    · have e1 : -(J : ℂ) * (weight J (J - 1) * weight (J - 1) J) = -((J : ℂ) + 1)⁻¹ := by
        rw [← weight_pred_mul hJ]; ring
      rw [e1, Matrix.transpose_add, Matrix.add_mul, smul_add, neg_smul, neg_add_cancel_left,
        Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul, smul_smul,
        mul_comm, mul_assoc, mul_inv_cancel₀ h1, mul_one]
  · rw [mat_id_of_ne hL, DFinsupp.single_eq_of_ne hL]
    simp

/-- **The reverse link variable is `ε U εᵀ`** for the normalized coupling, as for the
unnormalized one (`LGT.SU2Irreps.coupling_Urev`). -/
theorem normCoupling_Urev (m m' : Fin 2) :
    (normCoupling D hD).Urev m m' =
      ∑ j, ∑ l, (eps m' j * eps m l) • (normCoupling D hD).U j l := by
  have hφ : (normCoupling D hD).φ' m' = fun J K ↦ ∑ j, eps m' j • (normCoupling D hD).φ j J K := by
    ext1 J; ext1 K; exact normCoupling_φ' hD m' J K
  have hψ : (normCoupling D hD).ψ' m = fun J K ↦ ∑ l, eps m l • (normCoupling D hD).ψ l J K := by
    ext1 J; ext1 K; exact normCoupling_ψ' hD m J K
  rw [RepBasis.Coupling.Urev, hφ, hψ, ← RepBasis.sum_smul_blockOp_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← RepBasis.sum_smul_blockOp_right, Finset.smul_sum]
  simp only [smul_smul, RepBasis.Coupling.U]

/-- **The normalized untruncated `SU(2)` link is invertible**: `U U' = U' U = 1`, so the reverse
link variable is the inverse of the link variable, as for the group element `U ∈ SU(2)` it
represents. Source: arXiv:1409.3085v2, lines 460–493 (the link variable of the representation
basis), and the identities `U ε Uᵀ = Uᵀ ε U = ε` of `SU(2)`. -/
theorem normCoupling_isInvertible : (normCoupling D hD).gaugeLink.IsInvertible := by
  set U := (normCoupling D hD).U
  have hε : ∀ x y : Fin 2, ∑ j, eps x j * eps y j = if x = y then 1 else 0 := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [eps, Matrix.singletY, Fin.sum_univ_two]
  have hε' : ∀ x y : Fin 2, ∑ j, eps x j * eps j y = if x = y then -1 else 0 := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [eps, Matrix.singletY, Fin.sum_univ_two]
  constructor
  · ext m' m'' : 1
    simp only [RepBasis.Coupling.gaugeLink, Matrix.mul_apply, Matrix.of_apply, normCoupling_Urev,
      Finset.mul_sum, mul_smul_comm, Matrix.one_apply]
    have key : ∑ m, ∑ j, ∑ l, (eps m'' j * eps m l) • (U m' m * U j l) =
        ∑ j, eps m'' j • ∑ a, ∑ b, eps a b • (U m' a * U j b) := by
      simp only [Fin.sum_univ_two]; module
    rw [key]
    simp only [U, sum_eps_U_mul_U', smul_smul, ← Finset.sum_smul]
    rw [hε m'' m']
    by_cases h : m' = m'' <;> simp [h, eq_comm]
  · ext m' m'' : 1
    simp only [RepBasis.Coupling.gaugeLink, Matrix.mul_apply, Matrix.of_apply, normCoupling_Urev,
      Finset.sum_mul, smul_mul_assoc, Matrix.one_apply]
    have key : ∑ m, ∑ j, ∑ l, (eps m j * eps m' l) • (U j l * U m m'') =
        -∑ l, eps m' l • ∑ a, ∑ b, eps a b • (U a l * U b m'') := by
      have e00 : eps 0 0 = 0 := by simp [eps, Matrix.singletY]
      have e11 : eps 1 1 = 0 := by simp [eps, Matrix.singletY]
      have e10 : eps 1 0 = -eps 0 1 := by simp [eps, Matrix.singletY]
      simp only [Fin.sum_univ_two, e00, e11, e10]; module
    rw [key]
    simp only [U, sum_eps_U_mul_U, smul_smul, ← Finset.sum_smul]
    rw [hε' m' m'']
    by_cases h : m' = m'' <;> simp [h]

/-- **The transposed normalized link is invertible**: `Σ_a U_{ab} U'_{ca} = δ_{bc}` and
`Σ_a U'_{ab} U_{ca} = δ_{bc}`, with the factors in this order. For the entries of a group element,
which commute, this is `normCoupling_isInvertible`; here it follows from `U' = ε U εᵀ`. -/
theorem normCoupling_transpose_isInvertible :
    (normCoupling D hD).gaugeLink.Uᵀ * (normCoupling D hD).gaugeLink.Urevᵀ = 1 ∧
      (normCoupling D hD).gaugeLink.Urevᵀ * (normCoupling D hD).gaugeLink.Uᵀ = 1 := by
  set U := (normCoupling D hD).U
  have e00 : eps 0 0 = 0 := by simp [eps, Matrix.singletY]
  have e11 : eps 1 1 = 0 := by simp [eps, Matrix.singletY]
  have e10 : eps 1 0 = -eps 0 1 := by simp [eps, Matrix.singletY]
  have hε : ∀ x y : Fin 2, ∑ j, eps x j * eps y j = if x = y then 1 else 0 := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [eps, Matrix.singletY, Fin.sum_univ_two]
  have hε' : ∀ x y : Fin 2, ∑ j, eps x j * eps j y = if x = y then -1 else 0 := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [eps, Matrix.singletY, Fin.sum_univ_two]
  constructor
  · ext m' m'' : 1
    simp only [RepBasis.Coupling.gaugeLink, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, normCoupling_Urev, Finset.mul_sum, mul_smul_comm, Matrix.one_apply]
    have key : ∑ m, ∑ j, ∑ l, (eps m j * eps m'' l) • (U m m' * U j l) =
        ∑ l, eps m'' l • ∑ a, ∑ b, eps a b • (U a m' * U b l) := by
      simp only [Fin.sum_univ_two]; module
    rw [key]
    simp only [U, sum_eps_U_mul_U, smul_smul, ← Finset.sum_smul]
    rw [hε m'' m']
    by_cases h : m' = m'' <;> simp [h, eq_comm]
  · ext m' m'' : 1
    simp only [RepBasis.Coupling.gaugeLink, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, normCoupling_Urev, Finset.sum_mul, smul_mul_assoc, Matrix.one_apply]
    have key : ∑ m, ∑ j, ∑ l, (eps m' j * eps m l) • (U j l * U m'' m) =
        -∑ j, eps m' j • ∑ a, ∑ b, eps a b • (U j a * U m'' b) := by
      simp only [Fin.sum_univ_two, e00, e11, e10]; module
    rw [key]
    simp only [U, sum_eps_U_mul_U', smul_smul, ← Finset.sum_smul]
    rw [hε' m' m'']
    by_cases h : m' = m'' <;> simp [h]

end SU2Irreps

end LGT

end
