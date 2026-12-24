/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentationBasis
import LGTLean.Realization.SU2Irreps

/-!
# The untruncated `SU(2)` link in the representation basis

The irreducible representations of `SU(2)` are those of spin `k/2`, `k = 0, 1, 2, …`, realized on
the homogeneous polynomials of degree `k` (`LGT.SU2Irreps.rep`). The link variable of the
fundamental representation couples the block `k` to the blocks `k ± 1`, through the
Clebsch–Gordan intertwiners `V_{k±1} → V_k ⊗ ℂ²` and `V_k ⊗ ℂ² → V_{k±1}`: in the polynomial
realization these are multiplication by the variables, differentiation and contraction with the
antisymmetric form `ε`, assembled into the two maps `Φ_m = ∂_m + (εx)_m` and
`Ψ_m = x_m + Σ_j ε_{mj} ∂_j` (`LGT.SU2Irreps.phiMap`, `LGT.SU2Irreps.psiMap`). The reverse link
variable uses the `ε`-contracted maps, as `U^* = ε U εᵀ` for `U ∈ SU(2)`.

This gives a coupling (`LGT.RepBasis.Coupling`) over all spins at once, so the link space is the
untruncated representation basis `⊕_J V_J ⊗ V_J^*` on finitely supported wave functions. Source:
arXiv:1409.3085v2, Propositions 3 and 4, lines 458–493; arXiv:1503.02312v2, `USum`, lines 2199–2251.

**Scope restriction (normalization and basis):** the blocks of the link variable are the
Clebsch–Gordan intertwiners up to one nonzero factor for every pair of blocks `(k, k ± 1)`, in the
monomial bases of the spaces of homogeneous polynomials, which are not orthonormal. The
representation and the intertwiners are those of the sources up to these factors and this change
of basis; every statement here and downstream concerns gauge covariance, which is insensitive to
both. The factors and the change of basis are computed in
`LGTLean/Realization/SU2ClebschGordan.lean`, where the rescaled blocks are the Clebsch–Gordan
coefficients times `√(dim J / dim K)`; the matrix elements `D^J_{MM'}(g)` themselves, needed to
identify `U` with the multiplication operator by the fundamental representation, are not
computed. See `docs/paper-gaps/su2_monomial_coupling.tex`.

## Main definitions

* `LGT.SU2Irreps.irrep` — the representation of spin `k/2` of a group mapped into `SL(2, ℂ)`.
* `LGT.SU2Irreps.coupling` — the Clebsch–Gordan coupling of the fundamental link of `SU(2)`.

## Main results

* `LGT.SU2Irreps.coupling` — the intertwining laws, so its link is a gauge link.
* `LGT.SU2Irreps.coupling_Urev` — the reverse link variable is `ε U εᵀ`.
-/

open MvPolynomial
open scoped Matrix

noncomputable section

namespace LGT

namespace SU2Irreps

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ)

/-- The representation of spin `k/2`: `g ↦ rep k (D g)`. -/
def irrep (k : ℕ) : G →* Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ where
  toFun g := rep k (D g)
  map_one' := by rw [map_one, rep_one]
  map_mul' g h := by rw [map_mul, rep_mul]

theorem irrep_apply (k : ℕ) (g : G) : irrep D k g = rep k (D g) :=
  rfl

/-- The left intertwining law from the equivariance of a family of maps. -/
theorem mat_mul_rep_eq {l k : ℕ} {L : Fin 2 → Poly →ₗ[ℂ] Poly} {M : Matrix (Fin 2) (Fin 2) ℂ}
    {c : Fin 2 → ℂ} {m : Fin 2} (h : ∀ p, L m (subst Mᵀ p) = ∑ i, c i • subst Mᵀ (L i p)) :
    mat l k (L m) * rep k M = rep l M * ∑ i, c i • mat l k (L i) := by
  simp only [mat_mul_rep, rep_mul_mat, ← mat_smul, ← mat_sum]
  congr 1
  refine LinearMap.ext fun p ↦ ?_
  simp [h p]

/-- The right intertwining law from the equivariance of a family of maps. -/
theorem rep_mul_mat_eq {l k : ℕ} {L : Fin 2 → Poly →ₗ[ℂ] Poly} {M : Matrix (Fin 2) (Fin 2) ℂ}
    {c : Fin 2 → ℂ} {m : Fin 2} (h : ∀ p, subst Mᵀ (L m p) = ∑ i, c i • L i (subst Mᵀ p)) :
    rep l M * mat l k (L m) = (∑ i, c i • mat l k (L i)) * rep k M := by
  simp only [mat_mul_rep, rep_mul_mat, ← mat_smul, ← mat_sum]
  congr 1
  refine LinearMap.ext fun p ↦ ?_
  simp [h p]

/-- The `ε`-contraction `Σ_j ε_{mj} L_j` of a family of maps. -/
def epsMap (L : Fin 2 → Poly →ₗ[ℂ] Poly) (m : Fin 2) : Poly →ₗ[ℂ] Poly :=
  ∑ j, eps m j • L j

theorem epsMap_apply (L : Fin 2 → Poly →ₗ[ℂ] Poly) (m : Fin 2) (p : Poly) :
    epsMap L m p = ∑ j, eps m j • L j p := by
  simp [epsMap]

variable {D}

/-- `eps * M = Nᵀ * eps` for `M N = 1` and `det M = 1`. -/
theorem eps_mul_eq {M N : Matrix (Fin 2) (Fin 2) ℂ} (hMN : M * N = 1) (hM : M.det = 1) :
    eps * M = Nᵀ * eps := by
  have h := transpose_mul_eps_mul M
  rw [hM, one_smul] at h
  calc eps * M = (M * N)ᵀ * eps * M := by rw [hMN, Matrix.transpose_one, Matrix.one_mul]
    _ = Nᵀ * (Mᵀ * eps * M) := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Nᵀ * eps := by rw [h]

/-- `eps * Nᵀ = M * eps` for `M N = 1` and `det N = 1`. -/
theorem eps_mul_transpose_eq {M N : Matrix (Fin 2) (Fin 2) ℂ} (hMN : M * N = 1)
    (hN : N.det = 1) : eps * Nᵀ = M * eps := by
  have h := mul_eps_mul_transpose N
  rw [hN, one_smul] at h
  calc eps * Nᵀ = M * N * eps * Nᵀ := by rw [hMN, Matrix.one_mul]
    _ = M * (N * eps * Nᵀ) := by simp only [Matrix.mul_assoc]
    _ = M * eps := by rw [h]

variable (hD : ∀ g, (D g).det = 1)
include hD

theorem det_transpose_eq_one (g : G) : (D g)ᵀ.det = 1 := by
  rw [Matrix.det_transpose, hD]

omit hD in
theorem mul_inv_eq_one (g : G) : D g⁻¹ * D g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

variable (D) in
/-- **The Clebsch–Gordan coupling of the fundamental link of `SU(2)`**, on all spins at once:
the block `k` is coupled to the blocks `k ± 1`, the left factors are the blocks of
`Φ_m = ∂_m + (εx)_m` and the right factors those of `Ψ_m = x_m + Σ_j ε_{mj} ∂_j`, both
transposed; the reverse link uses their `ε`-contractions. Source: arXiv:1409.3085v2,
Proposition 3. -/
def coupling : RepBasis.Coupling (d := fun k ↦ Fin (k + 1)) (irrep D) D where
  nbr k := {k - 1, k + 1}
  φ m J K := (mat J K (phiMap m))ᵀ
  ψ m J K := (mat K J (psiMap m))ᵀ
  φ' m J K := (mat J K (epsMap phiMap m))ᵀ
  ψ' m J K := (mat K J (epsMap psiMap m))ᵀ
  φ_eq g J K m := by
    apply Matrix.transpose_injective
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sum,
      Matrix.transpose_smul, irrep_apply]
    refine mat_mul_rep_eq fun p ↦ ?_
    rw [phiMap_subst (det_transpose_eq_one hD _)]
    simp
  ψ_eq g J K m := by
    apply Matrix.transpose_injective
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sum,
      Matrix.transpose_smul, irrep_apply]
    refine rep_mul_mat_eq fun p ↦ ?_
    rw [psiMap_subst (det_transpose_eq_one hD _)]
    simp
  φ'_eq g J K m := by
    apply Matrix.transpose_injective
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sum,
      Matrix.transpose_smul, irrep_apply]
    refine mat_mul_rep_eq fun p ↦ ?_
    simp only [epsMap_apply, phiMap_subst (det_transpose_eq_one hD _), map_sum, map_smul,
      Matrix.transpose_transpose]
    have h := Matrix.sum_smul_sum_smul (D g)ᵀ eps (fun l ↦ subst (D g⁻¹)ᵀ (phiMap l p)) m
    simp only [Matrix.transpose_apply] at h
    rw [Matrix.sum_smul_sum_smul, h, eps_mul_eq (mul_inv_eq_one g) (hD _)]
  ψ'_eq g J K m := by
    apply Matrix.transpose_injective
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sum,
      Matrix.transpose_smul, irrep_apply]
    refine rep_mul_mat_eq fun p ↦ ?_
    simp only [epsMap_apply, psiMap_subst (det_transpose_eq_one hD _), map_sum, map_smul]
    rw [Matrix.sum_smul_sum_smul, Matrix.sum_smul_sum_smul (F := fun l ↦ psiMap l (subst (D g)ᵀ p)),
      eps_mul_transpose_eq (mul_inv_eq_one g) (hD _)]

theorem coupling_φ' (m : Fin 2) (J K : ℕ) :
    (coupling D hD).φ' m J K = ∑ j, eps m j • (coupling D hD).φ j J K := by
  simp only [coupling, epsMap, mat_sum, mat_smul, Matrix.transpose_sum, Matrix.transpose_smul]

theorem coupling_ψ' (m : Fin 2) (J K : ℕ) :
    (coupling D hD).ψ' m J K = ∑ j, eps m j • (coupling D hD).ψ j J K := by
  simp only [coupling, epsMap, mat_sum, mat_smul, Matrix.transpose_sum, Matrix.transpose_smul]

/-- **The reverse link variable is `ε U εᵀ`**, `U'_{mm'} = Σ_{jl} ε_{m'j} ε_{ml} U_{jl}`, as
`U† = (ε U εᵀ)ᵀ` for `U ∈ SU(2)`. -/
theorem coupling_Urev (m m' : Fin 2) :
    (coupling D hD).Urev m m' = ∑ j, ∑ l, (eps m' j * eps m l) • (coupling D hD).U j l := by
  have hφ : (coupling D hD).φ' m' = fun J K ↦ ∑ j, eps m' j • (coupling D hD).φ j J K := by
    ext1 J; ext1 K; exact coupling_φ' hD m' J K
  have hψ : (coupling D hD).ψ' m = fun J K ↦ ∑ l, eps m l • (coupling D hD).ψ l J K := by
    ext1 J; ext1 K; exact coupling_ψ' hD m J K
  rw [RepBasis.Coupling.Urev, hφ, hψ, ← RepBasis.sum_smul_blockOp_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← RepBasis.sum_smul_blockOp_right, Finset.smul_sum]
  simp only [smul_smul, RepBasis.Coupling.U]

/-- **The link variable is not zero**: on the singlet block `k = 0` it creates the matrix unit
`E_{mm'}` in the block `k = 1` of spin `½`. -/
theorem coupling_U_single_zero (m m' : Fin 2) :
    (coupling D hD).U m m' (DFinsupp.single 0 1) 1 = Matrix.single m m' 1 := by
  rw [RepBasis.Coupling.U, RepBasis.blockOp_single_apply, ite_eq_left_iff.mpr (by simp [coupling])]
  ext a b
  simp only [coupling, Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply, mat_apply,
    phiMap_apply, psiMap_apply]
  fin_cases a <;> fin_cases b <;> fin_cases m <;> fin_cases m' <;>
    simp [mono, expo, linX, eps, Matrix.singletY, pderiv_monomial, coeff_X_mul']

end SU2Irreps

end LGT

end
