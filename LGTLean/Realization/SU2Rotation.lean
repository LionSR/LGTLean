/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BasisAdjoint
import LGTLean.Realization.SU2ClebschGordan
import LGTLean.Realization.SU2FischerInvariance
import LGTLean.Realization.SU2Generators

/-!
# Rotations of the electric field of an `SU(2)` link

The representation matrices of the group rotate the generators: if `M N = N' M` for matrices on the
two-dimensional representation, then `rep k M · drep k N = drep k N' · rep k M` on spin `k/2`
(`LGT.SU2Irreps.rep_mul_drep`). For each of the three components `L_a` of the electric field there
is an element of `SU(2)` whose left translation `Θ` turns it into the third component,
`L_z Θ = Θ L_a` (`LGT.SU2Irreps.leftGen_mul_leftHom`, `LGT.SU2Irreps.exists_rotation`). Every
statement about `L_z` that is invariant under gauge transformations holds therefore for the three
components. For a group represented by unitary matrices the translations of the link are unitary in
the orthonormal basis `|j, m, m'⟩` (`LGT.SU2Irreps.isAdjoint_leftHom`).

Source of the generators: arXiv:1409.3085v2, `generators`, lines 123–129, and lines 543–554.

## Main results

* `LGT.SU2Irreps.rep_mul_drep` — covariance of the infinitesimal representation.
* `LGT.SU2Irreps.leftGen_mul_leftHom` — a left translation rotates the left generators.
* `LGT.SU2Irreps.exists_rotation` — the rotations of the axes.
* `LGT.SU2Irreps.isAdjoint_leftHom`, `LGT.SU2Irreps.isAdjoint_rightHom` — the translations are
  unitary.
-/

open MvPolynomial
open scoped Matrix

noncomputable section

namespace LGT

namespace SU2Irreps

/-- **The substitution intertwines infinitesimal substitutions**: `subst A ∘ D_B = D_{B'} ∘ subst A`
if `B A = A B'`. -/
theorem subst_dsubst {A B B' : Matrix (Fin 2) (Fin 2) ℂ} (h : B * A = A * B') (p : Poly) :
    subst A (dsubst B p) = dsubst B' (subst A p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hC : subst A (C a) = C a := by simp [subst]
    rw [derivation_C, map_zero, hC, derivation_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : subst A (X i) = linX A i := subst_X A i
    rw [Derivation.leibniz, map_add, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp, dsubst_X, subst_linX, h, hX, dsubst_linX]

/-- **Covariance of the infinitesimal representation**: if `M N = N' M`, then
`rep k M · drep k N = drep k N' · rep k M`. -/
theorem rep_mul_drep (k : ℕ) {M N N' : Matrix (Fin 2) (Fin 2) ℂ} (h : M * N = N' * M) :
    rep k M * drep k N = drep k N' * rep k M := by
  rw [drep, drep, rep_mul_mat, mat_mul_rep]
  congr 1
  refine LinearMap.ext fun p ↦ ?_
  exact subst_dsubst (A := Mᵀ) (B := Nᵀ) (B' := N'ᵀ) (by rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, h]) p

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ}

/-- **A left translation rotates the electric field**: if `D(g⁻¹) σ_c = σ_a D(g⁻¹)`, then
`L_c Θ_g = Θ_g L_a`. -/
theorem leftGen_mul_leftHom {g : G} {a c : Fin 3}
    (h : D g⁻¹ * SpinCover.pauli c = SpinCover.pauli a * D g⁻¹) :
    leftGen ⊤ c * RepBasis.leftHom (irrep D) g = RepBasis.leftHom (irrep D) g * leftGen ⊤ a := by
  have h' : D g⁻¹ * ((1 / 2 : ℂ) • SpinCover.pauli c) =
      ((1 / 2 : ℂ) • SpinCover.pauli a) * D g⁻¹ := by
    rw [Matrix.mul_smul, h, Matrix.smul_mul]
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun k ↦ ?_
  have hk := congrArg Matrix.transpose (rep_mul_drep k h')
  rw [Matrix.transpose_mul, Matrix.transpose_mul] at hk
  simp only [mul_apply_eq_comp, leftGen, cutGen_top, RepBasis.leftGen_apply,
    RepBasis.leftHom_apply, irrep_apply, spinGen, ← Matrix.mul_assoc, Matrix.neg_mul,
    Matrix.mul_neg, hk]

/-- **The rotations of the axes**: for each component `a` there is a matrix of `SU(2)` that takes
the eigenvectors of `σ_z` to those of `σ_a`. -/
theorem exists_rotation (a : Fin 3) : ∃ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ,
    M * SpinCover.pauli 2 = SpinCover.pauli a * M := by
  have h2 : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hs : star ((√2 : ℝ) : ℂ)⁻¹ = ((√2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  -- a multiple by `1 / √2` of `M` is in `SU(2)` if `M M† = 2` and `det M = 2`
  have key : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M * star M = (2 : ℂ) • 1 → M.det = 2 →
      ((√2 : ℝ) : ℂ)⁻¹ • M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := fun M h1 h3 ↦ by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, star_smul, hs,
      smul_mul_smul_comm, h2, h1, smul_smul, Matrix.det_smul, Fintype.card_fin, sq, h2, h3]
    norm_num
  fin_cases a
  · refine ⟨((√2 : ℝ) : ℂ)⁻¹ • !![1, -1; 1, 1], key _ ?_ ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.star_eq_conjTranspose, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
        norm_num
    · rw [Matrix.det_fin_two_of]
      norm_num
    · rw [Matrix.smul_mul, Matrix.mul_smul]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  · refine ⟨((√2 : ℝ) : ℂ)⁻¹ • !![1, Complex.I; Complex.I, 1], key _ ?_ ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.star_eq_conjTranspose, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
        norm_num
    · rw [Matrix.det_fin_two_of, Complex.I_mul_I]
      norm_num
    · rw [Matrix.smul_mul, Matrix.mul_smul]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  · exact ⟨1, one_mem _, by simp⟩

/-! ### Unitarity of the translations -/

/-- **The left translations are unitary** in the orthonormal basis of the link. -/
theorem isAdjoint_leftHom (hU : ∀ g, (D g)ᴴ * D g = 1) (g : G) :
    ManyBody.IsAdjoint linkBasis (RepBasis.leftHom (irrep D) g)
      (RepBasis.leftHom (irrep D) g⁻¹) := fun u v ↦ by
  rw [← linkInnerHom_eq_basisInner, ← linkInnerHom_eq_basisInner,
    ← linkInnerHom_leftHom hU g u (RepBasis.leftHom (irrep D) g⁻¹ v), ← mul_apply_eq_comp,
    ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

/-- **The right translations are unitary** in the orthonormal basis of the link. -/
theorem isAdjoint_rightHom (hU : ∀ g, (D g)ᴴ * D g = 1) (g : G) :
    ManyBody.IsAdjoint linkBasis (RepBasis.rightHom (irrep D) g)
      (RepBasis.rightHom (irrep D) g⁻¹) := fun u v ↦ by
  rw [← linkInnerHom_eq_basisInner, ← linkInnerHom_eq_basisInner,
    ← linkInnerHom_rightHom hU g u (RepBasis.rightHom (irrep D) g⁻¹ v), ← mul_apply_eq_comp,
    ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

end SU2Irreps

end LGT
