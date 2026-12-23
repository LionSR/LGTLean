/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.SU2Unitarity
import LGTLean.Realization.SU2Coupling
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# The Fischer inner product is invariant under `SU(2)`

The Fischer pairing `(x^α, x^β) = α! δ_{αβ}` of polynomials in two variables satisfies
`(p(A x), q) = (p, q(Aᵀ x))` for every matrix `A`. The proof is the classical one: in degree
`k`, Euler's identity `Σ_i x_i ∂_i p = k p` and the adjointness of `x_i` and `∂_i` give
`k (p, q) = Σ_i (∂_i p, ∂_i q)`, and the chain rule reduces the statement to degree `k - 1`.

For a unitary matrix `M` the representation matrices `rep k M` are therefore unitary for the
Fischer inner product, `(rep k M)† G_k (rep k M) = G_k`, so the bases `x^α / √α!` are orthonormal
bases of the irreducible representations, as the standard bases `|j m⟩` are. The inner product
of the link space (`LGT.SU2Irreps.linkInnerHom`), for which the reverse link variable is the
adjoint of the link variable, is invariant under the left and right translations of a group
represented in `SU(2)`.

The pairing and the substitution mention no gauge theory; they move to QICLean with the next
QICLean pin.

This file closes the first of the two items of `docs/paper-gaps/su2_monomial_coupling.tex`; the
entrywise identification with the Clebsch–Gordan coefficients is
`LGTLean/Realization/SU2ClebschGordan.lean`.

Source: Zohar and Burrello, arXiv:1409.3085, lines 460–493 (the untruncated link variable in the
representation basis, whose basis states `|j m n⟩` are orthonormal); Zohar, Cirac and Reznik,
arXiv:1503.02312, lines 2199–2251.

## Main definitions

* `LGT.SU2Irreps.fischer` — the bilinear Fischer pairing.

## Main results

* `LGT.SU2Irreps.fischer_mulLeft_X` — `(x_i r, q) = (r, ∂_i q)`.
* `LGT.SU2Irreps.fischer_subst` — `(p(A x), q) = (p, q(Aᵀ x))`.
* `LGT.SU2Irreps.isFischerAdjoint_subst` — the same in the monomial bases.
* `LGT.SU2Irreps.conjTranspose_rep_mul_gram_mul_rep` — `rep k M` is unitary for the Fischer
  inner product when `M` is unitary.
* `LGT.SU2Irreps.linkInnerHom_leftHom`, `LGT.SU2Irreps.linkInnerHom_rightHom` — invariance of
  the inner product of the link space.
-/

open MvPolynomial
open scoped Matrix

noncomputable section

namespace LGT

namespace SU2Irreps

/-! ### The bilinear Fischer pairing -/

theorem sum_support_eq (p : Poly) (f : (Fin 2 →₀ ℕ) → ℂ) {s : Finset (Fin 2 →₀ ℕ)}
    (h : p.support ⊆ s) :
    ∑ α ∈ p.support, p.coeff α * f α = ∑ α ∈ s, p.coeff α * f α :=
  Finset.sum_subset h fun α _ hα ↦ by rw [notMem_support_iff.mp hα, zero_mul]

/-- **The bilinear Fischer pairing** `(p, q) = Σ_α α! p_α q_α`. -/
def fischer : Poly →ₗ[ℂ] Poly →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun p q ↦ ∑ α ∈ p.support, p.coeff α * (fischerWeight α * q.coeff α))
    (fun p p' q ↦ by
      classical
      have h := support_add (p := p) (q := p')
      rw [sum_support_eq _ _ h, sum_support_eq _ _ (s := p.support ∪ p'.support)
          Finset.subset_union_left,
        sum_support_eq _ _ (s := p.support ∪ p'.support) Finset.subset_union_right,
        ← Finset.sum_add_distrib]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul])
    (fun c p q ↦ by
      rw [sum_support_eq _ _ (support_smul (a := c) (f := p)), smul_eq_mul, Finset.mul_sum]
      simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_assoc])
    (fun p q q' ↦ by
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c p q ↦ by
      simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

theorem fischer_apply (p q : Poly) :
    fischer p q = ∑ α ∈ p.support, p.coeff α * (fischerWeight α * q.coeff α) :=
  rfl

theorem fischer_monomial_left (β : Fin 2 →₀ ℕ) (q : Poly) :
    fischer (monomial β 1) q = fischerWeight β * q.coeff β := by
  classical
  rw [fischer_apply, sum_support_eq _ _ (support_monomial_subset (s := β) (a := (1 : ℂ))),
    Finset.sum_singleton, coeff_monomial]
  simp

theorem fischer_monomial_right (p : Poly) (α : Fin 2 →₀ ℕ) :
    fischer p (monomial α 1) = p.coeff α * fischerWeight α := by
  classical
  rw [fischer_apply, sum_support_eq _ _ (s := p.support ∪ {α}) Finset.subset_union_left,
    Finset.sum_eq_single α (fun β _ hβ ↦ by simp [coeff_monomial, Ne.symm hβ]) (by simp)]
  simp

/-- **Multiplication by `x_i` is adjoint to `∂_i`** for the Fischer pairing. -/
theorem fischer_mulLeft_X (i : Fin 2) (r q : Poly) :
    fischer (X i * r) q = fischer r (pderiv i q) := by
  have h : fischer ∘ₗ LinearMap.mulLeft ℂ (X i) = fischer.compl₂ (pderiv i).toLinearMap := by
    refine (basisMonomials (Fin 2) ℂ).ext fun β ↦ (basisMonomials (Fin 2) ℂ).ext fun α ↦ ?_
    simp only [coe_basisMonomials, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.compl₂_apply]
    rw [fischer_monomial_right, fischer_monomial_left]
    exact (fischerWeight_mul_coeff_pderiv i α β).symm
  exact LinearMap.congr_fun₂ h r q

/-- A linear map whose Fischer adjoint is `L'` in the sense of the pairing is so in the monomial
bases. -/
theorem isFischerAdjoint_of_fischer {L L' : Poly →ₗ[ℂ] Poly}
    (h : ∀ p q, fischer (L' p) q = fischer p (L q)) : IsFischerAdjoint L L' := fun k l ↦ by
  ext a b
  rw [gram, gram, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply, mat_apply,
    mat_apply, ← fischer_monomial_left, ← fischer_monomial_right]
  exact (h _ _).symm

/-! ### Invariance -/

theorem constantCoeff_subst (A : Matrix (Fin 2) (Fin 2) ℂ) (q : Poly) :
    constantCoeff (subst A q) = constantCoeff q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp => simp [subst_X]

theorem fischer_C_left (c : ℂ) (q : Poly) : fischer (C c) q = c * constantCoeff q := by
  have h : (C c : Poly) = c • monomial 0 1 := by rw [smul_monomial, smul_eq_mul, mul_one, C_apply]
  rw [h, map_smul, LinearMap.smul_apply, fischer_monomial_left, smul_eq_mul, constantCoeff_eq]
  simp [fischerWeight]

/-- The Fischer pairing on homogeneous polynomials of degree `k`. -/
theorem fischer_subst_of_isHomogeneous (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ (k : ℕ) (p : Poly), p.IsHomogeneous k → ∀ q, fischer (subst A p) q = fischer p (subst Aᵀ q)
  | 0, p, hp, q => by
    obtain ⟨c, rfl⟩ : ∃ c, p = C c :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.mp (hp.totalDegree_le.antisymm' (Nat.zero_le _) |>.symm)⟩
    have h : ∀ B : Matrix (Fin 2) (Fin 2) ℂ, subst B (C c) = C c := fun B ↦ (subst B).commutes c
    rw [h, fischer_C_left, fischer_C_left, constantCoeff_subst]
  | k + 1, p, hp, q => by
    have he := hp.sum_X_mul_pderiv
    have hd : ∀ i, (pderiv i p).IsHomogeneous k := fun i ↦ by simpa using hp.pderiv (i := i)
    have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.succ_ne_zero
    refine mul_left_cancel₀ hk ?_
    have hL : ((k + 1 : ℕ) : ℂ) * fischer (subst A p) q =
        ∑ i, fischer (pderiv i p) (subst Aᵀ (∑ j, A i j • pderiv j q)) := by
      rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, ← map_smul, Nat.cast_smul_eq_nsmul,
        ← he, map_sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← fischer_subst_of_isHomogeneous A k _ (hd i), map_mul, subst_X, Finset.sum_mul,
        map_sum, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mul_assoc, map_smul, LinearMap.smul_apply, map_smul, fischer_mulLeft_X]
    have hR : ((k + 1 : ℕ) : ℂ) * fischer p (subst Aᵀ q) =
        ∑ i, fischer (pderiv i p) (subst Aᵀ (∑ j, A i j • pderiv j q)) := by
      rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, Nat.cast_smul_eq_nsmul, ← he,
        map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fischer_mulLeft_X, pderiv_subst, Matrix.transpose_transpose, map_sum]
      simp only [map_sum, map_smul]
    rw [hL, hR]

/-- **The Fischer pairing is invariant**: `(p(A x), q) = (p, q(Aᵀ x))` for every matrix `A`. -/
theorem fischer_subst (A : Matrix (Fin 2) (Fin 2) ℂ) (p q : Poly) :
    fischer (subst A p) q = fischer p (subst Aᵀ q) := by
  conv_lhs => rw [← sum_homogeneousComponent p]
  conv_rhs => rw [← sum_homogeneousComponent p]
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦
    fischer_subst_of_isHomogeneous A k _ (homogeneousComponent_isHomogeneous k p) q

/-- The substitutions by `Aᵀ` and `A` are Fischer adjoint in the monomial bases. -/
theorem isFischerAdjoint_subst (A : Matrix (Fin 2) (Fin 2) ℂ) :
    IsFischerAdjoint (subst Aᵀ).toLinearMap (subst A).toLinearMap :=
  isFischerAdjoint_of_fischer fun p q ↦ fischer_subst A p q

/-- `G_k rep_k(M) = rep_k(Mᵀ)ᵀ G_k`. -/
theorem gram_mul_rep (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    gram k * rep k M = (rep k Mᵀ)ᵀ * gram k := by
  have h := isFischerAdjoint_subst M k k
  rwa [rep, rep, Matrix.transpose_transpose]

/-! ### Unitarity of the representation matrices -/

theorem map_star_subst (A : Matrix (Fin 2) (Fin 2) ℂ) (p : Poly) :
    map (starRingEnd ℂ) (subst A p) = subst (A.map star) (map (starRingEnd ℂ) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp [hp, subst_X, smul_eq_C_mul]

/-- The representation matrices of the entrywise conjugate are the conjugates. -/
theorem rep_map_star (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (rep k M).map star = rep k (M.map star) := by
  ext a b
  have hm : map (starRingEnd ℂ) (mono k b) = mono k b := by simp [mono]
  rw [Matrix.map_apply, rep, rep, mat_apply, mat_apply, ← Matrix.transpose_map,
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply]
  change starRingEnd ℂ _ = _
  rw [← coeff_map, map_star_subst, hm]

/-- **The representation matrices of a unitary matrix are unitary for the Fischer inner
product**: `rep_k(M)† G_k rep_k(M) = G_k`. -/
theorem conjTranspose_rep_mul_gram_mul_rep (k : ℕ) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : Mᴴ * M = 1) : (rep k M)ᴴ * gram k * rep k M = gram k := by
  have hc : (rep k M)ᴴ = (rep k Mᴴᵀ)ᵀ := by
    rw [Matrix.conjTranspose, Matrix.transpose_map, rep_map_star]
    congr 2
  rw [hc, ← gram_mul_rep, Matrix.mul_assoc, ← rep_mul, hM, rep_one, Matrix.mul_one]

/-! ### Invariance of the inner product of the link space -/

theorem blockInner_mul_left {J : ℕ} {R : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ}
    (hR : Rᴴ * gramInv J * R = gramInv J) (Y X : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) :
    blockInner J (R * Y) (R * X) = blockInner J Y X := by
  have h : ∀ Z : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ, Rᴴ * (gramInv J * (R * Z)) =
      gramInv J * Z := fun Z ↦ by simp only [← Matrix.mul_assoc, hR]
  simp only [blockInner, Matrix.conjTranspose_mul, Matrix.mul_assoc, h]

theorem blockInner_mul_right {J : ℕ} {S : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ}
    (hS : S * gram J * Sᴴ = gram J) (Y X : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) :
    blockInner J (Y * S) (X * S) = blockInner J Y X := by
  calc ((Y * S)ᴴ * gramInv J * (X * S) * gram J).trace
      = (Sᴴ * (Yᴴ * gramInv J * X * (S * gram J))).trace := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (Yᴴ * gramInv J * X * (S * gram J) * Sᴴ).trace := Matrix.trace_mul_comm _ _
    _ = (Yᴴ * gramInv J * X * gram J).trace := by rw [Matrix.mul_assoc _ (S * gram J), hS]

theorem conjTranspose_transpose_transpose {n : Type*} (A : Matrix n n ℂ) : (Aᵀᴴ)ᵀ = Aᴴ := by
  ext
  simp

/-- `rep_J(M)ᵀ` preserves the inner product of the right factors of the blocks. -/
theorem transpose_rep_mul_gram_mul_conjTranspose (J : ℕ) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : Mᴴ * M = 1) : (rep J M)ᵀ * gram J * ((rep J M)ᵀ)ᴴ = gram J := by
  apply Matrix.transpose_injective
  have h := conjTranspose_rep_mul_gram_mul_rep J hM
  simp only [Matrix.transpose_mul, conjTranspose_transpose_transpose, gram_transpose,
    Matrix.transpose_transpose, Matrix.mul_assoc] at h ⊢
  exact h

/-- `rep_J(M)ᵀ` preserves the inner product of the left factors of the blocks. -/
theorem conjTranspose_transpose_rep_mul_gramInv (J : ℕ) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : Mᴴ * M = 1) : ((rep J M)ᵀ)ᴴ * gramInv J * (rep J M)ᵀ = gramInv J := by
  have hM' : M * Mᴴ = 1 := mul_eq_one_comm.mp hM
  set t := rep J M
  set s := rep J Mᴴ
  have hst : s * t = 1 := by rw [← rep_mul, hM, rep_one]
  have hts : t * s = 1 := by rw [← rep_mul, hM', rep_one]
  have hs : sᴴ * gram J * s = gram J :=
    conjTranspose_rep_mul_gram_mul_rep J (by rw [Matrix.conjTranspose_conjTranspose, hM'])
  have h1 : tᴴ * sᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hst, Matrix.conjTranspose_one]
  have key : t * gramInv J * tᴴ = gramInv J :=
    calc t * gramInv J * tᴴ = t * gramInv J * tᴴ * (sᴴ * gram J * s * gramInv J) := by
          rw [hs, gram_mul_gramInv, Matrix.mul_one]
      _ = t * gramInv J * (tᴴ * sᴴ) * gram J * s * gramInv J := by simp only [Matrix.mul_assoc]
      _ = t * (gramInv J * gram J) * s * gramInv J := by
          rw [h1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = gramInv J := by rw [gramInv_mul_gram, Matrix.mul_one, hts, Matrix.one_mul]
  apply Matrix.transpose_injective
  have hGi : (gramInv J)ᵀ = gramInv J := Matrix.diagonal_transpose _
  simp only [Matrix.transpose_mul, conjTranspose_transpose_transpose, hGi,
    Matrix.transpose_transpose, ← Matrix.mul_assoc]
  exact key

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ}

/-- **The left translations preserve the inner product of the link space**, for a group
represented by unitary matrices. -/
theorem linkInnerHom_leftHom (hU : ∀ g, (D g)ᴴ * D g = 1) (g : G)
    (Ψ Φ : RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :
    linkInnerHom (RepBasis.leftHom (irrep D) g Ψ) (RepBasis.leftHom (irrep D) g Φ) =
      linkInnerHom Ψ Φ := by
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha J X Φ _ _ ih =>
    rw [map_add, map_add, map_add, ih, RepBasis.leftHom_single, linkInnerHom_single,
      linkInnerHom_single, RepBasis.leftHom_apply, irrep_apply,
      blockInner_mul_left (conjTranspose_transpose_rep_mul_gramInv J (hU g⁻¹))]

/-- **The right translations preserve the inner product of the link space**, for a group
represented by unitary matrices. -/
theorem linkInnerHom_rightHom (hU : ∀ g, (D g)ᴴ * D g = 1) (g : G)
    (Ψ Φ : RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :
    linkInnerHom (RepBasis.rightHom (irrep D) g Ψ) (RepBasis.rightHom (irrep D) g Φ) =
      linkInnerHom Ψ Φ := by
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha J X Φ _ _ ih =>
    rw [map_add, map_add, map_add, ih, RepBasis.rightHom_single, linkInnerHom_single,
      linkInnerHom_single, RepBasis.rightHom_apply, irrep_apply,
      blockInner_mul_right (transpose_rep_mul_gram_mul_conjTranspose J (hU g))]

end SU2Irreps

end LGT
