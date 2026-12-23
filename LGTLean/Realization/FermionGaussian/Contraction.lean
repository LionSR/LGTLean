/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.Overlap
import LGTLean.Realization.FermionGaussian.Product

/-!
# The Gaussian map: contraction of the virtual modes with a Gaussian vector

Let `Ψ` be a Gaussian vector of the physical modes `m` and the virtual modes `k`, and `ω` a Gaussian
vector of the virtual modes. The contraction `⟨ω|Ψ⟩` (`LGT.FermionFock.contract`) is the vector of
the physical modes with

`⟨x, ⟨ω|Ψ⟩⟩ = ⟨x ⊠ ω, Ψ⟩` for all `x`,

so that `|⟨ω|Ψ⟩⟩⟨⟨ω|Ψ⟩|` is the partial trace over the virtual modes of `|ω⟩⟨ω| |Ψ⟩⟨Ψ|`. In a gauged
Gaussian fermionic PEPS `Ψ` is the product of the vertex states and `ω` the product of the states of
the bonds.

Let `[[M_A, M_B], [-M_Bᵀ, M_D]]` be the Majorana covariance matrix of `Ψ`, and `Γ_in` that of `ω`.

* `‖⟨ω|Ψ⟩‖² / (‖Ψ‖² ‖ω‖²) = det((1 - Γ_in M_D)/2)^{1/2}`
  (`LGT.FermionFock.IsGaussian.contract_norm`).
* `⟨ω|Ψ⟩ ≠ 0` if and only if `M_D + Γ_in` is invertible
  (`LGT.FermionFock.IsGaussian.contract_ne_zero_iff`).
* In this case `⟨ω|Ψ⟩` is Gaussian with the covariance matrix
  `Γ_out = M_A + M_B (M_D + Γ_in)⁻¹ M_Bᵀ` (`LGT.FermionFock.IsGaussian.covMajorana_contract`).

The proof compares annihilators. If `(p, q)` are the coefficients of a combination of Majorana
operators that annihilates `Ψ`, and the combination with coefficients `q̄` annihilates `ω`, then the
combination with coefficients `p` annihilates `⟨ω|Ψ⟩`. These two conditions are
`(1 - iM)(p, q) = 0` and `(1 + iΓ_in) q = 0`; their difference gives
`q = (M_D + Γ_in)⁻¹ M_Bᵀ p`, and then the first row gives `(1 - iΓ_out) p = 0`.

**Local fix (sign of `Γ_in`):** arXiv:1710.11013, lines 465–471, prints
`Γ_out = M_A + M_B (M_D - Γ_in)⁻¹ M_Bᵀ`. With the covariance matrices defined as in the source, for
the partial trace of `ρ_B ρ_A`, the sign of `Γ_in` is `+`, in agreement with the overlap formula
`overlap` of the same source, because `1 - Γ_in M_D = -Γ_in (M_D + Γ_in)`. The printed formula is
that of the covariance matrix `-Γ_in`. See `docs/paper-gaps/zc17_gaussian_map_sign.tex`.

Source: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, lines 435–522.

## Main definitions

* `LGT.FermionFock.contract` — the contraction `⟨ω|Ψ⟩`.
* `LGT.FermionFock.covOut` — the matrix `M_A + M_B (M_D + Γ_in)⁻¹ M_Bᵀ`.

## Main results

* `LGT.FermionFock.IsGaussian.contract_norm_sq`, `LGT.FermionFock.IsGaussian.contract_norm`.
* `LGT.FermionFock.IsGaussian.contract_ne_zero_iff`.
* `LGT.FermionFock.IsGaussian.contract`, `LGT.FermionFock.IsGaussian.covMajorana_contract`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace LGT

namespace FermionFock

/-! ### The matrix `Γ_out` -/

section Matrices

variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

/-- **The output covariance matrix** `M_A + M_B (M_D + Γ_in)⁻¹ M_Bᵀ` of the blocks of `M`. -/
def covOut (M : Matrix (p ⊕ q) (p ⊕ q) ℂ) (Γ : Matrix q q ℂ) : Matrix p p ℂ :=
  M.toBlocks₁₁ + M.toBlocks₁₂ * (M.toBlocks₂₂ + Γ)⁻¹ * M.toBlocks₁₂ᵀ

variable {A : Matrix p p ℂ} {B : Matrix p q ℂ} {D Γ : Matrix q q ℂ}

/-- The blocks of `M² = -1`. -/
private theorem blocks_of_sq (hM : fromBlocks A B (-Bᵀ) D * fromBlocks A B (-Bᵀ) D = -1) :
    A * A = B * Bᵀ - 1 ∧ A * B = -(B * D) ∧ Bᵀ * A = -(D * Bᵀ) ∧ Bᵀ * B = D * D + 1 := by
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj] at hM
  obtain ⟨h1, h2, h3, h4⟩ := hM
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_zero] at h1 h2 h3 h4
  refine ⟨?_, eq_neg_of_add_eq_zero_left h2, ?_, ?_⟩
  · rw [← sub_eq_zero] at h1 ⊢
    rw [← h1]
    abel
  · rw [← sub_eq_zero, ← neg_eq_zero, ← h3]
    abel
  · rw [← sub_eq_zero, ← neg_eq_zero, ← sub_eq_zero.mpr h4]
    abel

/-- `Γ_out² = -1`. -/
private theorem covOut_mul_self (hM : fromBlocks A B (-Bᵀ) D * fromBlocks A B (-Bᵀ) D = -1)
    (hΓ : Γ * Γ = -1) (hN : IsUnit (D + Γ).det) :
    (A + B * (D + Γ)⁻¹ * Bᵀ) * (A + B * (D + Γ)⁻¹ * Bᵀ) = -1 := by
  obtain ⟨h1, h2, h3, h4⟩ := blocks_of_sq hM
  set R := (D + Γ)⁻¹ with hR
  have hNR : (D + Γ) * R = 1 := mul_nonsing_inv _ hN
  have hRN : R * (D + Γ) = 1 := nonsing_inv_mul _ hN
  have key : R * (D * D + 1) * R = D * R + R * D - 1 := by
    have h5 : D * D + 1 = (D + Γ) * D + D * (D + Γ) - (D + Γ) * (D + Γ) := by
      have : (1 : Matrix q q ℂ) = -(Γ * Γ) := by rw [hΓ, neg_neg]
      rw [this]
      noncomm_ring
    rw [h5, Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul]
    have e1 : R * ((D + Γ) * D) * R = (R * (D + Γ)) * (D * R) := by simp only [Matrix.mul_assoc]
    have e2 : R * (D * (D + Γ)) * R = R * D * ((D + Γ) * R) := by simp only [Matrix.mul_assoc]
    have e3 : R * ((D + Γ) * (D + Γ)) * R = (R * (D + Γ)) * ((D + Γ) * R) := by
      simp only [Matrix.mul_assoc]
    rw [e1, e2, e3, hNR, hRN]
    simp only [Matrix.one_mul, Matrix.mul_one]
  have e1 : A * (B * R * Bᵀ) = -(B * (D * R) * Bᵀ) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2]
    simp only [Matrix.neg_mul, Matrix.mul_assoc]
  have e2 : B * R * Bᵀ * A = -(B * (R * D) * Bᵀ) := by
    rw [Matrix.mul_assoc _ Bᵀ, h3]
    simp only [Matrix.mul_neg, Matrix.mul_assoc]
  have e3 : B * R * Bᵀ * (B * R * Bᵀ) = B * (R * (D * D + 1) * R) * Bᵀ := by
    rw [← h4]
    simp only [Matrix.mul_assoc]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, e1, e2, e3, key]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_one]
  abel

/-- A null vector `p` of `1 - iΓ_out` extends to a null vector `(p, q)` of `1 - iM` with
`(1 + iΓ_in) q = 0`. -/
private theorem exists_extension (hM : fromBlocks A B (-Bᵀ) D * fromBlocks A B (-Bᵀ) D = -1)
    (hΓ : Γ * Γ = -1) (hN : IsUnit (D + Γ).det) {x : p → ℂ}
    (hx : (1 - Complex.I • (A + B * (D + Γ)⁻¹ * Bᵀ)) *ᵥ x = 0) :
    ∃ y : q → ℂ, (1 - Complex.I • fromBlocks A B (-Bᵀ) D) *ᵥ Sum.elim x y = 0 ∧
      (1 + Complex.I • Γ) *ᵥ y = 0 := by
  let y := (D + Γ)⁻¹ *ᵥ (Bᵀ *ᵥ x)
  have hy : D *ᵥ y + Γ *ᵥ y = Bᵀ *ᵥ x := by
    rw [← add_mulVec, mulVec_mulVec, mul_nonsing_inv _ hN, one_mulVec]
  have h1 : x = Complex.I • (A *ᵥ x + B *ᵥ y) := by
    rw [sub_mulVec, one_mulVec, sub_eq_zero, smul_mulVec, add_mulVec] at hx
    simpa only [y, mulVec_mulVec, Matrix.mul_assoc] using hx
  let z := (1 + Complex.I • Γ) *ᵥ y
  have hz : z = y + Complex.I • Γ *ᵥ y := by
    change (1 + Complex.I • Γ) *ᵥ y = _
    rw [add_mulVec, one_mulVec, smul_mulVec]
  have hr : (1 - Complex.I • fromBlocks A B (-Bᵀ) D) *ᵥ Sum.elim x y =
      Sum.elim (0 : p → ℂ) z := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, fromBlocks_mulVec]
    ext (a | a)
    · have h := congrFun h1 a
      simp only [Pi.smul_apply, Pi.add_apply] at h
      simp only [Pi.sub_apply, Pi.smul_apply, Sum.elim_inl, Pi.add_apply, Pi.zero_apply,
        Sum.elim_comp_inl, Sum.elim_comp_inr]
      exact sub_eq_zero.mpr h
    · have h := congrFun hy a
      simp only [Pi.add_apply] at h
      simp only [hz, Pi.sub_apply, Pi.smul_apply, Sum.elim_inr, Pi.add_apply,
        Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec, Pi.neg_apply, ← h, smul_eq_mul]
      ring
  have hz1 : z + Complex.I • D *ᵥ z = 0 := by
    have h : (1 + Complex.I • fromBlocks A B (-Bᵀ) D) *ᵥ
        ((1 - Complex.I • fromBlocks A B (-Bᵀ) D) *ᵥ Sum.elim x y) = 0 := by
      rw [mulVec_mulVec, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, smul_mul_smul_comm, hM,
        Complex.I_mul_I]
      simp
    rw [hr, add_mulVec, one_mulVec, smul_mulVec, fromBlocks_mulVec] at h
    funext a
    have h2 := congrFun h (Sum.inr a)
    simpa [Sum.elim_comp_inl, Sum.elim_comp_inr] using h2
  have hz2 : z = Complex.I • Γ *ᵥ z := by
    have h : Γ *ᵥ (Γ *ᵥ y) = -y := by rw [mulVec_mulVec, hΓ, neg_mulVec, one_mulVec]
    rw [hz, mulVec_add, mulVec_smul, h, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul,
      neg_neg, add_comm]
  have hz0 : z = 0 := by
    have h : (D + Γ) *ᵥ z = 0 := by
      have h3 : Complex.I • ((D + Γ) *ᵥ z) = 0 := by
        rw [add_mulVec, smul_add, ← hz2, add_comm, hz1]
      exact (smul_eq_zero_iff_right Complex.I_ne_zero).mp h3
    have h3 := congrArg ((D + Γ)⁻¹ *ᵥ ·) h
    simpa [mulVec_mulVec, nonsing_inv_mul _ hN] using h3
  exact ⟨y, by rw [hr, hz0]; ext (a | a) <;> rfl, hz0⟩

/-- `det((1 - (Γ_out ⊕ Γ_in) M)/2) = det((1 - Γ_in M_D)/2)`. -/
private theorem det_overlap_out (hM : fromBlocks A B (-Bᵀ) D * fromBlocks A B (-Bᵀ) D = -1)
    (hΓ : Γ * Γ = -1) (hN : IsUnit (D + Γ).det) :
    ((1 / 2 : ℂ) • (1 - fromBlocks (A + B * (D + Γ)⁻¹ * Bᵀ) 0 0 Γ *
      fromBlocks A B (-Bᵀ) D)).det = ((1 / 2 : ℂ) • (1 - Γ * D)).det := by
  have hG := covOut_mul_self hM hΓ hN
  set G := A + B * (D + Γ)⁻¹ * Bᵀ with hGdef
  have h1 : (1 : Matrix (p ⊕ q) (p ⊕ q) ℂ) - fromBlocks G 0 0 Γ * fromBlocks A B (-Bᵀ) D =
      fromBlocks (-G) 0 0 (-Γ) * fromBlocks (G + A) B (-Bᵀ) (D + Γ) := by
    have h2 : (1 : Matrix (p ⊕ q) (p ⊕ q) ℂ) = -(fromBlocks G 0 0 Γ * fromBlocks G 0 0 Γ) := by
      rw [fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hG, hΓ, fromBlocks_neg,
        neg_neg, neg_zero, fromBlocks_one]
    have h3 : fromBlocks (G + A) B (-Bᵀ) (D + Γ) =
        fromBlocks G 0 0 Γ + fromBlocks A B (-Bᵀ) D := by
      rw [fromBlocks_add, zero_add, zero_add, add_comm Γ]
    have h4 : fromBlocks (-G) 0 0 (-Γ) = -fromBlocks G 0 0 Γ := by
      rw [fromBlocks_neg, neg_zero, neg_zero]
    rw [h3, h4, Matrix.neg_mul, Matrix.mul_add, h2]
    abel
  have h5 : (1 : Matrix q q ℂ) - Γ * D = -Γ * (D + Γ) := by
    rw [Matrix.mul_add, Matrix.neg_mul, Matrix.neg_mul, hΓ]
    abel
  have hinv : Invertible (D + Γ) := invertibleOfIsUnitDet _ hN
  have h6 : (fromBlocks (G + A) B (-Bᵀ) (D + Γ)).det = (D + Γ).det * ((2 : ℂ) • G).det := by
    rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv, Matrix.mul_neg, sub_neg_eq_add]
    congr 2
    rw [two_smul, add_assoc, ← hGdef]
  have h7 : (-G).det * G.det = 1 := by
    rw [← det_mul, Matrix.neg_mul, hG, neg_neg, det_one]
  have h8 : ((1 / 2 : ℂ)) ^ Fintype.card p * 2 ^ Fintype.card p = 1 := by
    rw [← mul_pow]
    norm_num
  rw [h1, h5, det_smul, det_smul, det_mul, det_mul, h6, det_fromBlocks_zero₂₁, det_smul,
    Fintype.card_sum, pow_add]
  linear_combination ((1 / 2 : ℂ) ^ Fintype.card q * (-Γ).det * (D + Γ).det) *
    ((1 / 2 : ℂ) ^ Fintype.card p * 2 ^ Fintype.card p * h7 + h8)

omit [Fintype p] [DecidableEq p] [DecidableEq q] in
/-- A real matrix commutes with complex conjugation. -/
private theorem mulVec_star_of_real {E : Matrix p q ℂ} (hE : ∀ a b, star (E a b) = E a b)
    (y : q → ℂ) : E *ᵥ star y = star (E *ᵥ y) := by
  funext a
  simp only [mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', hE]

/-- If `M_D + Γ_in` is singular, then there is a vector `y ≠ 0` with `Γ_in y = -i y`, `M_D y = i y`
and `M_B y = 0`. -/
private theorem exists_of_not_isUnit
    (hM : fromBlocks A B (-Bᵀ) D * fromBlocks A B (-Bᵀ) D = -1) (hΓ : Γ * Γ = -1)
    (hBr : B.map star = B) (hDr : D.map star = D) (hΓr : Γ.map star = Γ) (hDT : Dᵀ = -D)
    (hΓT : Γᵀ = -Γ) (hN : ¬ IsUnit (D + Γ).det) :
    ∃ y : q → ℂ, y ≠ 0 ∧ Γ *ᵥ y = -Complex.I • y ∧ D *ᵥ y = Complex.I • y ∧ B *ᵥ y = 0 := by
  obtain ⟨-, -, -, h4⟩ := blocks_of_sq hM
  have hreal : ∀ {E : Matrix q q ℂ}, E.map star = E → ∀ a b, star (E a b) = E a b :=
    fun hE a b ↦ congrFun (congrFun hE a) b
  have hBH : Bᴴ = Bᵀ := by rw [conjTranspose, transpose_map, hBr]
  have hDH : Dᴴ = -D := by rw [conjTranspose, transpose_map, hDr, hDT]
  have hΓH : Γᴴ = -Γ := by rw [conjTranspose, transpose_map, hΓr, hΓT]
  -- every null vector of `M_D + Γ_in` is a null vector of `M_B`
  have hnull : ∀ y, (D + Γ) *ᵥ y = 0 → B *ᵥ y = 0 := fun y hy ↦ by
    have hDy : D *ᵥ y = -(Γ *ᵥ y) := by
      rw [add_mulVec] at hy
      exact eq_neg_of_add_eq_zero_left hy
    have h5 : star (B *ᵥ y) ⬝ᵥ (B *ᵥ y) = 0 := by
      have e1 : star (B *ᵥ y) ⬝ᵥ (B *ᵥ y) = star y ⬝ᵥ ((Bᵀ * B) *ᵥ y) := by
        rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hBH]
      have e2 : ∀ E : Matrix q q ℂ, Eᴴ = -E →
          star y ⬝ᵥ ((E * E) *ᵥ y) = -(star (E *ᵥ y) ⬝ᵥ (E *ᵥ y)) := fun E hE ↦ by
        rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hE, Matrix.neg_mul, neg_mulVec,
          dotProduct_neg, neg_neg]
      rw [e1, h4, add_mulVec, dotProduct_add, e2 D hDH, hDy, star_neg, neg_dotProduct_neg,
        ← e2 Γ hΓH, hΓ, neg_mulVec, dotProduct_neg, neg_add_cancel]
    exact dotProduct_star_self_eq_zero.mp h5
  obtain ⟨y, hy0, hy⟩ := exists_mulVec_eq_zero_iff.mpr (by simpa [isUnit_iff_ne_zero] using hN)
  -- a null vector with `iΓ_in y = y`
  suffices h : ∃ w : q → ℂ, w ≠ 0 ∧ (D + Γ) *ᵥ w = 0 ∧ Γ *ᵥ w = -Complex.I • w by
    obtain ⟨w, hw0, hw, hΓw⟩ := h
    refine ⟨w, hw0, hΓw, ?_, hnull w hw⟩
    rw [add_mulVec, hΓw] at hw
    rw [eq_neg_of_add_eq_zero_left hw, neg_smul, neg_neg]
  have hΓΓ : Γ *ᵥ (Γ *ᵥ y) = -y := by rw [mulVec_mulVec, hΓ, neg_mulVec, one_mulVec]
  have hNΓ : (D + Γ) *ᵥ (Γ *ᵥ y) = 0 := by
    have h5 : (D * D + 1) *ᵥ y = 0 := by
      rw [← h4, ← mulVec_mulVec, hnull y hy, mulVec_zero]
    have hDy : Γ *ᵥ y = -(D *ᵥ y) := by
      rw [add_mulVec] at hy
      exact eq_neg_of_add_eq_zero_right hy
    rw [add_mulVec, hΓΓ, hDy, mulVec_neg, mulVec_mulVec, ← neg_add, neg_eq_zero, ← h5, add_mulVec,
      one_mulVec]
  by_cases h : y + Complex.I • Γ *ᵥ y = 0
  · refine ⟨star y, star_ne_zero.mpr hy0, ?_, ?_⟩
    · have hNr : (D + Γ).map star = D + Γ := by
        ext a b
        have h1 := congrFun (congrFun hDr a) b
        have h2 := congrFun (congrFun hΓr a) b
        simp only [map_apply] at h1 h2
        simp only [map_apply, Matrix.add_apply, star_add, h1, h2]
      rw [mulVec_star_of_real (hreal hNr), hy, star_zero]
    · have h1 : Γ *ᵥ y = Complex.I • y := by
        have h2 := congrArg (Complex.I • ·) h
        simp only [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, smul_zero] at h2
        exact (add_neg_eq_zero.mp h2).symm
      rw [mulVec_star_of_real (hreal hΓr), h1, star_smul, Complex.star_def, Complex.conj_I]
  · refine ⟨_, h, ?_, ?_⟩
    · rw [mulVec_add, mulVec_smul, hy, hNΓ, smul_zero, add_zero]
    · rw [mulVec_add, mulVec_smul, hΓΓ]
      simp only [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, smul_neg]
      rw [neg_smul, add_comm]

end Matrices

variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-! ### The contraction -/

/-- **The contraction `⟨ω|Ψ⟩` of the virtual modes**, the vector of the physical modes with
`⟨x, ⟨ω|Ψ⟩⟩ = ⟨x ⊠ ω, Ψ⟩`. -/
def contract (ω : Fock k) : Fock (m ⊕ k) →ₗ[ℂ] Fock m :=
  let := modeOrder m
  ∑ s, (fockInner (m ⊕ k) (prodVec (basis m s) ω)).smulRight (basis m s)

omit [DecidableEq m] [DecidableEq k] in
/-- **The characterization of the contraction**: `⟨x, ⟨ω|Ψ⟩⟩ = ⟨x ⊠ ω, Ψ⟩`. -/
theorem fockInner_contract (ω : Fock k) (Ψ : Fock (m ⊕ k)) (x : Fock m) :
    fockInner m x (contract ω Ψ) = fockInner (m ⊕ k) (prodVec x ω) Ψ := by
  let := modeOrder m
  have h : ∀ s, fockInner m (basis m s) (contract ω Ψ) =
      fockInner (m ⊕ k) (prodVec (basis m s) ω) Ψ := fun s ↦ by
    rw [contract, LinearMap.sum_apply, map_sum]
    simp only [LinearMap.smulRight_apply, map_smul, fockInner_basis_basis, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ s)]
  rw [← (basis m).sum_repr x]
  simp only [map_sum, map_smul, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, h]

/-- A combination of Majorana operators of physical and virtual modes. -/
private theorem majoranaField_split (r : (m ⊕ m) ⊕ (k ⊕ k) → ℂ) (v : Fock (m ⊕ k)) :
    majoranaField (r ∘ (modeSplit m k).symm) v =
      ∑ A, r (Sum.inl A) • majoranaMode (modeSplit m k (Sum.inl A)) v +
      ∑ B, r (Sum.inr B) • majoranaMode (modeSplit m k (Sum.inr B)) v := by
  rw [majoranaField_apply_apply, ← (modeSplit m k).sum_comp, Fintype.sum_sum_type]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- The annihilators in terms of the covariance matrix in block form. -/
private theorem majoranaField_split_eq_zero_iff {v : Fock (m ⊕ k)} (hv : v ≠ 0)
    (r : (m ⊕ m) ⊕ (k ⊕ k) → ℂ) :
    majoranaField (r ∘ (modeSplit m k).symm) v = 0 ↔ (1 - Complex.I • covSplit v) *ᵥ r = 0 := by
  rw [majoranaField_apply_eq_zero_iff hv]
  have h : (1 - Complex.I • covSplit v) *ᵥ r =
      ((1 - Complex.I • covMajorana v) *ᵥ (r ∘ (modeSplit m k).symm)) ∘ modeSplit m k := by
    have h1 : 1 - Complex.I • covSplit v =
        (1 - Complex.I • covMajorana v).submatrix (modeSplit m k) (modeSplit m k) := by
      ext A B
      simp [covSplit, Matrix.one_apply]
    rw [h1, submatrix_mulVec_equiv]
  rw [h]
  constructor
  · intro h0
    rw [h0]
    rfl
  · intro h0
    funext A
    have h1 := congrFun h0 ((modeSplit m k).symm A)
    simpa using h1

/-- Moving a combination of virtual Majorana operators from `ω` to `Ψ`. -/
private theorem fockInner_prodVec_majoranaField (q : k ⊕ k → ℂ) (x : Fock m) (z : Fock k)
    (Ψ : Fock (m ⊕ k)) :
    fockInner (m ⊕ k) (prodVec (parity x) (majoranaField (star q) z)) Ψ =
      fockInner (m ⊕ k) (prodVec x z)
        (∑ B, q B • majoranaMode (modeSplit m k (Sum.inr B)) Ψ) := by
  rw [majoranaField_apply_apply]
  simp only [map_sum, map_smul, map_smulₛₗ (fockInner (m ⊕ k)), LinearMap.sum_apply,
    LinearMap.smul_apply, ← majoranaMode_inr_prodVec, fockInner_majoranaMode_left,
    starRingEnd_apply, Pi.star_apply, star_star]

/-- **Annihilators of the contraction**: if `Σ_A p_A γ_A + Σ_B q_B γ_B` annihilates `Ψ` and
`Σ_B q̄_B γ_B` annihilates `ω`, then `Σ_A p_A γ_A` annihilates `⟨ω|Ψ⟩`. -/
theorem majoranaField_contract_eq_zero {ω : Fock k} {Ψ : Fock (m ⊕ k)} {p : m ⊕ m → ℂ}
    {q : k ⊕ k → ℂ} (h : majoranaField (Sum.elim p q ∘ (modeSplit m k).symm) Ψ = 0)
    (hω : majoranaField (star q) ω = 0) : majoranaField p (contract ω Ψ) = 0 := by
  refine eq_zero_of_forall_fockInner fun x ↦ ?_
  have h1 := congrArg (fockInner (m ⊕ k) (prodVec x ω)) h
  rw [majoranaField_split, map_add, map_zero] at h1
  simp only [Sum.elim_inl, Sum.elim_inr] at h1
  rw [← fockInner_prodVec_majoranaField, hω, map_zero, map_zero, LinearMap.zero_apply,
    add_zero] at h1
  rw [← h1, majoranaField_apply_apply]
  simp only [map_sum, map_smul, ← fockInner_majoranaMode_left, fockInner_contract,
    majoranaMode_inl_prodVec]

/-- If the adjoint of an annihilator of `ω` annihilates `Ψ`, then `⟨ω|Ψ⟩ = 0`. -/
private theorem contract_eq_zero_of_majoranaField {ω : Fock k} {Ψ : Fock (m ⊕ k)}
    {q : k ⊕ k → ℂ} (hq : q ≠ 0)
    (h : majoranaField (Sum.elim 0 (star q) ∘ (modeSplit m k).symm) Ψ = 0)
    (hω : majoranaField q ω = 0) : contract ω Ψ = 0 := by
  rw [majoranaField_split] at h
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    zero_add] at h
  -- `ω` is a multiple of `c c† ω` for `c = Σ_B q_B γ_B`
  have h1 : majoranaField q (majoranaField (star q) ω) = (2 * (q ⬝ᵥ star q)) • ω := by
    have h2 : majoranaField q (majoranaField (star q) ω) +
        majoranaField (star q) (majoranaField q ω) = (2 * (q ⬝ᵥ star q)) • ω := by
      simp only [majoranaField_apply_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib, dotProduct, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.sum_eq_single A]
      · have h3 := LinearMap.congr_fun (majoranaMode_mul_majoranaMode A A) ω
        rw [ite_eq_left rfl] at h3
        have h4 : (2 : Module.End ℂ (Fock k)) ω = (2 : ℂ) • ω := by
          rw [two_smul, ← one_add_one_eq_two]
          rfl
        rw [h4] at h3
        simp only [LinearMap.add_apply, mul_apply_eq_comp] at h3
        rw [← two_smul ℂ, smul_right_inj two_ne_zero] at h3
        rw [h3]
        module
      · intro B _ hB
        have h3 := LinearMap.congr_fun (majoranaMode_mul_majoranaMode A B) ω
        rw [ite_eq_right (Ne.symm hB)] at h3
        simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply] at h3
        rw [mul_comm (q B), eq_neg_of_add_eq_zero_left h3]
        module
      · exact fun h ↦ absurd (Finset.mem_univ A) h
    rwa [hω, map_zero, add_zero] at h2
  have h5 : 2 * (q ⬝ᵥ star q) ≠ 0 :=
    mul_ne_zero two_ne_zero fun h0 ↦ hq (dotProduct_self_star_eq_zero.mp h0)
  refine eq_zero_of_forall_fockInner fun x ↦ ?_
  have h6 := fockInner_prodVec_majoranaField (star q) (parity x) (majoranaField (star q) ω) Ψ
  have hP : parity (parity x) = x := LinearMap.congr_fun parity_mul_self x
  simp only [Pi.star_apply] at h6 h
  rw [h, map_zero, star_star, hP, h1, map_smul, map_smulₛₗ, LinearMap.smul_apply] at h6
  rw [fockInner_contract]
  exact (smul_eq_zero_iff_right (star_ne_zero.mpr h5)).mp h6

namespace IsGaussian

variable {Ψ : Fock (m ⊕ k)} {ω : Fock k}

private theorem toBlocks₂₂_map_star (Ψ : Fock (m ⊕ k)) :
    (covSplit Ψ).toBlocks₂₂.map star = (covSplit Ψ).toBlocks₂₂ := by
  ext A B
  exact star_covSplit_apply _ _ _

/-- `Γ_out` is the covariance matrix of a Gaussian vector. -/
private theorem exists_covOut (hΨ : IsGaussian Ψ) (hω : IsGaussian ω)
    (hN : IsUnit ((covSplit Ψ).toBlocks₂₂ + covMajorana ω).det) :
    ∃ v : Fock m, IsGaussian v ∧ covMajorana v = covOut (covSplit Ψ) (covMajorana ω) := by
  have hM := hΨ.covSplit_mul_self
  have hNT : ((covSplit Ψ).toBlocks₂₂ + covMajorana ω)ᵀ =
      -((covSplit Ψ).toBlocks₂₂ + covMajorana ω) := by
    rw [transpose_add, covMajorana_transpose, neg_add]
    congr 1
    ext A B
    exact congrFun (congrFun (covSplit_transpose Ψ) (Sum.inr A)) (Sum.inr B)
  have hreal : (covOut (covSplit Ψ) (covMajorana ω)).map (starRingEnd ℂ) =
      covOut (covSplit Ψ) (covMajorana ω) := by
    have h1 : (covSplit Ψ).toBlocks₁₁.map (starRingEnd ℂ) = (covSplit Ψ).toBlocks₁₁ := by
      ext A B; exact star_covSplit_apply _ _ _
    have h2 : (covSplit Ψ).toBlocks₁₂.map (starRingEnd ℂ) = (covSplit Ψ).toBlocks₁₂ := by
      ext A B; exact star_covSplit_apply _ _ _
    have h3 : ((covSplit Ψ).toBlocks₂₂ + covMajorana ω).map (starRingEnd ℂ) =
        (covSplit Ψ).toBlocks₂₂ + covMajorana ω := by
      ext A B
      rw [map_apply, Matrix.add_apply, map_add]
      exact congrArg₂ _ (star_covSplit_apply _ _ _) (star_covMajorana_apply _ _ _)
    have h4 : (((covSplit Ψ).toBlocks₂₂ + covMajorana ω)⁻¹).map (starRingEnd ℂ) =
        ((covSplit Ψ).toBlocks₂₂ + covMajorana ω)⁻¹ := by
      refine (inv_eq_left_inv ?_).symm
      conv_lhs => rw [← h3]
      rw [h3, ← h3, ← Matrix.map_mul, h3, nonsing_inv_mul _ hN]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    rw [covOut, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, transpose_map, h1, h2,
      h4]
  refine exists_isGaussian_covMajorana ?_ (fun A B ↦ congrFun (congrFun hreal A) B) ?_
  · have hA : (covSplit Ψ).toBlocks₁₁ᵀ = -(covSplit Ψ).toBlocks₁₁ := by
      ext A B
      exact congrFun (congrFun (covSplit_transpose Ψ) (Sum.inl A)) (Sum.inl B)
    have h : (-((covSplit Ψ).toBlocks₂₂ + covMajorana ω))⁻¹ =
        -((covSplit Ψ).toBlocks₂₂ + covMajorana ω)⁻¹ := by
      refine inv_eq_left_inv ?_
      rw [neg_mul_neg, nonsing_inv_mul _ hN]
    rw [covOut, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
      transpose_nonsing_inv, hNT, h, hA, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    exact (neg_add _ _).symm
  · rw [covSplit_eq_fromBlocks] at hM
    exact covOut_mul_self hM hω.covMajorana_mul_self hN

/-- The contraction is a multiple of every Gaussian vector with the covariance matrix `Γ_out`. -/
private theorem exists_contract_eq_smul (hΨ : IsGaussian Ψ) (hω : IsGaussian ω)
    (hN : IsUnit ((covSplit Ψ).toBlocks₂₂ + covMajorana ω).det) {v : Fock m} (hv : IsGaussian v)
    (hvC : covMajorana v = covOut (covSplit Ψ) (covMajorana ω)) :
    ∃ z : ℂ, FermionFock.contract ω Ψ = z • v := by
  have hM := hΨ.covSplit_mul_self
  rw [covSplit_eq_fromBlocks] at hM
  refine hv.exists_eq_smul_of_majoranaField fun x hx ↦ ?_
  rw [majoranaField_apply_eq_zero_iff hv.ne_zero, hvC] at hx
  obtain ⟨y, hy, hy'⟩ := exists_extension hM hω.covMajorana_mul_self hN hx
  rw [← covSplit_eq_fromBlocks, ← majoranaField_split_eq_zero_iff hΨ.ne_zero] at hy
  refine majoranaField_contract_eq_zero hy ?_
  rw [majoranaField_apply_eq_zero_iff hω.ne_zero]
  have h := congrArg star hy'
  rw [star_zero] at h
  rw [← h]
  funext A
  simp only [mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_add, star_covMajorana_apply,
    Complex.star_def, Complex.conj_I, neg_mul]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [Matrix.one_apply]
  split_ifs <;> simp [sub_eq_add_neg]

/-- The overlap formula in block form. -/
private theorem overlap_split {x y : Fock (m ⊕ k)} (hx : IsGaussian x) (hy : IsGaussian y) :
    (fockInner (m ⊕ k) x y * fockInner (m ⊕ k) y x) ^ 2 =
      (fockInner (m ⊕ k) x x * fockInner (m ⊕ k) y y) ^ 2 *
        ((1 / 2 : ℂ) • (1 - covSplit x * covSplit y)).det := by
  have h : (1 / 2 : ℂ) • (1 - covSplit x * covSplit y) =
      ((1 / 2 : ℂ) • (1 - covMajorana x * covMajorana y)).submatrix (modeSplit m k)
        (modeSplit m k) := by
    rw [covSplit, covSplit, submatrix_mul_equiv]
    ext A B
    simp [Matrix.one_apply]
  rw [h, det_submatrix_equiv_self, hx.overlap_sq hy]

/-- The overlap of `x ⊠ ω` with `Ψ` when `x` has the covariance matrix `Γ_out`. -/
private theorem overlap_out (hΨ : IsGaussian Ψ) (hω : IsGaussian ω)
    (hN : IsUnit ((covSplit Ψ).toBlocks₂₂ + covMajorana ω).det) {x : Fock m} (hx : IsGaussian x)
    (hxC : covMajorana x = covOut (covSplit Ψ) (covMajorana ω)) :
    (fockInner m x (FermionFock.contract ω Ψ) * star (fockInner m x (FermionFock.contract ω Ψ))) ^ 2
      = (fockInner m x x * fockInner k ω ω * fockInner (m ⊕ k) Ψ Ψ) ^ 2 *
        ((1 / 2 : ℂ) • (1 - covMajorana ω * (covSplit Ψ).toBlocks₂₂)).det := by
  have hM := hΨ.covSplit_mul_self
  rw [covSplit_eq_fromBlocks] at hM
  rw [fockInner_contract, star_fockInner, overlap_split (hx.prodVec hω) hΨ, fockInner_prodVec,
    covSplit_prodVec hx.ne_zero hω, hxC, covOut]
  conv_lhs => rw [covSplit_eq_fromBlocks Ψ]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂]
  rw [det_overlap_out hM hω.covMajorana_mul_self hN]

private theorem det_eq (hω : IsGaussian ω) (D : Matrix (k ⊕ k) (k ⊕ k) ℂ) :
    ((1 / 2 : ℂ) • (1 - covMajorana ω * D)).det =
      (1 / 2 : ℂ) ^ Fintype.card (k ⊕ k) * (-covMajorana ω).det * (D + covMajorana ω).det := by
  have h : (1 : Matrix (k ⊕ k) (k ⊕ k) ℂ) - covMajorana ω * D =
      -covMajorana ω * (D + covMajorana ω) := by
    rw [Matrix.mul_add, Matrix.neg_mul, Matrix.neg_mul, hω.covMajorana_mul_self]
    abel
  rw [h, det_smul, det_mul, mul_assoc]

private theorem det_ne_zero_iff (hω : IsGaussian ω) (D : Matrix (k ⊕ k) (k ⊕ k) ℂ) :
    ((1 / 2 : ℂ) • (1 - covMajorana ω * D)).det ≠ 0 ↔ IsUnit (D + covMajorana ω).det := by
  have h1 : (-covMajorana ω).det ≠ 0 := fun h ↦ by
    have h2 := congrArg det hω.covMajorana_mul_self
    rw [← neg_mul_neg, det_mul, h, zero_mul] at h2
    have h3 : (-1 : Matrix (k ⊕ k) (k ⊕ k) ℂ).det ≠ 0 := by
      rw [det_neg, det_one, mul_one]
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    exact h3 h2.symm
  rw [det_eq hω, isUnit_iff_ne_zero, mul_ne_zero_iff, and_iff_right]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h1

/-- **The contraction does not vanish if and only if `M_D + Γ_in` is invertible.** -/
theorem contract_ne_zero_iff (hΨ : IsGaussian Ψ) (hω : IsGaussian ω) :
    FermionFock.contract ω Ψ ≠ 0 ↔ IsUnit ((covSplit Ψ).toBlocks₂₂ + covMajorana ω).det := by
  constructor
  · intro h
    by_contra hN
    have hM := hΨ.covSplit_mul_self
    rw [covSplit_eq_fromBlocks] at hM
    obtain ⟨y, hy0, hΓy, hDy, hBy⟩ := exists_of_not_isUnit hM hω.covMajorana_mul_self
      (by ext A B; exact star_covSplit_apply _ _ _) (toBlocks₂₂_map_star Ψ)
      (by ext A B; exact star_covMajorana_apply _ _ _)
      (by ext A B; exact congrFun (congrFun (covSplit_transpose Ψ) (Sum.inr A)) (Sum.inr B))
      (covMajorana_transpose ω) hN
    refine h (contract_eq_zero_of_majoranaField hy0 ?_ ?_)
    · have h1 : (covSplit Ψ).toBlocks₁₂ *ᵥ star y = 0 := by
        rw [mulVec_star_of_real (E := (covSplit Ψ).toBlocks₁₂) fun a b ↦
          star_covSplit_apply Ψ (Sum.inl a) (Sum.inr b), hBy, star_zero]
      have h2 : (covSplit Ψ).toBlocks₂₂ *ᵥ star y = -Complex.I • star y := by
        rw [mulVec_star_of_real (E := (covSplit Ψ).toBlocks₂₂) fun a b ↦
          star_covSplit_apply Ψ (Sum.inr a) (Sum.inr b), hDy, star_smul,
          Complex.star_def, Complex.conj_I]
      rw [majoranaField_split_eq_zero_iff hΨ.ne_zero, covSplit_eq_fromBlocks, sub_mulVec,
        one_mulVec, smul_mulVec, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, h1, h2,
        mulVec_zero, mulVec_zero]
      ext (a | a)
      · simp
      · simp [← mul_assoc]
    · rw [majoranaField_apply_eq_zero_iff hω.ne_zero, sub_mulVec, one_mulVec, smul_mulVec, hΓy,
        smul_smul]
      simp
  · intro hN h
    obtain ⟨v, hv, hvC⟩ := exists_covOut hΨ hω hN
    have h1 := overlap_out hΨ hω hN hv hvC
    rw [h, map_zero, zero_mul, zero_pow two_ne_zero] at h1
    refine mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero ?_ ?_) ?_))
      ((det_ne_zero_iff hω _).mpr hN) h1.symm
    · exact fockInner_self_ne_zero hv.ne_zero
    · exact fockInner_self_ne_zero hω.ne_zero
    · exact fockInner_self_ne_zero hΨ.ne_zero

private theorem contract_aux (hΨ : IsGaussian Ψ) (hω : IsGaussian ω)
    (h : FermionFock.contract ω Ψ ≠ 0) : IsGaussian (FermionFock.contract ω Ψ) ∧
      covMajorana (FermionFock.contract ω Ψ) = covOut (covSplit Ψ) (covMajorana ω) := by
  have hN := (contract_ne_zero_iff hΨ hω).mp h
  obtain ⟨v, hv, hvC⟩ := exists_covOut hΨ hω hN
  obtain ⟨z, hz⟩ := exists_contract_eq_smul hΨ hω hN hv hvC
  have hz0 : z ≠ 0 := fun h0 ↦ h (by rw [hz, h0, zero_smul])
  rw [hz]
  refine ⟨hv.smul hz0, ?_⟩
  rw [← hvC]
  ext A B
  rw [covMajorana, covMajorana, of_apply, of_apply, expect_smul hz0]

/-- **The contraction of a Gaussian vector with a Gaussian vector is Gaussian.** Source:
arXiv:1710.11013, line 149 and lines 465–471. -/
theorem contract (hΨ : IsGaussian Ψ) (hω : IsGaussian ω) (h : FermionFock.contract ω Ψ ≠ 0) :
    IsGaussian (FermionFock.contract ω Ψ) :=
  (contract_aux hΨ hω h).1

/-- **The output covariance matrix of the Gaussian map**:
`Γ_out = M_A + M_B (M_D + Γ_in)⁻¹ M_Bᵀ`, for the Majorana covariance matrix
`[[M_A, M_B], [-M_Bᵀ, M_D]]` of `Ψ` and `Γ_in` of `ω`. Source: arXiv:1710.11013, lines 465–471, with
the sign of `Γ_in` corrected as described in the module docstring. -/
theorem covMajorana_contract (hΨ : IsGaussian Ψ) (hω : IsGaussian ω)
    (h : FermionFock.contract ω Ψ ≠ 0) :
    covMajorana (FermionFock.contract ω Ψ) = (covSplit Ψ).toBlocks₁₁ +
      (covSplit Ψ).toBlocks₁₂ * ((covSplit Ψ).toBlocks₂₂ + covMajorana ω)⁻¹ *
        (covSplit Ψ).toBlocks₁₂ᵀ :=
  (contract_aux hΨ hω h).2

/-- **The squared norm formula**: `‖⟨ω|Ψ⟩‖⁴ = ‖Ψ‖⁴ ‖ω‖⁴ det((1 - Γ_in M_D)/2)`. -/
theorem contract_norm_sq (hΨ : IsGaussian Ψ) (hω : IsGaussian ω) :
    fockInner m (FermionFock.contract ω Ψ) (FermionFock.contract ω Ψ) ^ 2 =
      (fockInner (m ⊕ k) Ψ Ψ * fockInner k ω ω) ^ 2 *
        ((1 / 2 : ℂ) • (1 - covMajorana ω * (covSplit Ψ).toBlocks₂₂)).det := by
  by_cases h : FermionFock.contract ω Ψ = 0
  · have hN := (not_iff_not.mpr
      ((det_ne_zero_iff hω _).trans (contract_ne_zero_iff hΨ hω).symm)).mpr (not_not.mpr h)
    rw [not_ne_iff.mp hN, h, map_zero, mul_zero, zero_pow two_ne_zero]
  · have hN := (contract_ne_zero_iff hΨ hω).mp h
    obtain ⟨hG, hC⟩ := contract_aux hΨ hω h
    have h1 := overlap_out hΨ hω hN hG hC
    rw [star_fockInner] at h1
    refine mul_left_cancel₀ (pow_ne_zero 2 (fockInner_self_ne_zero h)) ?_
    linear_combination h1

/-- **The norm of the contraction**: `‖⟨ω|Ψ⟩‖² / (‖Ψ‖² ‖ω‖²) = det((1 - Γ_in M_D)/2)^{1/2}`, the
trace of the product of the density matrices of `ω` and `Ψ`. Without physical modes this is the
overlap formula. Source: arXiv:1710.11013, labels `normcalc`, `nrmtrace` and `overlap`,
lines 504–522. -/
theorem contract_norm (hΨ : IsGaussian Ψ) (hω : IsGaussian ω) :
    fockInner m (FermionFock.contract ω Ψ) (FermionFock.contract ω Ψ) /
      (fockInner (m ⊕ k) Ψ Ψ * fockInner k ω ω) =
      (Real.sqrt ((1 / 2 : ℂ) • (1 - covMajorana ω * (covSplit Ψ).toBlocks₂₂)).det.re : ℂ) := by
  have h0 : fockInner (m ⊕ k) Ψ Ψ * fockInner k ω ω ≠ 0 :=
    mul_ne_zero (fockInner_self_ne_zero hΨ.ne_zero) (fockInner_self_ne_zero hω.ne_zero)
  have h1 := div_nonneg (fockInner_self_nonneg (FermionFock.contract ω Ψ))
    (mul_nonneg (fockInner_self_nonneg Ψ) (fockInner_self_nonneg ω))
  have h2 : ((1 / 2 : ℂ) • (1 - covMajorana ω * (covSplit Ψ).toBlocks₂₂)).det =
      (fockInner m (FermionFock.contract ω Ψ) (FermionFock.contract ω Ψ) /
        (fockInner (m ⊕ k) Ψ Ψ * fockInner k ω ω)) ^ 2 := by
    rw [div_pow, hΨ.contract_norm_sq hω, mul_div_cancel_left₀ _ (pow_ne_zero 2 h0)]
  rw [h2]
  exact eq_ofReal_sqrt_re_sq h1

end IsGaussian

end FermionFock

end LGT
