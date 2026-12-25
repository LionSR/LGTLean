/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.DirectSum
import LGTLean.Realization.FermionGaussian.Momentum
import LGTLean.Realization.FermionGaussian.PairingProjection

/-!
# The determinant of the Gaussian map at one momentum

Let `ω_S` and `ψ_T` be translation-invariant pairing states on a finite abelian group with one
physical mode and the virtual modes `q` at every site, `σ(χ)` and `t(χ)` the symbols of `S - Sᵀ` and
`T - Tᵀ`, `D(χ)` the block of the virtual modes in the Majorana covariance matrix of `ψ_T` at the
momentum `χ`, and `G_in(χ)` the covariance matrix of `ω_S`. Then

`det(D(χ) + G_in(χ)) · det(1 + t t†) det(1 + σ σ†) = 4^{|q|} (|α(χ)|² + |β(-χ)|²)`

with the functions `α`, `β` of the contracted state `⟨ω_S|ψ_T⟩ ∝ ∏ (α + β ψ†_χ ψ†_{-χ}) |Ω⟩`
(`LGT.FermionFock.det_covMomentum_add`). Hence the determinant that enters the Gaussian map is the
dispersion relation of the parent Hamiltonian up to an explicit constant, for all momenta, whether
or not the two states are orthogonal at this momentum. If `σ(χ)` is unitary, then
`G_in(χ)` changes its sign with `σ(χ)` (`LGT.FermionFock.pairCov_neg_of_unitary`), so the same
formula computes `det(D(χ) - G_in(χ))`.

`LGT.FermionFock.pairCov t` is the Majorana covariance matrix of the pairing function `t`;
`LGT.FermionFock.covMomentum_gaussianState` says that the covariance matrix of a
translation-invariant pairing state at a momentum is the one of the symbol.

Nothing in this file mentions gauge theory. It belongs in QICLean, next to the fermionic Gaussian
states, and is here until its interface is settled.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 2293–2298 and
2406–2449. The source has a constant `γ` that it does not compute. On the sign of `G_in` see
`docs/paper-gaps/zc17_gaussian_map_sign.tex`.
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace LGT

namespace FermionFock

/-! ### The covariance matrix of a pairing function -/

section PairCov

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The Majorana covariance matrix of the pairing function `t`**. -/
def pairCov (t : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  majoranaChange n * (Complex.I • (pairProj t - (1 / 2 : ℂ) • 1)) * (majoranaChange n)ᴴ

theorem corr_gaussianState_eq_pairProj (T : Matrix n n ℂ) :
    corr (gaussianState T) = pairProj (T - Tᵀ) := by
  rw [corr_gaussianState, pairProj]
  generalize T - Tᵀ = A
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul, fromRows_mul_fromCols]
  simp

/-- The covariance matrix of a pairing state. -/
theorem covMajorana_gaussianState (T : Matrix n n ℂ) :
    covMajorana (gaussianState T) = pairCov (T - Tᵀ) := by
  rw [covMajorana_eq (gaussianState_ne_zero T), covDirac_eq_corr (gaussianState_ne_zero T),
    corr_gaussianState_eq_pairProj, pairCov]

/-- **A unitary pairing function and its negative have opposite covariance matrices.** -/
theorem pairCov_neg_of_unitary {t : Matrix n n ℂ} (ht : t * tᴴ = 1) :
    pairCov (-t) = -pairCov t := by
  have ht' : tᴴ * t = 1 := mul_eq_one_comm.mp ht
  have h1 : pairProj (-t) = fromRows 1 t * (1 + tᴴ * t)⁻¹ * (fromRows 1 t)ᴴ := by
    have h2 : fromRows (-(-t)ᴴ) (1 : Matrix n n ℂ) = fromRows 1 t * tᴴ := by
      rw [fromRows_mul, ht, conjTranspose_neg, neg_neg, Matrix.one_mul]
    have h3 : ((1 : Matrix n n ℂ) + 1)⁻¹ = (1 / 2 : ℂ) • 1 := by
      refine inv_eq_right_inv ?_
      rw [Matrix.mul_smul, Matrix.mul_one]
      module
    rw [pairProj, h2, conjTranspose_neg, neg_mul_neg, ht, ht', h3, conjTranspose_mul,
      conjTranspose_conjTranspose]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc tᴴ, ht', Matrix.one_mul]
  have h4 : pairProj (-t) - (1 / 2 : ℂ) • 1 = -(pairProj t - (1 / 2 : ℂ) • 1) := by
    rw [h1, eq_sub_of_add_eq' (pairProj_add t)]
    module
  rw [pairCov, h4, smul_neg, Matrix.mul_neg, Matrix.neg_mul, pairCov]

end PairCov

/-! ### The covariance matrix at a momentum -/

section Momentum

variable {K p q n m k : Type*} [AddCommGroup K] [Fintype K] [Fintype p] [DecidableEq p] [Fintype n]
  [DecidableEq n]

omit [Fintype K] [Fintype p] [DecidableEq p] [Fintype n] in
/-- The matrix with the columns `(-t† y, y)` in the coordinates of sites. -/
private theorem isBlockCirculant_fromRows {e : K × p ≃ n} {A : Matrix n n ℂ}
    (hA : (A.submatrix e e).IsBlockCirculant) :
    ((fromRows (-Aᴴ) (1 : Matrix n n ℂ)).submatrix (siteModes e) e).IsBlockCirculant := by
  rintro z x y (i | i) j
  · exact congrArg Neg.neg (hA.conjTranspose z x y i j)
  · change (1 : Matrix n n ℂ) (e (z + x, i)) (e (z + y, j)) =
      (1 : Matrix n n ℂ) (e (x, i)) (e (y, j))
    have h : e (z + x, i) = e (z + y, j) ↔ e (x, i) = e (y, j) := by
      rw [e.injective.eq_iff, e.injective.eq_iff, Prod.mk.injEq, Prod.mk.injEq, add_right_inj]
    simp only [Matrix.one_apply, h]

omit [AddCommGroup K] in
private theorem submatrix_pairProj [DecidableEq K] (e : K × p ≃ n) (A : Matrix n n ℂ) :
    (pairProj A).submatrix (siteModes e) (siteModes e) =
      (fromRows (-Aᴴ) (1 : Matrix n n ℂ)).submatrix (siteModes e) e *
        (1 + A.submatrix e e * (A.submatrix e e)ᴴ)⁻¹ *
          ((fromRows (-Aᴴ) (1 : Matrix n n ℂ)).submatrix (siteModes e) e)ᴴ := by
  have hN : (1 + A * Aᴴ)⁻¹.submatrix e e =
      (1 + A.submatrix e e * (A.submatrix e e)ᴴ)⁻¹ := by
    rw [← inv_submatrix_equiv, submatrix_add, Pi.add_apply, Pi.add_apply, submatrix_one_equiv,
      conjTranspose_submatrix, submatrix_mul_equiv]
  rw [← hN, submatrix_mul_equiv, conjTranspose_submatrix, submatrix_mul_equiv]
  rfl

omit [Fintype K] [Fintype p] [DecidableEq p] in
private theorem isBlockCirculant_pairProj [Finite K] [Finite p] {e : K × p ≃ n} {A : Matrix n n ℂ}
    (hA : (A.submatrix e e).IsBlockCirculant) :
    ((pairProj A).submatrix (siteModes e) (siteModes e)).IsBlockCirculant := by
  classical
  have := Fintype.ofFinite K
  have := Fintype.ofFinite p
  rw [submatrix_pairProj]
  exact ((isBlockCirculant_fromRows hA).mul
    (IsBlockCirculant.one.add (hA.mul hA.conjTranspose)).inv).mul
      (isBlockCirculant_fromRows hA).conjTranspose

/-- The symbol of the projection of a block-circulant matrix is the projection of the symbol. -/
theorem symbol_pairProj {e : K × p ≃ n} {A : Matrix n n ℂ} (hA : (A.submatrix e e).IsBlockCirculant)
    (χ : AddChar K ℂ) :
    symbol ((pairProj A).submatrix (siteModes e) (siteModes e)) χ =
      pairProj (symbol (A.submatrix e e) χ) := by
  classical
  set R := (fromRows (-Aᴴ) (1 : Matrix n n ℂ)).submatrix (siteModes e) e with hRd
  have hR : R.IsBlockCirculant := isBlockCirculant_fromRows hA
  have hRs : symbol R χ = fromRows (-(symbol (A.submatrix e e) χ)ᴴ) 1 := by
    ext (i | i) j
    · rw [fromRows_apply_inl, Matrix.neg_apply, ← hA.symbol_conjTranspose, ← Matrix.neg_apply,
        ← symbol_neg]
      rfl
    · rw [fromRows_apply_inr, ← symbol_one (K := K) (p := p) χ]
      simp [R, symbol_apply, Matrix.one_apply]
  have hNc : (1 + A.submatrix e e * (A.submatrix e e)ᴴ).IsBlockCirculant :=
    IsBlockCirculant.one.add (hA.mul hA.conjTranspose)
  rw [submatrix_pairProj, ← hRd, (hR.mul hNc.inv).symbol_mul, hR.symbol_mul,
    hR.symbol_conjTranspose,
    hNc.symbol_inv (isUnit_one_add_mul_conjTranspose _), symbol_add, symbol_one, hA.symbol_mul,
    hA.symbol_conjTranspose, hRs, pairProj]

/-- **The covariance matrix of a translation-invariant pairing state at the momentum `χ`** is the
covariance matrix of the symbol of the pairing. Source: arXiv:1507.08837, lines 683–690. -/
theorem covMomentum_gaussianState {e : K × p ≃ n} {T : Matrix n n ℂ}
    (hT : ((T - Tᵀ).submatrix e e).IsBlockCirculant) (χ : AddChar K ℂ) :
    covMomentum e (gaussianState T) χ = pairCov (symbol ((T - Tᵀ).submatrix e e) χ) := by
  classical
  have hS : (majoranaChange n).submatrix (siteModes e) (siteModes e) =
      (1 : Matrix K K ℂ) ⊗ₖ majoranaChange p := by
    ext ⟨x, i | i⟩ ⟨y, j | j⟩ <;> by_cases hxy : x = y <;> by_cases hij : i = j <;>
      simp [majoranaChange, hxy, hij]
  have hS1 : ((majoranaChange n).submatrix (siteModes e) (siteModes e)).IsBlockCirculant := by
    rw [hS]
    exact IsBlockCirculant.one_kronecker _
  have hS2 : symbol ((majoranaChange n).submatrix (siteModes e) (siteModes e)) χ =
      majoranaChange p := by rw [hS, symbol_one_kronecker]
  have h1 : (pairCov (T - Tᵀ)).submatrix (siteModes e) (siteModes e) =
      (majoranaChange n).submatrix (siteModes e) (siteModes e) *
        ((Complex.I • ((pairProj (T - Tᵀ)).submatrix (siteModes e) (siteModes e) -
          (1 / 2 : ℂ) • 1)) * ((majoranaChange n).submatrix (siteModes e) (siteModes e))ᴴ) := by
    have h2 : Complex.I • ((pairProj (T - Tᵀ)).submatrix (siteModes e) (siteModes e) -
        (1 / 2 : ℂ) • 1) = (Complex.I • (pairProj (T - Tᵀ) - (1 / 2 : ℂ) • 1)).submatrix
          (siteModes e) (siteModes e) := by
      rw [submatrix_smul, submatrix_sub, submatrix_smul]
      simp only [Pi.smul_apply, Pi.sub_apply, submatrix_one_equiv]
    rw [h2, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, pairCov,
      Matrix.mul_assoc]
  have h3 : symbol (((majoranaChange n).submatrix (siteModes e) (siteModes e))ᴴ) χ =
      (majoranaChange p)ᴴ := by rw [hS1.symbol_conjTranspose, hS2]
  have h4 : (Complex.I • ((pairProj (T - Tᵀ)).submatrix (siteModes e) (siteModes e) -
      (1 / 2 : ℂ) • 1)).IsBlockCirculant :=
    ((isBlockCirculant_pairProj hT).sub (IsBlockCirculant.one.smul _)).smul _
  rw [covMomentum, covMajorana_gaussianState, h1, hS1.symbol_mul, h4.symbol_mul, h3, hS2,
    symbol_smul, symbol_sub, symbol_smul, symbol_one, symbol_pairProj hT, pairCov,
    Matrix.mul_assoc]

end Momentum

/-! ### The determinant -/

section Determinant

variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

/-- The change to Majorana operators in terms of the entries. -/
private theorem majoranaChange_conj {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    majoranaChange n * X * (majoranaChange n)ᴴ =
      fromBlocks (X.toBlocks₁₁ + X.toBlocks₂₁ + (X.toBlocks₁₂ + X.toBlocks₂₂))
        (Complex.I • (X.toBlocks₁₁ + X.toBlocks₂₁) - Complex.I • (X.toBlocks₁₂ + X.toBlocks₂₂))
        (Complex.I • (X.toBlocks₂₁ - X.toBlocks₁₁) + Complex.I • (X.toBlocks₂₂ - X.toBlocks₁₂))
        (X.toBlocks₁₁ - X.toBlocks₂₁ + (X.toBlocks₂₂ - X.toBlocks₁₂)) := by
  conv_lhs => rw [← fromBlocks_toBlocks X, majoranaChange, fromBlocks_conjTranspose,
    fromBlocks_multiply, fromBlocks_multiply]
  have hI : ∀ Y : Matrix n n ℂ, Complex.I • Complex.I • Y = -Y := fun Y ↦ by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  simp only [Matrix.one_mul, Matrix.mul_one, conjTranspose_one, conjTranspose_smul, star_neg,
    RCLike.star_def, Complex.conj_I, neg_neg, Matrix.smul_mul, Matrix.mul_smul]
  congr 1 <;> ext i j <;>
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;>
    first
    | ring1
    | linear_combination (X.toBlocks₂₁ i j - X.toBlocks₁₁ i j + X.toBlocks₁₂ i j -
        X.toBlocks₂₂ i j) * Complex.I_mul_I

/-- The block of the virtual modes of a covariance matrix is the one of the two-point functions of
these modes. -/
private theorem toBlocks₂₂_pairCov (t : Matrix (p ⊕ q) (p ⊕ q) ℂ) :
    ((pairCov t).submatrix (modeSplit p q) (modeSplit p q)).toBlocks₂₂ =
      majoranaChange q * (Complex.I • (virtualPart (pairProj t) - (1 / 2 : ℂ) • 1)) *
        (majoranaChange q)ᴴ := by
  have h : Complex.I • (virtualPart (pairProj t) - (1 / 2 : ℂ) • 1) =
      virtualPart (Complex.I • (pairProj t - (1 / 2 : ℂ) • 1)) := by
    ext (i | i) (j | j) <;> simp [virtualPart, Matrix.one_apply]
  rw [h, pairCov, majoranaChange_conj, majoranaChange_conj]
  ext (i | i) (j | j) <;> rfl

theorem det_majoranaChange_mul_star (q : Type*) [Fintype q] [DecidableEq q] :
    (majoranaChange q).det * star (majoranaChange q).det = 4 ^ Fintype.card q := by
  rw [← det_conjTranspose, ← det_mul, majoranaChange_mul_conjTranspose, det_smul, det_one, mul_one,
    Fintype.card_sum, pow_add, ← mul_pow]
  norm_num

variable [Unique p]

/-- **The determinant of the Gaussian map in terms of the pairing functions**:
`det(D + G_in) det(1 + t t†) det(1 + σ σ†) = 4^{|q|} (|α|² + |β|²)`, where `D` is the block of the
virtual modes in the covariance matrix of `t` and `G_in` the covariance matrix of `σ`. Source:
arXiv:1507.08837, lines 2406–2449. -/
theorem det_pairCov_add (σ : Matrix q q ℂ) (t : Matrix (p ⊕ q) (p ⊕ q) ℂ) :
    (((pairCov t).submatrix (modeSplit p q) (modeSplit p q)).toBlocks₂₂ + pairCov σ).det *
        ((1 + t * tᴴ).det * (1 + σ * σᴴ).det) =
      4 ^ Fintype.card q * (star (bcsAlpha σ t) * bcsAlpha σ t +
        star (bcsBeta σ t (-tᵀ) default default) * bcsBeta σ t (-tᵀ) default default) := by
  have h1 : ((pairCov t).submatrix (modeSplit p q) (modeSplit p q)).toBlocks₂₂ + pairCov σ =
      majoranaChange q * ((-Complex.I) • (1 - pairProj σ - virtualPart (pairProj t))) *
        (majoranaChange q)ᴴ := by
    rw [toBlocks₂₂_pairCov, pairCov, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    module
  have h2 : (-Complex.I) ^ Fintype.card (q ⊕ q) = (-1) ^ Fintype.card q := by
    rw [Fintype.card_sum, pow_add, ← mul_pow, neg_mul_neg, Complex.I_mul_I]
  have h3 := det_one_sub_pairProj σ t
  have h4 : ((-1 : ℂ) ^ Fintype.card q) * (-1) ^ Fintype.card q = 1 := by
    rw [← pow_add, (Even.add_self _).neg_one_pow]
  rw [h1, det_mul, det_mul, det_smul, h2, det_conjTranspose, ← det_majoranaChange_mul_star]
  linear_combination ((majoranaChange q).det * star (majoranaChange q).det *
    (-1) ^ Fintype.card q) * h3 + ((majoranaChange q).det * star (majoranaChange q).det *
      (star (bcsAlpha σ t) * bcsAlpha σ t + star (bcsBeta σ t (-tᵀ) default default) *
        bcsBeta σ t (-tᵀ) default default)) * h4

variable {K m k : Type*} [AddCommGroup K] [Fintype K] [Fintype m] [DecidableEq m] [Fintype k]
  [DecidableEq k] {e : K × p ≃ m} {f : K × q ≃ k} {S : Matrix k k ℂ}
  {T : Matrix (m ⊕ k) (m ⊕ k) ℂ}

/-- **The determinant of the Gaussian map is the dispersion relation.** For translation-invariant
pairing states with one physical mode at every site, at every momentum `χ`,
`det(D(χ) + G_in(χ)) det(1 + t t†) det(1 + σ σ†) = 4^{|q|} (|α(χ)|² + |β(-χ)|²)`, where `σ` and `t`
are the symbols of the pairings at `χ`. Source: arXiv:1507.08837, lines 2406–2449, where the
constant is not computed; the sign of `G_in` is the one of
`docs/paper-gaps/zc17_gaussian_map_sign.tex`. -/
theorem det_covMomentum_add
    (hT : ((T - Tᵀ).submatrix (sumModes e f) (sumModes e f)).IsBlockCirculant)
    (hS : ((S - Sᵀ).submatrix f f).IsBlockCirculant) (χ : AddChar K ℂ) :
    ((covMomentumSplit e f (gaussianState T) χ).toBlocks₂₂ +
          covMomentum f (gaussianState S) χ).det *
        ((1 + siteSymbol e f T χ * (siteSymbol e f T χ)ᴴ).det *
          (1 + bondSymbol f S χ * (bondSymbol f S χ)ᴴ).det) =
      4 ^ Fintype.card q * (star (contractAlpha e f S T χ) * contractAlpha e f S T χ +
        star (contractBeta e f S T (-χ)) * contractBeta e f S T (-χ)) := by
  have h : siteSymbol e f T (-χ) = -(siteSymbol e f T χ)ᵀ := by
    have h1 := hT.symbol_transpose (-χ)
    rw [neg_neg, transpose_submatrix, show (T - Tᵀ)ᵀ = -(T - Tᵀ) by
      rw [transpose_sub, transpose_transpose, neg_sub], submatrix_neg, Pi.neg_apply, Pi.neg_apply,
      symbol_neg] at h1
    rw [siteSymbol, siteSymbol, ← h1, neg_neg]
  rw [covMomentumSplit, covMomentum_gaussianState hT, covMomentum_gaussianState hS,
    det_pairCov_add, contractBeta, neg_neg, h]
  rfl

end Determinant

end FermionFock

end LGT
